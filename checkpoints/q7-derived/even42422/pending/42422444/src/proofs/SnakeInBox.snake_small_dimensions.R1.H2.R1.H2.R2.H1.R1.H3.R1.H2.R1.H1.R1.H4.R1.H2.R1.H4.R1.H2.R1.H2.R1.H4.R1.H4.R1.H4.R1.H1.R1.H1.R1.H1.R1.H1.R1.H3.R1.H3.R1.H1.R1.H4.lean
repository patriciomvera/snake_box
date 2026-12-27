import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s30281 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539321) (lf 8191246163922941165590) (lf 90117)) (node (lf 57727112224777) (lf 126450682888216) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 105557948629044) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 6493974564656153624584) (lf 974899) (lf 974899))) (node (node (lf 79791760605864921497911300) (lf 14630469643) (lf 828759099465662500) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 12214517814) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 1026920777310273590) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007261) (lf 8560181037701221892104) (lf 2007261) (lf 2007261))) (node (node (lf 14228299908) (lf 5771788299) (lf 972878686393663536) (lf 14228299908)) (node (lf 1531963) (lf 94562832187432) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 1117019159478976584) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293467) (lf 7305703363693911605260) (lf 3293467) (lf 3293467))) (node (node (lf 10625756950164884619280) (lf 125351037239303) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115691389105) (lf 954857684640104492) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643271) (lf 1103509463866605616) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408201) (lf 7305793440084505690132) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335429) (lf 9059893259) (lf 891813891624452122) (lf 1335429)) (node (lf 6862972516324592599178) (lf 136347495694360) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832672909) (lf 1026937269984591924) (lf 14832672909) (lf 14832672909)) (node (lf 1859763) (lf 7969732104954111623176) (lf 1859763) (lf 1859763))) (node (node (lf 9887652990688889487364) (lf 94567328481320) (lf 7969876235535350530084) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 12885491776) (lf 3959857203) (lf 3959857203)) (node (lf 48933972287513) (lf 954865381355978810) (lf 48933972287513) (lf 48933972287513)) (node (lf 140203706269886) (lf 828743704692031500) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143619768329) (lf 100061329932299) (lf 1044939579503476798) (lf 18143619768329)) (node (lf 855786745484361882) (lf 126450682724392) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401323098144) (lf 1026940568519524438) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162411) (lf 7969669061156398088212) (lf 3162411) (lf 3162411))) (node (node (lf 12013854883) (lf 11543085080) (lf 12013854883) (lf 12013854883)) (node (lf 6644392003) (lf 8043618180232095678508) (lf 6644392003) (lf 6644392003)) (node (lf 1908841) (lf 6124949611188743929864) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 5903651740395191353366) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 119855827861528) (lf 7969786161343779700768) (lf 1409392645)) (node (lf 103915460059301) (lf 15435874344) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569923) (lf 136347495694388) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 7010528434717234380808) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140957193) (lf 119852807553035) (lf 855785095410728998) (lf 1140957193)) (node (lf 30239992635415) (lf 17046683720) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 1144019866924679232) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 7969669056758351577100) (lf 3211529) (lf 3211529))) (node (node (lf 837756402512576650) (lf 1035930178205564986) (lf 1044953873154637912) (lf 837756402512576650)) (node (lf 96114251527134608588390430) (lf 1144019866924613672) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 59930430972003) (lf 9371981937213971415130) (lf 59930430972003) (lf 59930430972003)) (node (lf 3473717) (lf 6125057704176870785044) (lf 3473717) (lf 3473717))) (node (node (lf 125905692565637) (lf 102258474024984) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182403) (lf 981879282807259180) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040878283) (lf 7010429355525432049672) (lf 16040878283) (lf 16040878283)) (node (lf 3440993) (lf 6493992586751244533782) (lf 3440993) (lf 3440993)))) (node (node (node (lf 73735) (lf 1138740) (lf 8191327234213792120864) (lf 73735)) (node (lf 7449485359) (lf 12214255668) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237829) (lf 954863182198407222) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905775456473) (lf 1044936277747367944) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013723795) (lf 954857684640038923) (lf 8560181054193896308774) (lf 12013723795)) (node (lf 100617327796375) (lf 126458467762266) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1026937269984591944) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 7305649320498383061004) (lf 3326223) (lf 3326223))) (node (node (lf 10805829787) (lf 1026937269984591883) (lf 8560289158177139441734) (lf 10805829787)) (node (lf 140200551833775) (lf 126450683002920) (lf 140200551833775) (lf 140200551833775)) (node (lf 1099005867797004484) (lf 1103500665357533196) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3350935) (lf 7453232284685629177876) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952352403462) (lf 6442876952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457193447558) (lf 9371972904725949218860) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958119) (lf 7305586267904576503816) (lf 1958119) (lf 1958119)) (node (lf 3309935) (lf 7969786155846221561878) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 155655) (lf 3391869) (lf 8560262110191096102934) (lf 155655)) (node (lf 10920940892388331913224) (lf 116554675683352) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698504387) (lf 1035933474257109044) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 7305631303900850290696) (lf 811091) (lf 811091))) (node (node (lf 9195012228) (lf 1138784) (lf 8560081973902582349860) (lf 9195012228)) (node (lf 26941055115281) (lf 126456051843126) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526426882133) (lf 8486529194683838267446) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 8191327221019652587528) (lf 2089087) (lf 2089087))) (node (node (lf 84022336846697872777953286) (lf 9060483124) (lf 7969849220534656024624) (lf 84022336846697872777953286)) (node (lf 11585104751532957843482) (lf 1035922479140667432) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17047478490) (lf 1026937269984608340) (lf 17047478490) (lf 17047478490)) (node (lf 3244321) (lf 7969885229540465754124) (lf 3244321) (lf 3244321))) (node (node (lf 12886220958) (lf 126453166162016) (lf 12886220958) (lf 12886220958)) (node (lf 106115557171361) (lf 1116987273641361452) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805324288199) (lf 1044942873542066244) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162443) (lf 8781532965983954173972) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 196619) (lf 7305649331493499338784) (lf 1597575)) (node (lf 24741897609229) (lf 1144040757645852696) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 119852807929908) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 6494001586253917896712) (lf 958565) (lf 958565))) (node (node (lf 94567463469188) (lf 100064618266664) (lf 8191327236412815376420) (lf 94567463469188)) (node (lf 12550856883) (lf 12885688384) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 1026922976333447226) (lf 66526963769369) (lf 66526963769369)) (node (lf 3219847) (lf 7453151215494289850380) (lf 3219847) (lf 3219847))) (node (node (lf 48930482233365) (lf 1116992772475125814) (lf 972885284000301124) (lf 48930482233365)) (node (lf 105565801365676) (lf 864791188308672552) (lf 105565801365676) (lf 105565801365676)) (node (lf 6913024067) (lf 126450683084886) (lf 6913024067) (lf 6913024067)) (node (lf 3326251) (lf 6493947549655459119124) (lf 3326251) (lf 3326251))) (node (node (lf 8338730055520019054755) (lf 12885426200) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 864785691287486508) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 7010393326728413020168) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539287) (lf 6051252714582900473878) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630683653) (lf 126453166161944) (lf 891813892027105312) (lf 4630683653)) (node (lf 97318390243469) (lf 100067101294636) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 1144039658134208564) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 828759097586614280) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473609) (lf 125351036780555) (lf 972878685722574886) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 125358553464916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584816600607743361050) (lf 1026926274868330560) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326217) (lf 6125012663782550487052) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539877081226) (lf 105562176553024) (lf 7969885257028256448574) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 126450682888232) (lf 106115691405471) (lf 106115691405471)) (node (lf 59930430971941) (lf 1144039658134208608) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408183) (lf 7010501419716539875348) (lf 3408183) (lf 3408183))) (node (node (lf 1026915284114751620) (lf 126450682626072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 1116987273641639980) (lf 125908377182341) (lf 125908377182341)) (node (lf 15973761194) (lf 8191020976244990836744) (lf 15973761194) (lf 15973761194)) (node (lf 3375461) (lf 8560027923010472411158) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122439) (lf 12483387450) (lf 8781695102167609573408) (lf 1122439)) (node (lf 4228243495) (lf 14227767348) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 1144014369366540342) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521933528) (lf 7453340364479616499720) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7748434236364146507923) (lf 1035922481624170540) (lf 8781623047872106397734) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 15435874400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 119852807929928) (lf 14832853205) (lf 14832853205)) (node (lf 3326229) (lf 8560027917512914272268) (lf 3326229) (lf 3326229))) (node (node (lf 10671579287) (lf 9060483158) (lf 8781695132953935151192) (lf 10671579287)) (node (lf 9371810785588751548574) (lf 125351037239336) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1099005867796758692) (lf 1103489670912180246) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522881) (lf 6494019607249497178132) (lf 3522881) (lf 3522881))) (node (node (lf 1035923583015338118) (lf 102259413696536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 100061329932340) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 8559964864919107715080) (lf 16040911023) (lf 16040911023)) (node (lf 3391859) (lf 891813891356016662) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 3506557) (lf 7010483408616565243930) (lf 548875)) (node (lf 10994520702000933650442) (lf 6443155480) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1810635) (lf 6443040820) (lf 1810635) (lf 1810635)) (node (lf 2023669) (lf 8560009900915381501960) (lf 2023669) (lf 2023669))) (node (node (lf 221195) (lf 15435874315) (lf 909828290805055524) (lf 221195)) (node (lf 11215908654132681342992) (lf 12482838586) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348761) (lf 864793388808405050) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902398014) (lf 8781695088973470040072) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100615985488019) (lf 126452897726516) (lf 7969885249331675054128) (lf 100615985488019)) (node (lf 103916399648939) (lf 102258474123304) (lf 103916399648939) (lf 103916399648939)) (node (lf 139652943790238) (lf 8412697198885266473044) (lf 139652943790238) (lf 139652943790238)) (node (lf 3211559) (lf 5682272796012252938260) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 1117018061242564708) (lf 2885984291) (lf 2885984291)) (node (lf 869299194305118368) (lf 819749695953223724) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 135805726941351) (lf 1103500669518282826) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293515) (lf 8560181044298291658772) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 100064618266648) (lf 6494001599448057430048) (lf 1335443)) (node (lf 59926672416781) (lf 12482723880) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 136347495612468) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 7305658325498614562824) (lf 2007269) (lf 2007269))) (node (node (lf 647199) (lf 105562176487464) (lf 8781650068370359042084) (lf 647199)) (node (lf 12550824083) (lf 139650862661696) (lf 12550824083) (lf 12550824083)) (node (lf 1777876) (lf 1144016568389992506) (lf 1777876) (lf 1777876)) (node (lf 3293443) (lf 8781316788803793485836) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 954865381221548043) (lf 909835988728627270) (lf 1269787)) (node (lf 35738356211759) (lf 1144014369366392872) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789635) (lf 1117018059967332438) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 6493974571253223391252) (lf 3522861) (lf 3522861))) (node (node (lf 29140078370853) (lf 14630469656) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 94563771940908) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 8190984947447971807240) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440987) (lf 7010483406417541988374) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221568645) (lf 1105960) (lf 7305793446681575456800) (lf 13221568645)) (node (lf 792728653582860428) (lf 116559775957036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974708232082422267924) (lf 8043618185729653817398) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783975) (lf 8191147077034557440008) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812111379) (lf 136348502523944) (lf 7305766428382346068006) (lf 1812111379)) (node (lf 101717107957911) (lf 14630469718) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 1026926274868412480) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 7453178237092054122508) (lf 3260685) (lf 3260685))) (node (node (lf 4228128799) (lf 1035933476472012864) (lf 8560181070686570725444) (lf 4228128799)) (node (lf 140200686117047) (lf 116554675683368) (lf 140200686117047) (lf 140200686117047)) (node (lf 107598678076773038304280612) (lf 9371981942711529554020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 8191093040436098662420) (lf 3359035) (lf 3359035))) (node (node (lf 30239321546787) (lf 94563771711512) (lf 30239321546787) (lf 30239321546787)) (node (lf 56629748359235) (lf 8486484153190006341676) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315693613) (lf 5903633718300100444168) (lf 7315693613) (lf 7315693613)) (node (lf 3539301) (lf 7231871356900223533078) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122313) (lf 1105992) (lf 7305658340891777351716) (lf 1122313)) (node (lf 11879702695) (lf 15301640244) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 9150539923744552026166) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121530463204868280) (lf 7305793433487435923464) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 29138736029701) (lf 102263909990452) (lf 7305703380186586021930) (lf 29138736029701)) (node (lf 9076653868811560468630) (lf 136354743648356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 119853210615880) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 7305658327697637818380) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 126452897726550) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 1117018059967332392) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 1103486373316771876) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260741) (lf 7305703368091958116372) (lf 3260741) (lf 3260741))) (node (node (lf 26940786663461) (lf 954868679756480536) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 1035927976698888244) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958121) (lf 6272586614173472079880) (lf 1958121) (lf 1958121)) (node (lf 3539315) (lf 7231979443291280621590) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 8560027925209495666714) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 119853210615832) (lf 11611234467) (lf 11611234467)) (node (lf 14832722061) (lf 139646433034292) (lf 14832722061) (lf 14832722061)) (node (lf 2023651) (lf 828752500516749320) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 16644137080) (lf 1071957877390688292) (lf 1269899)) (node (lf 12953460909) (lf 12483035194) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332425) (lf 981886979388538938) (lf 53332287332425) (lf 53332287332425)) (node (lf 140203773386943) (lf 6051198665889813790732) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 819742003734659206) (lf 139647305891892) (lf 8191327243009885143088) (lf 819742003734659206)) (node (lf 855787295844221098) (lf 5771788328) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332555800609) (lf 1144030862041153620) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326247) (lf 828744804740546580) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 1117019160754192486) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 9150404810258172526636) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 5534653800828964536328) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424597) (lf 8191327227616722354196) (lf 3424597) (lf 3424597)))) (node (node (node (lf 872488965) (lf 116553869885451) (lf 8191102054232423186464) (lf 872488965)) (node (lf 11068532857727317475340) (lf 704552) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107586627) (lf 1035947767908483124) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 8560036922513145774088) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 116553870016523) (lf 828759099599880230) (lf 1302663)) (node (lf 1387172460461703188) (lf 786504) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16644776148) (lf 954868679756546112) (lf 16644776148) (lf 16644776148)) (node (lf 3514795) (lf 6272568601973985820684) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 102261024309255) (lf 1071965575314260038) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 1144016568389681192) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007331) (lf 1026940568519573594) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 7453205263087864905748) (lf 3309873) (lf 3309873))) (node (node (lf 55528894341157) (lf 16643981336) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 8043735273822407524396) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835916005) (lf 6051198663690790535176) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277151) (lf 8191075027137100775446) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074183301) (lf 11543085067) (lf 7969885240535582031904) (lf 11074183301)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 864791188845625398) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496543863466164312) (lf 891813890416492552) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094675) (lf 94561490010123) (lf 7969876236634862157862) (lf 10403094675)) (node (lf 135802102669479) (lf 16643981398) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920078253867162) (lf 9371972915721065496640) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 7969714092754625363980) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 9060483144) (lf 8560289157077627813956) (lf 6375596059)) (node (lf 105015911309471) (lf 1144030862041055272) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474425541) (lf 1103478674856214536) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211583) (lf 6494001592850987663380) (lf 3211583) (lf 3211583))) (node (node (lf 56628540203047) (lf 1116987273641295896) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 1116987273641721900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291503) (lf 6493929528659879837704) (lf 69826438291503) (lf 69826438291503)) (node (lf 3309933) (lf 6494019608349008805910) (lf 3309933) (lf 3309933)))) (node (node (node (lf 40134926016521) (lf 14228217940) (lf 7305676355290286866468) (lf 40134926016521)) (node (lf 12819226795) (lf 102266795671606) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 1035927976699150390) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007725) (lf 8560172030501967134728) (lf 1007725) (lf 1007725))) (node (node (lf 10000416900) (lf 116557292929076) (lf 7969885246033140170794) (lf 10000416900)) (node (lf 136352328261814) (lf 139654620758136) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701903) (lf 139646433230920) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162395) (lf 7453250294686092181516) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293663) (lf 139646433148939) (lf 53330676293663) (lf 53330676293663)) (node (lf 1441187619047604256) (lf 1144050653250650152) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798918) (lf 1103500667102363686) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 8781442893991406600212) (lf 3227975) (lf 3227975))) (node (node (lf 57727649128487) (lf 116553870278680) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745161) (lf 954865381221548084) (lf 57730333745161) (lf 57730333745161)) (node (lf 15973810352) (lf 7453178234893030866952) (lf 15973810352) (lf 15973810352)) (node (lf 3424633) (lf 7969876227838769135638) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 8560181045397803286550) (lf 155653)) (node (lf 57727649128457) (lf 136347495497752) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175256455500754599946) (lf 105558888153140) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007715) (lf 828750301493461000) (lf 1007715) (lf 1007715))) (node (node (lf 79791760605869319544422404) (lf 14630871130) (lf 7231916400593078714404) (lf 79791760605869319544422404)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1035927976699232310) (lf 1777753) (lf 1777753)) (node (lf 2007229) (lf 8781541966586139164680) (lf 2007229) (lf 2007229))) (node (node (lf 47830836387863) (lf 9328836660) (lf 999900284157935664) (lf 47830836387863)) (node (lf 34638576050203) (lf 94563771711528) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364418591) (lf 1144050653250650184) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326235) (lf 8560081960708442816524) (lf 3326235) (lf 3326235))) (node (node (lf 12886220958) (lf 125353386082400) (lf 12886220958) (lf 12886220958)) (node (lf 106115691389089) (lf 94563771777068) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608643239) (lf 134704671424600) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424585) (lf 7453367392674450538516) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597573) (lf 1138695) (lf 8191210137324945391642) (lf 1597573)) (node (lf 1417261) (lf 139646433230872) (lf 1417261) (lf 1417261)) (node (lf 120959836651660) (lf 1035944469373550644) (lf 120959836651660) (lf 120959836651660)) (node (lf 1728691) (lf 8191093033839028895752) (lf 1728691) (lf 1728691))) (node (node (lf 1206973497100812292) (lf 9060122664) (lf 7969885242734605287460) (lf 1206973497100812292)) (node (lf 3557187619) (lf 116561118134336) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865689) (lf 8043735281518988918842) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 7010429357724455305228) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233367) (lf 100064618610742) (lf 1071961177267748926) (lf 48930482233367)) (node (lf 12953559227) (lf 136347495333928) (lf 12953559227) (lf 12953559227)) (node (lf 1859683) (lf 1035947767908483158) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 8559964871516177481748) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 426008) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 837764095133827116) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 6272523563778688778248) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408215) (lf 7010456384819777716246) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483134469) (lf 9060483096) (lf 8560081971703559094304) (lf 2483134469)) (node (lf 95119232770189) (lf 16643981352) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 139646433230900) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 7305676339897124077576) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 9060483112) (lf 882806693175001126) (lf 2214731789)) (node (lf 34638307581975) (lf 14227783764) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 954868680561950784) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227913) (lf 8559964867118130970636) (lf 3227913) (lf 3227913))) (node (node (lf 981871590588432522) (lf 1116994971498381370) (lf 1071975470918910040) (lf 981871590588432522)) (node (lf 96114251522628260181950494) (lf 116553870278696) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 59930162520133) (lf 9372063002007264231514) (lf 59930162520133) (lf 59930162520133)) (node (lf 3506485) (lf 6272631656766815633428) (lf 3506485) (lf 3506485))) (node (node (lf 94569074278532) (lf 4832165912) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369674949) (lf 94564443144236) (lf 15369674949) (lf 15369674949)) (node (lf 16040681643) (lf 7305577260705321746440) (lf 16040681643) (lf 16040681643)) (node (lf 3490145) (lf 828752501456273430) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 12214255627) (lf 8560262115688654241824) (lf 188423)) (node (lf 3154468903) (lf 12482723892) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 100062001168438) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905775456441) (lf 1071957875511640072) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 94563771711499) (lf 7969903258232626429990) (lf 14161207443)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321755) (lf 1035944469373550664) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 7453223273088327909388) (lf 3195157) (lf 3195157))) (node (node (lf 10805829783) (lf 1035944471588290644) (lf 8781650087062056714310) (lf 10805829783)) (node (lf 140200551833759) (lf 136347495612456) (lf 140200551833759) (lf 140200551833759)) (node (lf 1099005867797004452) (lf 738671711003901972) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3375425) (lf 7969741118750436147220) (lf 3375425) (lf 3375425))) (node (node (lf 127005338427555) (lf 125351036878872) (lf 127005338427555) (lf 127005338427555)) (node (lf 15436669062) (lf 9372062976718496792620) (lf 15436669062) (lf 15436669062)) (node (lf 2089199) (lf 7453160220494521352200) (lf 2089199) (lf 2089199)) (node (lf 3342703) (lf 8191147084731138834454) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 8781623039076013375510) (lf 548871)) (node (lf 1400875) (lf 1026937269984591896) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 116553870278708) (lf 1663171) (lf 1663171)) (node (lf 811059) (lf 7453205256490795139080) (lf 811059) (lf 811059))) (node (node (lf 1122438) (lf 15301640199) (lf 855785095276511268) (lf 1122438)) (node (lf 35737416572945) (lf 136351656640566) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106603545) (lf 9371972910223507357750) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826438225983) (lf 8560262102494514708488) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517438318590189256710) (lf 125353386082356) (lf 7305793455477668479024) (lf 84023517438318590189256710)) (node (lf 11585104749883086422042) (lf 1116987273641295912) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967062686) (lf 1035944469373567060) (lf 14967062686) (lf 14967062686)) (node (lf 3277089) (lf 8781559983183671934988) (lf 3277089) (lf 3277089))) (node (node (lf 1573025) (lf 136348770959456) (lf 1573025) (lf 1573025)) (node (lf 106115557105825) (lf 1144008871808237612) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608413863) (lf 1103509465208782916) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195211) (lf 7453376399873705295892) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 1138712) (lf 7969732118148251156512) (lf 1204363)) (node (lf 59926403964965) (lf 11543085096) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989319) (lf 6443155508) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 828753600028393480) (lf 958549) (lf 958549))) (node (node (lf 253969) (lf 100059182333963) (lf 8560262117887677497380) (lf 253969)) (node (lf 12282388643) (lf 125357211287616) (lf 12282388643) (lf 12282388643)) (node (lf 66526426767385) (lf 1035930175722405946) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 7969660049559096819724) (lf 3227907) (lf 3227907))) (node (node (lf 48929945329673) (lf 1144014369366392843) (lf 999906881764573252) (lf 48929945329673)) (node (lf 1564735) (lf 100060390408232) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 136347495694422) (lf 6913024035) (lf 6913024035)) (node (lf 3391789) (lf 7453178241490100633620) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 589848) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 8412580083304722071596) (lf 13624729795) (lf 13624729795)) (node (lf 66527500754985) (lf 7305541231908302716936) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178841) (lf 6125039690877872898070) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9463472261) (lf 136348502523928) (lf 972878685319921696) (lf 9463472261)) (node (lf 103915728511117) (lf 102266124582956) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 1144040757645852724) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 7231916385199915925512) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288604689) (lf 125353654517800) (lf 999900283486847014) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 126458065109076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825607806998102042) (lf 1144019866924793920) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178765) (lf 6272586616372495335436) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 105562176667712) (lf 8560181067388035842110) (lf 1302559)) (node (lf 140200686117051) (lf 136347495497768) (lf 140200686117051) (lf 140200686117051)) (node (lf 57731139018789) (lf 1144040757645852768) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 7231862348601457147924) (lf 3424567) (lf 3424567))) (node (node (lf 125355869642884) (lf 94561490010136) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026937276495052932) (lf 1144008871808516140) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15973564586) (lf 8559955857719852957704) (lf 15973564586) (lf 15973564586)) (node (lf 3391845) (lf 8781388851895389683734) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1237127) (lf 12886007872) (lf 6494001601647080685604) (lf 1237127)) (node (lf 7449468967) (lf 704564) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 954863182332723254) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933496) (lf 7969849198544423469064) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1220629) (lf 1116987274648551468) (lf 8560289140584953397286) (lf 1220629)) (node (lf 9076653869361651925142) (lf 16643981408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810651) (lf 6443155528) (lf 1810651) (lf 1810651)) (node (lf 3162391) (lf 8781388846397831544844) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 9328918614) (lf 8781695136252470034526) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 126450683084840) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 1103490771094913056) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7231889370199221420052) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981061849222) (lf 981886979388424216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 981884780365135924) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718383) (lf 8781325793804024987656) (lf 17114718383) (lf 17114718383)) (node (lf 3424627) (lf 972878684648833046) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 8560009910810986151962) (lf 286739)) (node (lf 102816082665643) (lf 125351037157400) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663117) (lf 125351037042740) (lf 1663117) (lf 1663117)) (node (lf 2007267) (lf 6125057697579801018376) (lf 2007267) (lf 2007267))) (node (node (lf 352267) (lf 16643981319) (lf 972878685588357156) (lf 352267)) (node (lf 11215908654132681310224) (lf 116560715481146) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426882121) (lf 864793389479493690) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310388959) (lf 5534689831825006821388) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 86871553228934) (lf 126453166161972) (lf 8191246178216592326704) (lf 86871553228934)) (node (lf 103916399583387) (lf 105557411659816) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690051161) (lf 9150566961834990714964) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227943) (lf 5903633724897170210836) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 1144039658134208523) (lf 2886000675) (lf 2886000675)) (node (lf 869299194305052832) (lf 819749696624312364) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 131407143297191) (lf 1103503968992739416) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 8781541973183208931348) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 102258473893899) (lf 828753601639006240) (lf 1597587)) (node (lf 59926403915789) (lf 12885426216) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 139646433148980) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 7453232278088559411208) (lf 2007253) (lf 2007253))) (node (node (lf 81605370723245044590002182) (lf 105562444922920) (lf 8781695104366632828964) (lf 81605370723245044590002182)) (node (lf 837769598262853778) (lf 14227767368) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16644776148) (lf 8486529196882861523002) (lf 16644776148) (lf 16644776148)) (node (lf 3318163) (lf 5903633720499123699724) (lf 3318163) (lf 3318163))) (node (node (lf 10404224882845061103626) (lf 954865384912748602) (lf 972886383511928902) (lf 10404224882845061103626)) (node (lf 35738356211743) (lf 864793387331960872) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 1144039658134208598) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 828750302298767380) (lf 3178801) (lf 3178801))) (node (node (lf 55528357437477) (lf 786456) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734143692867) (lf 981879282807144492) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731139051561) (lf 5534689829625983565832) (lf 57731139051561) (lf 57731139051561)) (node (lf 3473755) (lf 7231844335302459260950) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 327691) (lf 7969876233336327274528) (lf 10000375941)) (node (lf 846773498580123788) (lf 11543429164) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974726246480931749908) (lf 837769592691966006) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783927) (lf 8560081958509419560968) (lf 17114783927) (lf 17114783927))) (node (node (lf 5570207763) (lf 136348770959400) (lf 7969849215037097885734) (lf 5570207763)) (node (lf 105015777091751) (lf 786518) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 1116998268757999680) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 8781343810401557757964) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 1035933476740448320) (lf 8191327254005001420868) (lf 6375612447)) (node (lf 140200686117039) (lf 1026937269984591912) (lf 140200686117039) (lf 140200686117039)) (node (lf 107598678058756990325784612) (lf 9372063008604333998182) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391803) (lf 8560027921910960783380) (lf 3391803) (lf 3391803))) (node (node (lf 30239724216359) (lf 981879282806915096) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 9371927868729675431980) (lf 47834058006599) (lf 47834058006599)) (node (lf 200118431940652) (lf 6051207670890045292552) (lf 200118431940652) (lf 200118431940652)) (node (lf 3359079) (lf 7969741119849947774998) (lf 3359079) (lf 3359079)))) (node (node (node (lf 40134925950981) (lf 589835) (lf 7969741127546529169444) (lf 40134925950981)) (node (lf 12819243183) (lf 15435874356) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 9371900852629469298742) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040507) (lf 7453367386077380771848) (lf 1040507) (lf 1040507))) (node (node (lf 46732801155093) (lf 105562444922932) (lf 8560081977201117233194) (lf 46732801155093)) (node (lf 136902151184567) (lf 139653278580836) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034767) (lf 1144034160575987784) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293463) (lf 7453232280287582666764) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 126453166162006) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 1144039658134208552) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 1103503965503078436) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 7453277320681902964756) (lf 3342661) (lf 3342661))) (node (node (lf 22542605918217) (lf 981890277923356696) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 1116992771199516724) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927409) (lf 6493947543058389352456) (lf 16040927409) (lf 16040927409)) (node (lf 3252619) (lf 8191210135125922136086) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 828753601236353050) (lf 1106053)) (node (lf 12550774955) (lf 1144034160575987736) (lf 12550774955) (lf 12550774955)) (node (lf 1810629) (lf 116554004594740) (lf 1810629) (lf 1810629)) (node (lf 2023635) (lf 7010501413119470108680) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 17046683655) (lf 7969849213937586257956) (lf 1400971)) (node (lf 105564995961004) (lf 125356808634426) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769429) (lf 102261024423994) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243271902) (lf 6124985642184786214924) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 18143619768341) (lf 837769590141796363) (lf 8781623053369664536624) (lf 18143619768341)) (node (lf 855787295844221082) (lf 119852807651368) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1585320401457348696) (lf 8486529211176512684116) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408169) (lf 7231799298206673846292) (lf 3408169) (lf 3408169))) (node (node (lf 12013838499) (lf 1144040758518464614) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 9371765739143089799212) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 5682227753418909384712) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473749) (lf 8560262109091584475156) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409359877) (lf 116557561364504) (lf 8560036935707285307424) (lf 1409359877)) (node (lf 11068532859376786243596) (lf 14630469672) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698586323) (lf 1117012562409111604) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 8781397851398063046664) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 9060401192) (lf 7305703377987562766374) (lf 1433735)) (node (lf 11363716796102272647188) (lf 15301640264) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 105559559307328) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 6493929530858903093260) (lf 3547567) (lf 3547567))) (node (node (lf 102815008776339) (lf 102261024309259) (lf 972888582535184458) (lf 102815008776339)) (node (lf 69823216705591) (lf 105557948629032) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 1035947767908532314) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 7969714097152671875092) (lf 3375413) (lf 3375413))) (node (node (lf 55528894275589) (lf 17046683672) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681115941660810297348) (lf 8486457131592242069548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712016103) (lf 6124985639985762959368) (lf 16712016103) (lf 16712016103)) (node (lf 3318163) (lf 8560009908611962896406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 11543863340) (lf 8191246169420499304480) (lf 13221666949)) (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 864791189785149494) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988264583272) (lf 909828288926007304) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013707411) (lf 819749693805658123) (lf 8560172046994641551398) (lf 12013707411)) (node (lf 135802102669463) (lf 17046683734) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920078253801626) (lf 9371981922920320254016) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 6272631652368769122316) (lf 3244303) (lf 3244303))) (node (node (lf 4228112407) (lf 126452897726536) (lf 8191327255104513048646) (lf 4228112407)) (node (lf 140200551866551) (lf 119852807929896) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108474425509) (lf 134702523547656) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277119) (lf 828753600833699860) (lf 3277119) (lf 3277119))) (node (node (lf 88858040197222780681601030) (lf 4832264216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 1144008871808598060) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1648378493358686254) (lf 828744803935240200) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3342701) (lf 7231889371298733047830) (lf 3342701) (lf 3342701)))) (node (node (node (lf 40134926082057) (lf 704523) (lf 7453250307880231714852) (lf 40134926082057)) (node (lf 16040452267) (lf 105565330604086) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 1116992771199778870) (lf 52232641372183) (lf 52232641372183)) (node (lf 958573) (lf 7453376393276635529224) (lf 958573) (lf 958573))) (node (node (lf 14228299922) (lf 116553870114827) (lf 855785096081817648) (lf 14228299922)) (node (lf 16644513974) (lf 819749693805658152) (lf 16644513974) (lf 16644513974)) (node (lf 52232909938767) (lf 1035953265466703944) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195163) (lf 7969759128750899150860) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293657) (lf 139647305891926) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926222913568) (lf 819749693805723692) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798886) (lf 1103489672657010736) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 855785094202769428) (lf 3260743) (lf 3260743))) (node (node (lf 57727112241161) (lf 5771952152) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098123534404) (lf 102260353220660) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1007735) (lf 8191047997842755108872) (lf 1007735) (lf 1007735)) (node (lf 3449251) (lf 8560172038198548529174) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 7969903249436533407766) (lf 286725)) (node (lf 10920940892388331929636) (lf 139646433034264) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1486230763019452426) (lf 981890277923356724) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1007699) (lf 7010483398720960593928) (lf 1007699) (lf 1007699))) (node (node (lf 79791760605869320014209030) (lf 1106016) (lf 7305703376888051138596) (lf 79791760605869320014209030)) (node (lf 35737416622121) (lf 12214599734) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348821) (lf 1116992771199860790) (lf 53332287348821) (lf 53332287348821)) (node (lf 1810621) (lf 7969903241739952013320) (lf 1810621) (lf 1810621))) (node (node (lf 47832447000599) (lf 119855827861556) (lf 1044936280431722544) (lf 47832447000599)) (node (lf 11585104751532957909034) (lf 981879282806915112) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105785658223678075989245982) (lf 981901273039814740) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178785) (lf 1044936278015803404) (lf 3178785) (lf 3178785))) (node (node (lf 1319070) (lf 125351037239307) (lf 1319070) (lf 1319070)) (node (lf 106115691323553) (lf 981879282806980652) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 1103490773510832196) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457353) (lf 7969876226739257507860) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204359) (lf 9060483083) (lf 828752502127362080) (lf 1204359)) (node (lf 26941055131685) (lf 1035953265466703896) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1117009263874179124) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 8560027915313891016712) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1206988890263601156) (lf 3489988619) (lf 8191246171619522560036) (lf 1206988890263601156)) (node (lf 3557187603) (lf 12885606464) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 954865382027067450) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346057) (lf 1026920777309929483) (lf 891820490707484740) (lf 48929945346057)) (node (lf 12685107373) (lf 139646432870440) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 1117012562409111638) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 8781325800401094754324) (lf 3260715) (lf 3260715))) (node (node (lf 12013887651) (lf 12214255640) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 9150422824656682041388) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 6493884492663606050824) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 7231817313704694988822) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 125353386082328) (lf 855785095008075808) (lf 4630618117)) (node (lf 103915460059277) (lf 17046683688) (lf 103915460059277) (lf 103915460059277)) (node (lf 981901281160872082) (lf 1035953265466703924) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798679) (lf 7453250292487068925960) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 6442778635) (lf 891813892429758502) (lf 3288473613)) (node (lf 11437260579116744491030) (lf 119860995244116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825608357357961242) (lf 9150539929242110165056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260681) (lf 8781325796003048243212) (lf 3260681) (lf 3260681))) (node (node (lf 981886983952621706) (lf 1144016568389681163) (lf 7305793463174249873470) (lf 981886983952621706)) (node (lf 106115691405495) (lf 6443040808) (lf 106115691405495) (lf 106115691405495)) (node (lf 59930162520101) (lf 1035953265466703968) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522869) (lf 6493992585651732906004) (lf 3522869) (lf 3522869))) (node (node (lf 125355869642914) (lf 119852807553048) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295801989) (lf 1026915279752052780) (lf 14295801989) (lf 14295801989)) (node (lf 15235375275) (lf 7453151213295266594824) (lf 15235375275) (lf 15235375275)) (node (lf 3514795) (lf 7231862349700968775702) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 12214951990) (lf 8781623044573571514400) (lf 319495)) (node (lf 4228243499) (lf 12885426228) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1026920777310076982) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775325369) (lf 7231979435594699227144) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013756563) (lf 981879282806915083) (lf 8191327237512327004198) (lf 12013756563)) (node (lf 135802505322663) (lf 139652607492186) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869909) (lf 1117009263874179144) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 7969732107153134878732) (lf 3227925) (lf 3227925))) (node (node (lf 12819112095) (lf 1144030862041055243) (lf 8560262138778398425162) (lf 12819112095)) (node (lf 7084410014100092207262) (lf 1035947767908483112) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9003056068993060733092) (lf 1103489670777962516) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408193) (lf 8560036929110215540756) (lf 3408193) (lf 3408193))) (node (node (lf 127005875298467) (lf 136347495333912) (lf 127005875298467) (lf 127005875298467)) (node (lf 126457193447558) (lf 100060390408244) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958063) (lf 7969669054559328321544) (lf 1958063) (lf 1958063)) (node (lf 3482023) (lf 8560081966206000955414) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3441021) (lf 8560289131788860375062) (lf 155659)) (node (lf 90067113590792198824411146) (lf 1117009263874179096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1794251) (lf 5771952180) (lf 1794251) (lf 1794251)) (node (lf 679987) (lf 7969714090555602108424) (lf 679987) (lf 679987))) (node (node (lf 1138699) (lf 15301640203) (lf 882806693040783396) (lf 1138699)) (node (lf 91880723694654925561987088) (lf 139650191573046) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348809) (lf 9371981917422762115126) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544902529118) (lf 8781623031379431981064) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 84023517546408279848181766) (lf 125351036878859) (lf 7969876242132420296752) (lf 84023517546408279848181766)) (node (lf 105016045559979) (lf 1144008871808172072) (lf 105016045559979) (lf 105016045559979)) (node (lf 139652943790238) (lf 1117009263874195540) (lf 139652943790238) (lf 139652943790238)) (node (lf 3195173) (lf 8560262104693537964044) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 139646433230859) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 6863008545114027376684) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 1103500669249847366) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244363) (lf 7969885233938512265236) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 9060024344) (lf 8560027928508030550048) (lf 1335435)) (node (lf 26941055082509) (lf 426024) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 125351037157428) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 7010510420318724866056) (lf 958517) (lf 958517))) (node (node (lf 385041) (lf 102258474024971) (lf 8781623046772594769956) (lf 385041)) (node (lf 12282388627) (lf 126456722931776) (lf 12282388627) (lf 12282388627)) (node (lf 103971162662587912732344344) (lf 1144016568389910586) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3252619) (lf 8191020978444014092300) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233353) (lf 864793392365174842) (lf 1044942878038360132) (lf 48930482233353)) (node (lf 35738356244535) (lf 1026920777309929512) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 139646433230934) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 6051252713483388846100) (lf 3440941) (lf 3440941))) (node (node (lf 29139809902627) (lf 14227767320) (lf 29139809902627) (lf 29139809902627)) (node (lf 14161600707) (lf 9371810775139363586092) (lf 14161600707) (lf 14161600707)) (node (lf 57731273269289) (lf 7453115184498247565320) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359067) (lf 6493974572352735019030) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 139647037456408) (lf 999900283084193824) (lf 10000343173)) (node (lf 103915460010125) (lf 105564659515436) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632900) (lf 837769591081353270) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130791) (lf 7305703361494888349704) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 126452897726504) (lf 1044936279760633894) (lf 1204243)) (node (lf 11437512784544503480342) (lf 136353669906516) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610379350171) (lf 8412697187890150195264) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 828747003226963980) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 1026926277217255488) (lf 8560262132181328658494) (lf 2214846491)) (node (lf 106115691372719) (lf 139646433034280) (lf 106115691372719) (lf 106115691372719)) (node (lf 59930162274341) (lf 1144050653250650208) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473719) (lf 7305649324896429572116) (lf 3473719) (lf 3473719))) (node (node (lf 1368103) (lf 819749693805658136) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 981879283209945132) (lf 1630279) (lf 1630279)) (node (lf 15168258218) (lf 8781316786604770230280) (lf 15168258218) (lf 15168258218)) (node (lf 3424613) (lf 6494001593950499291158) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1368199) (lf 12885426187) (lf 828753601907441700) (lf 1368199)) (node (lf 7449600047) (lf 14630469684) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 954863183003811894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 8191210127429340741640) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 29138736029715) (lf 100059182432267) (lf 8781650069469870669862) (lf 29138736029715)) (node (lf 9076626847213796245654) (lf 17046683744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810645) (lf 126450683002952) (lf 1810645) (lf 1810645)) (node (lf 3211543) (lf 828753600296828940) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 125353386082390) (lf 14966579355) (lf 14966579355)) (node (lf 9371810785588483047582) (lf 136347495694376) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 57731273482279) (lf 1103478676735262756) (lf 57731273482279) (lf 57731273482279)) (node (lf 3195205) (lf 7453250299084138692628) (lf 3195205) (lf 3195205))) (node (node (lf 1035927981531652230) (lf 1026922976333217816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745223) (lf 100062001020980) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718439) (lf 6051225685288554807304) (lf 17114718439) (lf 17114718439)) (node (lf 3473779) (lf 999900282413105174) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 828752501724708890) (lf 548883)) (node (lf 11745468587) (lf 136347495612440) (lf 11745468587) (lf 11745468587)) (node (lf 14832722117) (lf 126450682888244) (lf 14832722117) (lf 14832722117)) (node (lf 2007251) (lf 6272631650169745866760) (lf 2007251) (lf 2007251))) (node (node (lf 614411) (lf 16644104312) (lf 999900283352629284) (lf 614411)) (node (lf 11879702701) (lf 12482953274) (lf 11879702701) (lf 11879702701)) (node (lf 48934106505241) (lf 8486367067296275890234) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204310388927) (lf 5682263784414951669772) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100065692762246) (lf 136348770959412) (lf 8560181059691454447664) (lf 100065692762246)) (node (lf 105015911211163) (lf 4832264232) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690051105) (lf 1035944469373648980) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260711) (lf 6124994653782087483412) (lf 3260711) (lf 3260711))) (node (node (lf 6644097059) (lf 1144039659006836836) (lf 6644097059) (lf 6644097059)) (node (lf 869299194036617376) (lf 8412535047308448284716) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870068535266394310) (lf 1103509466550960216) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375445) (lf 8560199058696801173524) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597603) (lf 105562176487448) (lf 7305658338692754096160) (lf 1597603)) (node (lf 11068262641749675245580) (lf 589864) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 119853210615860) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7969741112153366380552) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 9060286504) (lf 828755801064947750) (lf 1302667)) (node (lf 29140480991253) (lf 704584) (lf 29140480991253) (lf 29140480991253)) (node (lf 16644776148) (lf 9371972912422530613306) (lf 16644776148) (lf 16644776148)) (node (lf 3326211) (lf 6051207673089068548108) (lf 3326211) (lf 3326211))) (node (node (lf 10404368998033136959498) (lf 102260353220619) (lf 999907981276201030) (lf 10404368998033136959498)) (node (lf 69823350956087) (lf 102260353220648) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892579) (lf 1144040757645852758) (lf 1892579) (lf 1892579)) (node (lf 3211569) (lf 7010483405318030360596) (lf 3211569) (lf 3211569))) (node (node (lf 29139809902597) (lf 15301640216) (lf 29139809902597) (lf 29139809902597)) (node (lf 55531042054213) (lf 1035922479140896812) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500509225) (lf 5682263782215928414216) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539291) (lf 7305631311597431685142) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074117765) (lf 1138728) (lf 8560172043696106668064) (lf 11074117765)) (node (lf 846771849111306380) (lf 119858310889516) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400518164) (lf 8412553067204515938358) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781943) (lf 855785093397463048) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 139646432772107) (lf 8560145025396877279270) (lf 1812127763)) (node (lf 105015777091735) (lf 15301640278) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 1144019866924875840) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 7305631306099873546252) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 1116998270033264704) (lf 8560262135479863541828) (lf 2080595991)) (node (lf 140200686117023) (lf 1035944469373550632) (lf 140200686117023) (lf 140200686117023)) (node (lf 107598678076771388835266596) (lf 134704670924888) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 8781388850795878055956) (lf 3440955) (lf 3440955))) (node (node (lf 56628540153895) (lf 1026915279751708696) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687899719) (lf 1026915279752134700) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999)) (node (lf 3457383) (lf 8191102048734865047574) (lf 3457383) (lf 3457383)))) (node (node (node (lf 22541666230281) (lf 1138760) (lf 8560036937906308562980) (lf 22541666230281)) (node (lf 16040468655) (lf 16643981364) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 100062001283126) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 7969876220142187741192) (lf 1007707) (lf 1007707))) (node (node (lf 46732801122309) (lf 4832264203) (lf 1044936280029069354) (lf 46732801122309)) (node (lf 12886417590) (lf 136354877866086) (lf 12886417590) (lf 12886417590)) (node (lf 69825498701915) (lf 125351037239368) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 828755799320117260) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 136348502523990) (lf 1318945) (lf 1318945)) (node (lf 175926223028272) (lf 1117019159478976552) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 1103512761596231716) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162439) (lf 7969786154746709934100) (lf 3162439) (lf 3162439))) (node (node (lf 57727112241189) (lf 105559559241752) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 1144014369366392884) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958065) (lf 828747002958528520) (lf 1958065) (lf 1958065)) (node (lf 3375481) (lf 7305793441184017317910) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 855785094605422618) (lf 1138821)) (node (lf 12550791339) (lf 125351037239320) (lf 12550791339) (lf 12550791339)) (node (lf 1613965) (lf 981901273039798324) (lf 1613965) (lf 1613965)) (node (lf 2023603) (lf 7231862342004387381256) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 17046683659) (lf 8560145024297365651492) (lf 1663115)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1116994970222919738) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204243271870) (lf 6272559594774731063308) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 13745439023113) (lf 837769595577647158) (lf 972881985465417790) (lf 13745439023113)) (node (lf 855787295844155546) (lf 6442876968) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12986944728738600517664) (lf 9150611997831264501844) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457321) (lf 7305586274501646270484) (lf 3457321) (lf 3457321))) (node (node (lf 15235063971) (lf 1144050654123114616) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 7084387488397454164012) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266164902) (lf 5903588682303826657288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 8560289130689348747284) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483101701) (lf 9060401176) (lf 7305676353091263610912) (lf 2483101701)) (node (lf 97318390292645) (lf 786472) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 1144034160575987764) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 6494019600652427411464) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 5771689995) (lf 7969786164642314584102) (lf 1433759)) (node (lf 1387172460461588500) (lf 15435874376) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 51133398212635) (lf 1026926274868215872) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 828744804203675660) (lf 3383707) (lf 3383707))) (node (node (lf 120409073901723) (lf 1026922976333217803) (lf 1044946176573243466) (lf 120409073901723)) (node (lf 69823216705567) (lf 105559559241768) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859747) (lf 1117012562409160794) (lf 1859747) (lf 1859747)) (node (lf 3391797) (lf 8560009907512451268628) (lf 3391797) (lf 3391797))) (node (node (lf 88255274414891845003001860) (lf 94560953106456) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14295802051) (lf 9150539918246993887276) (lf 14295802051) (lf 14295802051)) (node (lf 16712016101) (lf 6493920521460625080328) (lf 16712016101) (lf 16712016101)) (node (lf 3375457) (lf 6125057705276382412822) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 1105972) (lf 8560181050895361425440) (lf 13221798021)) (node (lf 3288719399) (lf 136350985551916) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785941) (lf 864791190456238134) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693419988264583256) (lf 972878683709308936) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161191059) (lf 837764092583575563) (lf 7969885243834116915238) (lf 14161191059)) (node (lf 105015642841255) (lf 14630518874) (lf 105015642841255) (lf 105015642841255)) (node (lf 990912328639266970) (lf 116554004594760) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 828752500785184780) (lf 3260687) (lf 3260687))) (node (node (lf 6375596055) (lf 139646433034251) (lf 8560262136579375169606) (lf 6375596055)) (node (lf 140200551866543) (lf 6443155496) (lf 140200551866543) (lf 140200551866543)) (node (lf 125909316706469) (lf 1103500665089097736) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309887) (lf 7231871355800711905300) (lf 3309887) (lf 3309887))) (node (node (lf 88859811084653856798556166) (lf 116553870114840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 8486529189186280128556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1648386740299874350) (lf 7010438362724686807048) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3162479) (lf 7231916392896497319958) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79790579942186610048679940) (lf 1138774) (lf 7969759141945038684196) (lf 79790579942186610048679940)) (node (lf 12819226791) (lf 12214403126) (lf 12819226791) (lf 12819226791)) (node (lf 65426780905495) (lf 1144014369366655030) (lf 65426780905495) (lf 65426780905495)) (node (lf 893021) (lf 7969885227341442498568) (lf 893021) (lf 893021))) (node (node (lf 116558232961156) (lf 116557561364532) (lf 882806693846089776) (lf 116558232961156)) (node (lf 136352328261814) (lf 837764092583575592) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451415) (lf 1117018059967332424) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 8560054939110678544396) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293649) (lf 1026940568519524363) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691421881) (lf 864785690750517292) (lf 106115691421881) (lf 106115691421881)) (node (lf 108203214755541699262988326) (lf 1103490772168654896) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293511) (lf 972878684514615316) (lf 3293511) (lf 3293511))) (node (node (lf 26940786647049) (lf 6443040792) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527523827993837576) (lf 981886979388424244) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 974947) (lf 6051252706886319079432) (lf 974947) (lf 974947)) (node (lf 3473785) (lf 8781532967083465801750) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 8191327228716233981974) (lf 548869)) (node (lf 10920940888539839889416) (lf 116554004594712) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12175256455500754599946) (lf 1026926274868150324) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007667) (lf 7231844327605877866504) (lf 1007667) (lf 1007667))) (node (node (lf 9195012228) (lf 786443) (lf 7969786163542802956324) (lf 9195012228)) (node (lf 35737416605737) (lf 125356540198966) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106603593) (lf 1144014369366736950) (lf 48934106603593) (lf 48934106603593)) (node (lf 16376365244) (lf 8191264170624869285896) (lf 16376365244) (lf 16376365244))) (node (node (lf 47832447049751) (lf 119852807651339) (lf 1071957878195994672) (lf 47832447049751)) (node (lf 11585104751532957909018) (lf 94564442800168) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612319) (lf 116554675699796) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211553) (lf 7453376395475658784780) (lf 3211553) (lf 3211553))) (node (node (lf 12886220958) (lf 126452897726560) (lf 12886220958) (lf 12886220958)) (node (lf 106115557171377) (lf 94564442865708) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777063) (lf 1103500669115629636) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490121) (lf 8560172037099036901396) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335431) (lf 1105944) (lf 7231862355198526914592) (lf 1335431)) (node (lf 26941055131661) (lf 1144039658134208536) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1144030862041055284) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 6272640657369000624136) (lf 991349) (lf 991349))) (node (node (lf 11610988677) (lf 9328558120) (lf 8560181053094384680996) (lf 11610988677)) (node (lf 3959873587) (lf 119859653066816) (lf 3959873587) (lf 3959873587)) (node (lf 53332287234073) (lf 981886979388653626) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 1035927979182309430) (lf 909834889216999492) (lf 18143619751945)) (node (lf 12953559213) (lf 837769590141796392) (lf 12953559213) (lf 12953559213)) (node (lf 6778806307) (lf 125351037239382) (lf 6778806307) (lf 6778806307)) (node (lf 3309867) (lf 6125012668180596998164) (lf 3309867) (lf 3309867))) (node (node (lf 15235113123) (lf 12482723864) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 9371783753541599313964) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498665) (lf 828739306377019400) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490135) (lf 8191048005539336503318) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 126452897726488) (lf 882806692772347936) (lf 2483200005)) (node (lf 103915728511141) (lf 11543150636) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 1117018059967332404) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 8191120055436793167880) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 125353386082344) (lf 909828290939273254) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 14227865684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357895706) (lf 981890277923536960) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293449) (lf 6051225687487578062860) (lf 3293449) (lf 3293449))) (node (node (lf 981886983751221386) (lf 1144016569262653498) (lf 7969876249829001691198) (lf 981886983751221386)) (node (lf 106115691405487) (lf 125351037042728) (lf 106115691405487) (lf 106115691405487)) (node (lf 59930430971973) (lf 1117018059967332448) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359031) (lf 828752501322055700) (lf 3359031) (lf 3359031))) (node (node (lf 125355399856260) (lf 125351036780568) (lf 125355399856260) (lf 125355399856260)) (node (lf 15369543813) (lf 1035922479141011500) (lf 15369543813) (lf 15369543813)) (node (lf 15973761226) (lf 7969660047360073564168) (lf 15973761226) (lf 15973761226)) (node (lf 3539297) (lf 7969732112650693017622) (lf 3539297) (lf 3539297)))) (node (node (node (lf 581639) (lf 12482723851) (lf 8560289137286418513952) (lf 581639)) (node (lf 7449468971) (lf 589876) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 1116992771199664182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136904835801273) (lf 7305766411889671651336) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161240211) (lf 1026915282369413164) (lf 8560262118987189125158) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 15301640288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 1144030862041055304) (lf 6510321749) (lf 6510321749)) (node (lf 3277077) (lf 8191093036038052151308) (lf 3277077) (lf 3277077))) (node (node (lf 14966595743) (lf 119856096297046) (lf 8560289168072744091736) (lf 14966595743)) (node (lf 9371810785588751548590) (lf 1144034160575987752) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1099004218327990436) (lf 972858891627593748) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440961) (lf 8781397857995132813332) (lf 3440961) (lf 3440961))) (node (node (lf 819750800901554310) (lf 1026920777309929496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 954863182198259764) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718439) (lf 8191029983444245594120) (lf 17114718439) (lf 17114718439)) (node (lf 3359091) (lf 882806692101259286) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3473789) (lf 6125039693076896153626) (lf 286731)) (node (lf 10994466657705893576714) (lf 119852807929880) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663173) (lf 119852807815220) (lf 1663173) (lf 1663173)) (node (lf 111830139851395718072385586) (lf 8191075019440519381000) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 106507) (lf 15301959780) (lf 891813892295540772) (lf 106507)) (node (lf 11215841098488869093392) (lf 105565599039546) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769431) (lf 864793387868880954) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529086) (lf 8560289124092278980616) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84023517546408279781031942) (lf 125353654517812) (lf 8560172052492199690288) (lf 84023517546408279781031942)) (node (lf 105016045559963) (lf 100059182432296) (lf 105016045559963) (lf 105016045559963)) (node (lf 17047478430) (lf 981901273442500692) (lf 17047478430) (lf 17047478430)) (node (lf 3162407) (lf 8560289126291302236172) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 1035953267949748324) (lf 2617548835) (lf 2617548835)) (node (lf 869299194305118384) (lf 7084369473998944649260) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 127008828350631) (lf 1044943973053694022) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260747) (lf 8191246162823429537812) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597579) (lf 9060122648) (lf 8781388857392947822624) (lf 1597579)) (node (lf 59926672416805) (lf 12214255656) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 126450683002932) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 7231871349203642138632) (lf 2040053) (lf 2040053))) (node (node (lf 647185) (lf 102263909990440) (lf 8560289139485441769508) (lf 647185)) (node (lf 12550824099) (lf 136352327729216) (lf 12550824099) (lf 12550824099)) (node (lf 16644776148) (lf 9371927876426256826426) (lf 16644776148) (lf 16644776148)) (node (lf 3285391) (lf 8559955859918876213260) (lf 3285391) (lf 3285391))) (node (node (lf 10330573015638421438472) (lf 102263910105146) (lf 1071964475802632260) (lf 10330573015638421438472)) (node (lf 69823350956091) (lf 1035927976698888232) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876195) (lf 1035953265466703958) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 6125039689778361270292) (lf 3457325) (lf 3457325))) (node (node (lf 55528894275619) (lf 704536) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235342531) (lf 954857684640268332) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 7969624018563054534664) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391835) (lf 828750302432985110) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 327687) (lf 1044936279357980704) (lf 11074084997)) (node (lf 846773498580123812) (lf 11543314476) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974726248130400632852) (lf 837769592020877366) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 7969786148149640167432) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 126453166161960) (lf 1071957877524906022) (lf 1543675923)) (node (lf 101717107957927) (lf 139652204838996) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 8486484164185122619456) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 7305604284502109274124) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 1026926277485690944) (lf 7969885260326791331908) (lf 2214846487)) (node (lf 106115691372703) (lf 116554004594728) (lf 106115691372703) (lf 106115691372703)) (node (lf 107598678076773038304280644) (lf 9150621013826612281444) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522871) (lf 7969732111551181389844) (lf 3522871) (lf 3522871))) (node (node (lf 25841275035683) (lf 94562832187416) (lf 25841275035683) (lf 25841275035683)) (node (lf 47833655337027) (lf 8412697176895033917484) (lf 47833655337027) (lf 47833655337027)) (node (lf 130857051963562) (lf 5682272789415183171592) (lf 130857051963562) (lf 130857051963562)) (node (lf 3457381) (lf 828753600967917590) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1630343) (lf 589831) (lf 7231871364596804927524) (lf 1630343)) (node (lf 11879702699) (lf 786484) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834291348) (lf 8412670160794827784246) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9187586568371679461560) (lf 8560145008904202862600) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 46732801122323) (lf 102258474123275) (lf 828759099868315690) (lf 46732801122323)) (node (lf 9076653869361651826838) (lf 126459138850916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 136347495612488) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 7231871351402665394188) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 125351037157387) (lf 12819095703) (lf 12819095703)) (node (lf 9371806279240076607646) (lf 1035953265466703912) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 61029942616135) (lf 101166076616740) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227973) (lf 7231916391796985692180) (lf 3227973) (lf 3227973))) (node (node (lf 8486322024707295297670) (lf 1035930175722176536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 1026920777309929524) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718383) (lf 6125012661583527231496) (lf 17114718383) (lf 17114718383)) (node (lf 3506547) (lf 1044936278686892054) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 7453223280784909303834) (lf 548899)) (node (lf 102815948431523) (lf 139646433148952) (lf 102815948431523) (lf 102815948431523)) (node (lf 13624713357) (lf 136347495497780) (lf 13624713357) (lf 13624713357)) (node (lf 2007219) (lf 6493992579054663139336) (lf 2007219) (lf 2007219))) (node (node (lf 1155211) (lf 16643981323) (lf 1044936279626416164) (lf 1155211)) (node (lf 12953460911) (lf 119859250413626) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882073) (lf 954865381221662778) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204310257855) (lf 5903624713299868942348) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 100066162565254) (lf 139646432870411) (lf 7969903263730184568880) (lf 100066162565254)) (node (lf 102816351084699) (lf 116553870114856) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 1117009263874277460) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 6272568606372032331796) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 1117019160485757030) (lf 11208532131) (lf 11208532131)) (node (lf 869298094524989600) (lf 8486322023603420708908) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9076870068535266394278) (lf 5460866824533992112136) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 8781559987581718446100) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 9060286488) (lf 7969741125347505913888) (lf 7158066364012550996100)) (node (lf 11068532859376786292772) (lf 14227767336) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107619411) (lf 1026940568519524404) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 8191102041038283653128) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 116557292929064) (lf 7969759143044550311974) (lf 1433739)) (node (lf 1387172460461703204) (lf 14630469704) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 2031833) (lf 9371981919621785370682) (lf 2031833) (lf 2031833)) (node (lf 3449251) (lf 6124994649384040972300) (lf 3449251) (lf 3449251))) (node (node (lf 10404369013426501148682) (lf 981886979388424203) (lf 1044943977549987910) (lf 10404369013426501148682)) (node (lf 69823350956079) (lf 1026922976333217832) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504007363) (lf 1144050653250650198) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 7305631310497920057364) (lf 3244337) (lf 3244337))) (node (node (lf 55528894308389) (lf 15435874328) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953868501719538221060) (lf 954857684774584364) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257893) (lf 5903624711100845686792) (lf 15638257893) (lf 15638257893)) (node (lf 3211615) (lf 7969714098252183502870) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221601413) (lf 11543085063) (lf 7453376406470775062560) (lf 13221601413)) (node (lf 846773498580074636) (lf 11543511084) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510599237843) (lf 8486340043499488362550) (lf 121510599237843) (lf 121510599237843)) (node (lf 2039929) (lf 882806691161735176) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 139647305891880) (lf 7305793449980110340134) (lf 10134659219)) (node (lf 101717107859607) (lf 15435874390) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867210) (lf 8486529200181396406336) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 7453205258689818394636) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 9060401224) (lf 8781623064364780814404) (lf 4228112411)) (node (lf 105015911309487) (lf 1117009263874179112) (lf 105015911309487) (lf 105015911309487)) (node (lf 107598678076773038304034852) (lf 1103464381204840456) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522875) (lf 6272640663966070390804) (lf 3522875) (lf 3522875))) (node (node (lf 30239724199971) (lf 1035922479140667416) (lf 30239724199971) (lf 30239724199971)) (node (lf 98530627489893313900199942) (lf 1035922479141093420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438291535) (lf 6272568599774962565128) (lf 69826438291535) (lf 69826438291535)) (node (lf 3195245) (lf 8560036930209727168534) (lf 3195245) (lf 3195245)))) (node (node (node (lf 40133852274697) (lf 14227767307) (lf 828755800930730020) (lf 40133852274697)) (node (lf 11745452199) (lf 17046683700) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 1026920777310191670) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007675) (lf 8191237149027105013768) (lf 1007675) (lf 1007675))) (node (node (lf 10182981044251920580612) (lf 9328721972) (lf 7969849217236121141290) (lf 10182981044251920580612)) (node (lf 136352328261814) (lf 139653412798566) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701911) (lf 136347495694408) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408153) (lf 7305676342096147333132) (lf 3408153) (lf 3408153))) (node (node (lf 35736342749209) (lf 136348770959446) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926223028256) (lf 1144040757645852712) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 134702523793446) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 8560081965106489327636) (lf 3211591) (lf 3211591))) (node (node (lf 26940786663433) (lf 1026926274868150296) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 102259413696564) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908913) (lf 7010456377123196321800) (lf 1908913) (lf 1908913)) (node (lf 3408249) (lf 7453367393773962166294) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 882806692369694746) (lf 1204357)) (node (lf 12550758563) (lf 126450683084824) (lf 12550758563) (lf 12550758563)) (node (lf 1810573) (lf 116554675683380) (lf 1810573) (lf 1810573)) (node (lf 1859795) (lf 7305649318299359805448) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 94560953106443) (lf 7305793448880598712356) (lf 1155085)) (node (lf 3691421747) (lf 139650460008506) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 1144016568389795898) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204243140798) (lf 6493920523659648335884) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 48929945346069) (lf 100064618528822) (lf 999903583229689918) (lf 48929945346069)) (node (lf 846779546229620890) (lf 125351036878888) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585320401457315872) (lf 9372062998708729348180) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522857) (lf 7453160227091591118868) (lf 3522857) (lf 3522857))) (node (node (lf 11476983971) (lf 327704) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 837764093523214380) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 6051162634893771505672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 8781695095570539806740) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630585349) (lf 5771558923) (lf 7305703374689027883040) (lf 4630585349)) (node (lf 97318390292621) (lf 15301640232) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 125351037239348) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 828755799051681800) (lf 8523800679) (lf 8523800679))) (node (node (lf 95668115947654) (lf 119855827861544) (lf 8560081975002093977638) (lf 95668115947654)) (node (lf 1499191) (lf 16643981384) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 1116998268757803072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7231799293808627335180) (lf 3178761) (lf 3178761))) (node (node (lf 120409073868947) (lf 1026922978950807610) (lf 999917876880851032) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 1026926274868150312) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 9371972930014716657754) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 8781370836397368541204) (lf 3424565) (lf 3424565))) (node (node (lf 125905692565667) (lf 3489988632) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 9371900847131911159852) (lf 15369543875) (lf 15369543875)) (node (lf 136355080093924) (lf 828743704423596040) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408225) (lf 6272631657866327261206) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 425995) (lf 8560199065293870940192) (lf 1105927)) (node (lf 4228259887) (lf 139649520484396) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 8486367065097252634678) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988130267224) (lf 999900281473581064) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10403111059) (lf 94562832187403) (lf 8191246172719034187814) (lf 10403111059)) (node (lf 105015642841239) (lf 125358956118106) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 116554675683400) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 7010501415318493364236) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 116557561380948) (lf 8781623065464292442182) (lf 6375858207)) (node (lf 140200551866527) (lf 125351037157416) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474179749) (lf 1103463281961631756) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326271) (lf 7305658332095684329492) (lf 3326271) (lf 3326271))) (node (node (lf 88859811120685952419553286) (lf 5771788312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13356253318) (lf 9150611975841031946284) (lf 13356253318) (lf 13356253318)) (node (lf 13503584176538181550126) (lf 7231799291609604079624) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3285391) (lf 7305703369191469744150) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760533807327459983364) (lf 14630469639) (lf 8560054952304818077732) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 116560447045686) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 981884780768084022) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711434936395595868) (lf 8191246156226359771144) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 116558232961156) (lf 9060401204) (lf 891813893100847152) (lf 116558232961156)) (node (lf 16644571321) (lf 864785690750451752) (lf 16644571321) (lf 16644571321)) (node (lf 69825364451407) (lf 1144039658134208584) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 828759097855049740) (lf 3277083) (lf 3277083))) (node (node (lf 10625612834976808763408) (lf 1117012563684425818) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691421857) (lf 94562832252972) (lf 106115691421857) (lf 106115691421857)) (node (lf 108203214782563847118569510) (lf 1103500667773452336) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342663) (lf 999900282278887444) (lf 3342663) (lf 3342663))) (node (node (lf 57727649128485) (lf 125351037042712) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532535098123517960) (lf 1035930175722176564) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 974931) (lf 6125039683181291503624) (lf 974931) (lf 974931)) (node (lf 3506553) (lf 7969885235038023893014) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p30281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20400292a0a57f0e340c1521b8166486c085477981661b5c36d88030fe61afc3bc807f000e0f5a95ec06d2579004e1618012a57b09c405f46df81661b7c95dc7bb0fc2177a952c0c9084a4a92958d2b101654ae604d80bea56f02a405052b5850202fa959c09b04f602fa958c6db0d860202370c6e101654abe3458342a55b119425c52ab80c2048408552a9865a05fa953c2bf03cd4a9610183f10d5b018435652a38dae02ca950c1cb03b94a3e94780b2a53f199c17c47e990161fa430746d38da61c5a593c32f164d4a7603081f3007a01f294dc29907254a663618736a52f00e405052958242031c0fb825d00254a4e030803f07ee01fa948c373052547fe34585de8027018491387bb0e2e076c009800523fd489e03086c70de6489a90ad21503bd4a3e36e875b8fbe1d6a946d21d0df9100e00c80b308061a9a393c7bb0e4d4a2e06b9286a51301648d7411580d60452943c06b02e2044a942c06b01ae4a123b7c7f30edd4a160b181128eff1d843bf40a9815202ca941c0550487090c940c199038549fe36c80b2a4fb0a64129520f832e483a93dc65705fd49e636186cea4ef0354084420d8606083293ac4e3086e13c4262527389e235228f5c06d23d549c6139836aa4df4954102926d8e3a1ff292ac62724a90dee143837aa4d70cbc1ba526990321d4e4058752a4cf487438447258fbe1c92932c667096d0f7e03783a307bd498e02c80f88da71eec369471582ce061a124c09704921c52930c7f90ecd497e3dd86b0a4bb196c92dc67f0fee202c40452598e821c763f2871ca4af01ac06b81148d731ae43ce51eb84e247aa8dad1b50a39495631b865aa4a720643d7c80b0f5d494631e865b058e07e41ba47f98ff61fe2927c6df01651e5e40587968ec718b415082b88ea30dd43b187508d23190427b8690a49b0a8415b524b82d60dba924c2a706760c1a40ac817102a4792923c01d011148ee31682a124751c8e10780b308061c8a390c8030e41022e034808aa48b05cc05f5243832615dc0f047138fe61c4a920c16f05aa045a361c7f30d85045e0358116a46b01940fb9234a47f0e0c0c4523d80c602cc90d810ea4770adc8e88306a473205c3a852238c5a0adc8f1865a8d9b488c36652378e46488e911828e809b01340445235807601f2919c8050d9947c68f8828ea313183c33f91890fcd1af635e8690a3f3183c8fc87c8a4571c4490cc8050e45485690c87128e1f019491546b3829a02cc05180a98dae200c365404b812e012c05446a58e1e1c5c35286b30d7e1df490a52318db602ca356c0b30dae1b6c35286ad0d7e1de490ad215010148be3f98778a45b1c5c3dd877ca457064c0ee5229873e11ec1ee522780fa000c0845225809e0222911c8050e69488604e80bea43f486c0595217a42e02ca90ec7f30ddd486e37792198fe61b6a90bc6dd0b12042239cc6b30e71485600383d8a3db025c8f646eb90061baa900c0632401484e031803d018e0484908c07d23df02cc8f786bea41f09f403682d303cd48363ef86fea41706dc6935209809602228fdd1fb0e1d1dd60aa81088df7200c38746af900a1bea354c8030ee9100e40286d8801704d437d86ff0d521abc36c878f0166002c20152078e0a0602902c0552407025c054520181aa02cc36b86d90db61a9435486ad0e0a1bec3778181026a13c4085471580aa02a2378c6f10fbe1c528ffc10900fa47f637591fb90061afa371c8050dc547e640b87e6a3ef1acc38b51f589fa294a0e5c71701661acc36f41c5838a00840e54145813205128f9c19303b547c6059873323df200c36b51ed80a602a28f5c19703cd47a623280fca303008c01a81c2900f014404446bd902a1af4403867e829302640a443698c6e46021b3c369017a0d9a3a7c5e70d391aee35d874ea3a347443a851e78342068c31246b98d721ffa8f2c63723a9471e8e38750a3c71fdc39ec80b0e791ade3fc86b70ece0dd28f0c28306e9477e32283d508fd47760b9850ea3b7193c31782f30cd9471631791c4a3b3067401b47638d7a1d8a8ebc6430d211d1e40b8746a3ab19cc348473f8e7e0ddc35b8766a3a720548e8c8170e75468615c867f23421cfa32ec6270cb9473e2758686a39b041416451cb853e075416347eb8fd6183a3ccc7fb0f314726325869c8f5b1e5440b87aca38f205c3fa51c58b7619a28e1c6b70e960b228e0c7950f43205c3d051bf8ff61cfa14bc297017d46f632484912377041424051b984f208828dbc51b236b1fe43fd87c08ac318c42b051b38c56121c219844ca36306641208220a35f035c07c51ad81f200c40e351ab864a0c7a8d4c1710a15469e1938686a34b1dec2c4c7df0de10f861f085818b02162431251a38cfe1f348d0c7fb101906760cd819d0c49467e03783dea33b192c284519b81ba11128ccc1670a1519be326866ea32f058c0c251958172061a338c62f0ce1464e317864b0cd946460b38184a31f01bc1d183e0811301a4044518d8c7a12a432e518b898619fc3d69189902e201a8c3c19f04414616313865b0aa21fdc3e5c80b0f95460e2c99170a303196c347917f8fea45f640b8814a2f7039c0a151798c4e16d4252865ea2ef189c31e865ca2eb10f421f8036a2e719dc153832d060945c60cf827703dd45be271867509e210dc261516d83aa081232cc6270cb1) (ReplayFast.packedGroup 6 0x4d360b380bea697018c23d880d234a043a9a4c04100c6030c0508805268f1bac3654fe59fca0fc47ef5345807e032410183f701014d0e29a85c6867f097c1b9924f0eba0cfa885c03f07d60f64785d2c900fd3c1e783911107ea442a783c3eb07de443276bcf0b0aee3c1a6d6cdad1c16030476b4dad818e030c6d65341804a050a99fc4d322f54cf60ad82c302114cd699a818a85a30454168919ea67705bc08952dd8a7a4b7299cc4bb0a154cde3448510a66b014c08084ed0c660e2a168c2d105b64cce1d783ad0c4947ee8fd81dca4ef0b0c93b86f103b50e2e1c58686a6631f743d884c2a65f063c94e91fb03b54cb602991aea65700c407c5329870e1a1a993c2bf022d4c9600f8088a64714bc2b053218bc6172a98fc4e30fd91b7603586dca63b05cc1b25291870a4a42125c24b0d0d4c6e1b682a9063d0d261a480bea48b09cc922531982e64ad298bc5350b994c561cd83d6a62705bc03592b4a623044c987c033233d4c360c080a3261748cc3835309874e0f2a983c25d0ae2176a982c52f0b994c0e37286cea6031b3c05152ff85420c1297ec4ed08d14bee15b873d25f31d941ba52f78c5e1a1a933c51708e60604933810aa5eb11ec08752078f8a481a979c44b01ed4bc6085928d02694bbe0b9850aa5cf4b9c1b252ed804e070a975c73905254ba62768686a5cf0a0434d52e580820282967c6990a1d4b0e34c828106d94ade8d18554a5571e9c3f352a582de045a951c41f0d0d4a862af81c4a52f0e8c1e543a787520e9c312529580fa47f43ba529182ca060a924c7470e7548de12d8225032248dc107524381ae044a91dc6c12466028a914c1210ee90bbe90c875885cf0b9c30e82ee8db701b436d51ff885e47fa900c1592401002e04a800aa42b023c95b521380ca4a828ebc06524291af633986bc87c301bc1f051ad812a4a92352c0670d49205e0a79212841b024c106481384be4a42408c0952585203e0339242901b109c91443698ce60da2405c059235920160a792ce900701bc05f47fb829e4aaa3f9c14f25291fc604792968fd719dc91d47e58cee49223f1c05903851f8633991d681030184040407d80c201f2041c061010501fe030807e810b018404244cb8cea132a263c675098d130e33a84c28aa718a42a945558c521552099c0910265076e03281da814b023c052420f8126083a09ac091026904e6048813887b3019c1ec40a1811e0282202c09508090f5e03383d687bb019c1ee43db80ce0f6a09bc091026d078603281e083bb01940ee41df80ca077a087c063021d042e031810a821b018c086410980c60422051c08f01450aee31682ba857318b415c42bd8c5a0af2228c62b08a11156315845488a718ac229444f8c56113a15bc62d056d08460498210880f0254203465b8c4e196a346c6730d190c1633b8304899319d426444c58cea1312185c67706150c2633b8308860f19dc183465f8c4e197a226c62b08991a3e339868e8aaf18a42ab454f8c52153a2a8c6290aa11f763fd87ea8f4b1fec3d247838ff61e0a3a5c7fb0e951f363fd87cc8fb3202c3f8472b90161caa355c7f30d551b963f986e48f8b200c95146a390061a8a3c4c8030fb91dae40187888ed31dac3b447578ed61d5a3a2c76b0e891cc63b587308e3f1dac38f47c38f8a1f0a3d3c7c50f4d1e763e2879c8f0f1f143c347d58fca1f523c2c7e50f091f3e3f287ce8fa7205c3ec4761902e1f4a2e9c7610ba51f5e3b087e28ee71d843b947bb8f761f5a3efc7bb0fc11ee63ef87b88e171f7c38546b5900a1ad2353c8050d4d1db6402876c8e1b2014386467f902619fa404c8110cfd1fc6404867e8fdf203c33f47ed901a19fa307c7f10c1d1f9e3f7860e8fb71fb430747d98fce183a2e9c7db0ba51f5e3ec85d28d6b1f5c2e940198d6a0062358c6b100311aae35580188d4f1a9c00c46a38d460062971c30302ae099419f51f380ca47ca3bac0d500c61dd296fc14d25bd4936316924ca4eb19d493a46918ce61a428dcc09b237119be317866ea363026c8d845638c62158a8c1c06d2305079e03681e683df01b40f741eb80da07aa0f4c06d03d107b603681ec8443026c11051878136461a334c62f0cd111a63198468823301ac08c411380d6044a2b4c6310ad1159631885648acf18c42b3446f8c6611ba235c63308d5119e319846688db18cc236466b8c5e19aa336c62f0cd945ee04c917a828702640a14141813205020a3c099028d0f8e03783e2a38b19348e252e18756467a8b8c06d22e14b7e04880d102654b7629d8036a5b71d04397c7e50e5d48d60649234a5b30c9c12752d782c6045a96ac25f01960dcc146527782ae01941619276a51f13f427d928f06850f9603783e4a5a7059c28747258bc61a8237fc7250dfd4b46913875d8f761d7292fc4f717811e4e3b087928df3200c37c4043811e0314116804301411c5e00c925f0e2d4b3e067811b02114b3604c816d017d4a9e06c80368dbb058c05f40b38dba02ca359c0c30d65021e0138021010d2a3e53c8335151d1bbe05f802b02251b9e3ef86e68db7018405980610db61fcc37792a702114b2e1b9817ea5931aa435f52c78d5e1dda962c06d0b160f8a36cc0b30f161b62961c39f080d485690a80b2a3e7098c8f952c18eee1e2e402878aa57309bc95c46d780c202cc36b88030d7e)) (q (ReplayFast.packedGroup 6 0xf9c1eb547595aa123c5735473831e51c613581dca8df008c014802f006a45d4235546d8a6a173aa35c58b2801410e82181f7207551a60688134a8cf194c34e546584c20314918546389a60522a30d1e703cd517e20285db0fbe1e42a2ec4bf02714abe0af826d255d043e0aa80d5021d516e031815d249d516613181e0a5e3055406a811b25e10a260338577012a064c14481dd1e2f3c5c38c42898512515e10787291e2f1f5c2ed428985123c5c2ed5455879201642b3545382f64dc432f53cb86464f2a485ca71136a03cc56448c7a8a6231c0d8890aa8a706e40d988a28ddf01ac377545186461a1aa27c5e70ca21a6a9dac6390cb111461da93b508a218243068555285e0ae29dac79b0f3e1f3c3a293b4a85b182c15d45ff8bfe1804a16544d8ca60d4434f544b82ca4f8aa24c6370cb14ea61da93a8889318242248554a88f103421154458a5e08542e4544389c613d426154418ba206cc143823aa87f0cd41bb5317813a026c98b512fa25e398c1f59138a87b38ac86183eb218947ee93e822a90b747ec040422b90d208ac42d889892f70cac3a7c6510e9d25ae1168ef492cf06cc2ab485b90b621f2432c96712d613d44bd485b816a216c28588650902508ca1e888909e2220aa1ec82b020a3fb28c6c0b7005a079a42dc4811076216c33584eb013a025c017801d0b7a0f2c211485b816a027404c861b0c96143c26f422b84562222119c7e70f3a1132115c85b10ca08ac41d86270cee027404d88831056138c8c687f70fb21744982888e84571204432863d0c4e19dc04b809b10f2139c24d88610cba1fdc39e87d9249a08cc1158ef4a877142c35054398baa1a3aa1bc5e10bf150d63a288010cb950ce04b801d013600b40e38254a8631544a17c7cf0e8149f6193927ca84f0a7c15c4f3588521b7a78bc7df249d3c46313833b06d1257e3188686921f1fdc39e924c9197243c0d881b91195243e45381b3121d24ce24e8435089d1206a118481003a0224432882b10aa20ec44180b510ea21f4285888900f604142788de69077027404c84e9284d120641d848110c920ee415886101e621e2240c09d013220ec78b84e109ca21a4415886111060a9c15c935109b61cec218887d09de1e8432481050916120241dc02b003a03e4a11809b013220ec49988fd054e0ae439d874712be19240828f1105913c5e015801d01f202dc01681e70112508c04d809910d220ac4308855054e0ae439d87430e8e1e7478b8f35285e36cc082887ca85f0a9c090812d1e220b242ff844e9e6b3cbc6db8f13058607dc79a83811e613c5e05a81849e233c5c1818f10a39b19248e6542d889e50ae15c94298e8a1e7aa13c43b09b9509604b809b04a9508e05a802b02314d3e212934ea843007401681c6a4fb025c04d927ca83f027404d9320a83718f4a0d51c3a386206aa0ed4190591503e3a2940ea8370b2432e94198d7620023eec7dd10354e169c287eca82f4ebc22654158d0a0e5aa09c6270cb21fdca08c7cb0fb2180c2a8540f9002196aa06c277033e07a2a05c3f70402152c5a35409a526501e8fe8108a80b09c4a0041a5834a069c31254038126096c9275401832e07a2351c065031e1a8a9ffc38d05354ff6214839f0aee0f729fdc0d524354fe604a84270f89367606280cb1b394fde31f868ea7eb059405f53f384de08f49f8c1990441205640a87f4a7df4f8c05f8099063d3c2e78583d6a7db3aac0928e92a4a7494c26240198f260062166c2f50cd90b16162860105993d9e12e82611ecd4fae25f8406a7d3016407e53e782aa035409953e584e60a6a979c04925e54f8e04d93e184f202fa9efc40f1d514f7606780d51d29486e031921aa51b0554099928d02154f6e02e855f038d4f6602e8036a7af14dc9eac6550c494f4e12d8191044a083a9e8c16901be046290fc14f243e04329e7c4e70a361efc3e087970ff2115422783e90bfe19629e6d1bf0ecd4f2e1a282a906314f268be868ca78f14942a853c58866121422753c38ec21f229e0c51d103b1f0c40e410181b2050207dc101003e03ea9dfc32b0d214ef630f8560a77710ec23353b987560f929dbc5bd0cd14ed615d860b0aa94ece33486190ac54ec614f8745056d4ebe3ce8808a75b138c28e53ab89d210ec23453a98f2e1f2c2a7860908994e9e21d846ca74b0cbc18453a38a5e10342b093a18be2171a9cfc4a50cb94e7614f833505914e6e1e18566a7331d548df8762a72f086c8d553958a5e171a9c9c32b06354e46275840d09ad4e3e27b938d8f7e146a9c5c533006d131e27a84c6a7131ffc32e5387812202549ab84350f624e163cc844ea70718dc32e538184f20daa9bfc17b0a414df61d8854ea6f714cc2988036a6f310ec26b5377852a02fa9bac3250d0d4d5e2729356a6e717ac05f5371a4c20dda9b7c21b0b914db633f85fb0cb94dae2978562a6d3496c32c536784360c629b2c34b26c14d8e19593618bc61a729afc2a106154d7692d865ca6b749d43d893598ff219729abc4350991492e13c831524951df6032877d245e47dc918800f03b94d5604a84290f894d4e00f81c2a6a313ac26e530b8faa1f6a811c17f261602821a1c30306853fce02c81c69f4f3e9c0aa8ff29f4f3e9c7d1815d20453e9e0ad815702be3e9a7f9c15902ae3fca9a7c39f07e24b261ec92c90101) (ReplayFast.packedGroup 6 0x52a41fb83eb226d52a689283f12259525ea4a9496a913157ca4454a78c1a180423f54a580de01aca51cfb5023a3cdaa50c4eb2681527e31b868ca93b10342e35499858609a490f4975894a12344ba54938ca2524aa42d2c1080d520e19791e4a7f705549fd534181724d023e3c06d00d238d402f8e8d0f8e09ac36f53b7804a006c07c53038fee4bee39e82b6a38306dc9265163837217442ab510b86f212da876c0a3260603da86fc26b04ba398c2f98e48a0e31e5c3df84e70a39403600b800525913f56325866a92cf17444b34fb98866477a1cbc32705320e5a4c1c06b00d247024b4c4e30d79256632782f30cd5247e0798454921317cc8e448ff8866113245ac29f25f522c623a8fbc91530e6c8854851a0e207f485d483183e207cc727482fa85e0ada3e3c06f00d23a342bb8e7c86f320c41bc87c7106e20b445a882f0cd201b40348e350036009c2fb88a8905f20b441781f303ee19a400d80270bee16f40e39086905f4edc41747c7906222d41bc93b710a2527417a80b9031220c445a837900d2006c01381c711fe20dc48487c71c1a43b40fa81f11d1617dc72747c780da01ac0f988c31162228c876851f1f6e1efc3e3811d0e7a1da415c8377053a0cac178490980d601a47e38e21024240aa47fc01b004e071c4ab891f11fe12444618909036e260a4abc06d00d601a471a8fd3024240da428c831116a52741bc806d00d601a400d802705e619a442888371c6a3f4c2de81c7105e41cc0909037071a42f40fe9498905f20bc416806d0036009c0e38845036e41ca48fc06d00d601a448f48ff8036009c0e3806d00d601a441e88bb11fe25b40db891f9c2604947de485190a220de41b891f12d2129c4ab491f892212544ac4837908620dc246883c916b02e445a4851a93a0bcc4188379017201ac034801b004e21446f2850f2932192ca4186691153393c0f894851c412146a4e82f310620de405c806b004a006c428850f0a16520c7f081f71176230c41688a91146410c45b80f92755214631780b90036009c2858851239e0c9c0e1485185e602e42879499290607dc0f99086906352741bc806d00d6247c4a58831200e43947dc82f310a252627dcc379106201ac803891f129602e40c49061024201b4872882d10a307ec0fb91670bee4462418c379123e437c418885092471db41db4851929601ac0368fd5017206247dc812d105a07ec0fb900d0bee3f8a418c06d00d6437c7ea8379123e527417991c510621244491898703aa230a418c82d10a220c286fc91f08ea0de44a58125105a01b403790df03f607dc8b085f72225252e037806b00d23a246f384751cfd247e1bc949d00d225a4a4f94a11d12247c4a5883d017201a40bd81891c1d247e03580691bce0bcc41e891f0246458c1c18e0ea9430de4a4e949f29420bcc45d891f03aa47144b854a192d2252ca50883d017201ac0bd81891f7152861bc894b12d202e40c4883d02f60494830549f80d601b403490e51c6e3f54092883ca93b0de4034949d1cbe0de4a4e806b00de44fc89a8fed07de11d44ab549d817219b445ac64b0a1d0de605c83790a1e22d28e0d16b238236fc03580692793046c6ed51c180d645ac0348e02a2d745ac09081271e3145ae799811d1f5d40e6012801b01f922d641390390cce009400d90eb116a03e48b548b580da01ac45a91c11fa922d603788b4a073209c03590eb20723fb4090904ca07301a472f48b5824240e4833905b07e222d28b5c06b00d2379c8b58e0ea38301bc035900d20020fc40fd88b4a2d7046c6e4516380d601a46f382c31cd943b6461817b116143ae05c81849eff397c7f6811d1efd410e27391c0a06340c487590df0ade43b2818d03122c215c48b150318ae615dc8b547bda7921ef27f4c64f0cd5394e19a87e106ea25463b4881e929b07c4729494980de01b40358121024e3c5478e85731e451f068df87c0910b0f0c25843799fd2120c3338379290621ae2f185f890a30754423437990a20de4435882702f6221241ac1f91c2d0de605c81890c9601bc036806920620de44a4883500f638246ff8e110ae616cc4a89491129940c6818884286f3147c3e3876906f140c6037806d00d2256403d8e091bfe38442b985b3130e52444c1437980da01a48188e112076410c0fb8378a06301b403490311bfe07e41bc8e00a063080c818837986f217d419591c8a08701b403490431c2140c60fd8203206140e603680692072383c0fd9066a91b3ddc6de81fb1eb13fa6258864b0cd618bc05c8025003616ec2de85f10bee13b434d850b291210ec7f4945101f20504236840f09b93fa6a4680b900d206247f494a1293e25a445d949d1295528603488b512b6525c2bb94951cc5527e7f4806907aa25444668987293b05ec03d8e029fd301bc03580691fd239640909048a91b20b44238837107a525c1ea948ca937211c41b83d51079526641688bb020a22a2a4bc06d00d238ac85c81fd20d952560fb81f32101524e037806d0bce1672a48c06f00da523e296859aa91b01bc0348e59291707cc84750ff83ee43faa44c01b004e071aa43c6452556477aa42c5bd038d47062199485238246f2a41c5f50bee520aa42c0f32789520e8e4864b070219aaa40c08928ff00840f3547d84ba484a352c6a503b951ee192831aa8f305a408954778736))) (q (q (ReplayFast.packedGroup 6 0x3cbc79c83ef1e524edc7904f2981fe3ce423d8f291e5e0fbc7b093b71e7e3dd27b0c06d276e3d8a79cc06f00da3ce47a5d3b71ebd3ce6037806b1e724edc78e4f399e5201bc79c93b71ee13ce679781f701fe3ce47a54f5d8cb6478c15c4f57819207dc12e87c524361afc001807c9e9701bc012801b01f23e3279fc1f711753ce623988ba9e5f4edc7974f3187da0fcc7384f2f80d220dc6e34f2980de01a49db8f291b86371c1f685f71b953ca69db8f2907e20fbc2fb8f9a9e5301bc7c683f90bee3e42793cf27229e0fe48a84f2787ea0fdc8ae4f2587d60fc41f791549e3f15dca394f158326484a786c5d103720af46c7d42f0aad3596131870e932f07cc9974987902a49524bac3250281255e11691f0929b3a041f38e789293006c901490583e251f247cc64b0cd123ae014801b0c6618c41e540ffa76e03fa463d4350ec5230e232903890bb39841f48e56904b1fdc39e942681ff209403780691b8603fc461482581fe01b4035885d07d60fc44638f871eca3c8c7ce8825081e10747ca8eaf084a23ac01c80c1130e15dc468cf9f0bea3ddc0fb825d1291231e6b2885c9187210c03d88c290bb01a41bc883710b922de04780951b2e105c6e248a388ea20f207fc06901fe0de4a5793b710bb12dc6e348478ef648bc2c49231001a042a3c3c52d0ac51c364a68e388b3b1e1c3ff41bd81221aca07fd10b01fe16842ce8027108e0fac1f788a3279e197c3fb87ff0f961cf43e1851f0a3619f427084e3037a06ac6c482bd120a4eec47c41bd8b4201b445b85f10bee231c0de82bd10b906f6063817500da01ac02f803d037a43648748fd312ae103c130814f00fa438c9aa86be837b06f47fc900b081e10b42bb900528e60e7c20382c18f161c420dec18f04ba00f406381210fe601f416086bf0d820ae437d870d037a0774292854e918f01b403590bd221a446c7f09087081e10b41359117012a205a009c2690025228e42383ef07d603fc2ce837900da009c4688997114625d44638d898abe3fca4bac5f122ad234603680270b6e3fcc463c8d1116f22dc0f981fd0bee42f245bd07303ee17dc84348a386f20fbc2bb884b21d6255a423c37912ea03fc1bc806f00da43742fb911103ee2344037806d21ba17dc888806b1ffe168432f87f70ffe1cf43e1851f0fe60b0415c885c81ff16741bc80ff116e228c4638975108d231e1f788eb22cd228e45b806d00de16642ea837900d6120c9568d8f07d6228c86d8d890bea524c875910f118e41526c7c37900da01bc2cc85d500d6363c87090030bea524c875911520ba231e06481f704ba04840a7801310960da442648b786f20fe41f884b7108f02e403788b722b503fe2ce806f1e1a3c541fc83f701fe211c8759058908f0de403792ad21d6414207fc3f706f201bc03580ff255a3fd4090884681ff031c1fb83f900de01b40358fff21ba453c09081fb083a3c2401c807d0d8248cc07f87f0908f212c2d4884681ff009400d80ff044601bc00d80270786072446390a29e2b0de44ba806f06f212dc8ae4f0d86f20fac1f883ef1e1a12dc8aa4f0d87de0fc42ce8379255a3c3487590629e1b0fbc1bc859d255a0fc420e8f0d0182103c8b28425012a01b4873916700d60fac45180b900be048442383d50aee52648b492cf2299228e80492ad1ff5167603688a30b3a0fac1f88f651f3a3e1c207841d1f2a3abc04a8425073e00e406088eb1e2a3e7c135857728bd3c560358f2300da3d942fa8f7703ee09744668949929243ac79e494980be25240a792109b5b1cf415e48eb817222da2cec8a306f202e4037806d1ebe3e3c7c881fb0b3a233445bd4930a1d16762d488d08b33167430c859891470de40378d650be23e4c4ba806f0bee3dc406485a1114606ac6d688b70d0a107c7538257045a23aa45bc5a100de17dc7b8806d1ebe07dc45b4dad807a01b40378f5f04d601ac78e805f0cbe1ffc3e1851f0242053c94e86bf0d824d549198f8b014622fe2098ea6916f234432f87fd0ffe1e143e183fb0a360ec427384e3116e4e9c45f48a380da01bc7af85f71ee207dc0358f1d0b42234432f87f70ffe1cf43e1851f0fe60b0415b88a29acb0fac3698029003618cc31883cb1ac91b4e2fb85f100da006c0138dad1eba3e247b7842d0da63c547c1841108261a1ca288ea5064a023c8ca8f25045a070c7a54f1580da52d47ae46d380da3d747c4857704d610b436994b31f051b4e0368f5d0bee3dbc0fb80c91f1209ac05d80270822104c3438ea5011e3c9c1108f6b044e1c3c36987f09b5b17dc207841d08361a1c78f8f1521d636b2793c0b900be009411183270282061c7928f311d3e3de4794803904d61aca792c06b00be03240fb825d23e20a3c39a92330fe23a5c0a78e929e2b02e4036806b00be00947ac8f151ec23a6c0648f67084a00e47928223064e48540a0818702aa053c8074f258176009c11085ca9e3f02e4036806b00be0c8c0c38dad1e5e3d6478a8f611d36031c0a78f67012a109401c92150d66089c79383131ead36b6035805f1b5a3c947bc8f3f1f2e3ac406481f704ba04840a78095084a00e49084dad80d601a402f842d296a36b479c8f1f1ee63aa4090814f03ee023c01c94b0a96b15dc135842d29670e7ca2f54b180fa1b0ca3254af86f225d2a56c3ef226d52ae0909046a953) (ReplayFast.packedGroup 6 0x74c0e883d3107907460e9806901fe43ac4108e0d00da38d4121805f03ae3a2c1f48e75081e10747428daf073e07420ebc14f00da01a471a80cf017217dc727825d0196486c23d894b0be2143c34487c683a701a407f811b21d638320e7c0ff01d6073c8758982839f073c0e981d70de61bd43ef877f048601a472b839b10ba01ac6ed806d1c5602e403785f121be44bc21685770bbe0f74344847b0a1e397a0ebc069039e0e140368e2b00d6376c07f80cf267a39546ad80b9061e369c0eb84110d0e0dfc0c3430f883e0c3a1c2c069039e090c0e98f391cba03fc0358ddb019e380c0a7810b08f6442a187c68706fe46520ebc24300d2073c72d8425012a074c72b839b10ba01ac6ed806d1c56356c02f809f1b6a108c34290df0bee38fc7248df5018a055493f41d381fe01a403581cf1bb6033c0368e2b1ab6090c207841b1cb610941cf8db50dda4cf40e98e5502aa37d4187868683a7073c034805f01fe01b4715806b1bb6356c20e8da70486103c72d8425073e074470180cf267a042c72a847508f6397472f8379233212bc21d9351061e473a0e8c041011e033c0a7894901861b3c365921d0d561f140eb8108839f090c03783f1039e03040e894a9083a3c120e8c1cf0192030412183eb0bee43f420e8efe839f03fc3fd824307d601bc03681cf2952430c91a88c2839f03fc01d87fb00fa073c2fb9489292d073e12183f1039e103c89e41cf84860fc43fd80ff00da433491a9105253a425c0358fef019e00ec03e805f012a10941cf81cf0dda4cf489081d1209e20140a78de103a648c20e8c0b91ad5073e0358fef00da433405d805f0d4e25c40e881cf21ea485c11e814f02b60a6c827838522411fee12183f100de1afc3b587fb2952103c89e8425073e10123fdcdc521d61afc37586c101fe00ec12183ef00da01ac02f88210ff6412c7f590c9081e20140a780cf227610941cf8e430d4d1fee07f806b0d8248cc01d841d1cf21fec277910a9cf33ebc4a48ebc8ff703fc41086bf0dd6090c06787fb209a39c60ae8e4b88f6042a3fdc0ff019e1afc37586c10076090c036805f0ff620140a783cf08f60f4c35390cb1c87075c3e24dc584860fac03690c30d7e1e2403780690be217dc89790fd085a15dc13085da9ad70e140c34243a1d6090a351c2470511090e12180ff00de390c82486a3207e392c0378d6b083e3712725c06f00763b54060930100de3b54060806d206a03aca52803b0d8601f40fd85f720b91a8e07f8e43048601bc0358fb5019e03aca52806d206a48d435f86c10dc648cc064803b00be03dc72590510766028c4b88ed5207a4a0c81486a3012a104c82b4e4b80de10740518ed49c87090c07f8127104d1e9e31d847f0f4e4e224bac0b9004a006c4ba92029c7f52843434de1a43a033c40281d10d55370e4a49279246936ae0f990848513006c976424380d201bc0358de101fe0a248758e09029e033c08d810b0de61ce4376806900de38241218041009236ac20e8e70848748cc034806f00d63784067806d1c62017c4a48dab083a39c420982431cf6390c1ce89708487006c901822300da01bc0348e31048608fc70f8e4d03e20974065828e8487006c12149718126064c35349498186028a468c0f70dca1bf2187c0b9004a0c3c0a048bf8082030c8764289851203fa421c5611083187c236483787863daa369c5f50b31167632c859d07f90a260378069106e39f425b837909de12c40358de101d613b48758e090236210c27888410876135c207846c81ff01bc03480ff1e521b4c45f828911a201bc036806b00d210ac93289491c5e377c73c90eb02ba11ec2b98e071b86392c2fa859912e1370e2b981f904ba032c3be83dd0022005ca3e4949a4ca01a4012801b07d203e46e54289917e1b4c07f806f00da01ac034805f1ab639647158ddb1cae10ac42e815d08f60e6c2f885f721be44bc724857707ba1dfc6e18da7083e104c3438e5b12920a241228e3e9b87023c12e80c50dc123469db8dc2917f01bc03688d11e963dbc1fb88d11e5201bc45f8f1d24ca43ac82e4f1d91a201bc8759048917f3dbc01f83f711a203fc0a980c700de01ac02f93b71e3a3e440908f370be217dc7c98f71085e07dc03e86bf27f21f147c5808f117d3dde16187f29ee708b40504f6f91a21b4c03793b71f013dae29685609e37097435948d191a20fc41f586d31e5201ac78d8f6b024249947fd4f6ba4ca43ac82a4f1b80d63f9c87594aa91a303fc36983eb11a2373623d883c91a301ac9db8f1a918717dc87e46d39e52009400d91e90da522de035806902a605746e846d380d2230c47583b101fe01ac45b847b1b660fc43698f22916f03fc46188eb076222dc1f886d311a1371605d932904960a6a468c8b7085601b40358f651e46103c20e8f951d5e02541cf8039018237141ee93fd11a137163bb8db58f16101245bc069085602e4036806b00be00946d98dbb116e103c20e815d1b8a365c1cf8dcd1b9615cc40687770f16101c25d84bf028636d26e6c06900da36ec02f85f10bee37346de93fd245e51927b3c8010cbd3d7e0c781da9e6f01b40378f5f04ba09ac7b885f31f251ae635c865e91873ca4461806f00d63c740348dc321d6209c0908f369ec31d1415e4f3f9e7239641fa91249e730fbc1f38e569e5f18ec32e4f2980d6)) (q (ReplayFast.packedGroup 6 0x13dc8388de09a8f4ebc22a4d319a62351a885c143263536666cc869ea20b122456950fd863205ac0a150f5a3461542876c29f260543ae2f8869aa1d3369c43350e38fee1ebc8b750df8b6a16a45b750dba3c6197a82bc64109fa1af2827c81d0a3540fe04e846708d20e949534d2189ee348281ec63726b140e619392f6a06b036407c50238c4e18a4623500f881e119a806c4ed0c664dd2805c3351f1140163d7938c9ffb03ac15c4ffb853e0aea698c4851a613fe632183350d1d3fde019802301f93fd68e892fe9fe70cbc92a91c725fd3fc68fc85529fdf19442cf4f819f02206a7f3d1d30d1d3f960b480df02853c7632e87f70e7a1e5c78e4fdda606197a7b9c6731ee53f6e9d784529faf199c7014fd18c9a16527dec73b056d341627a84f71a093ed607989ba9e4f127479347ad886a4d5c3d6844c9a5313f46944fb38656261a7d7c0f313513e9627a89869f3f18c41874f9d8046071a7cbd35f23a2493240ac8150cb93e562de85629f270ed48d94f8f8f3a1ffca244825904a45da7c5c79f0e8a509a7c4d37122ed3e1e1e38f838382159a7c0c7f924a93de60b080be9ee71f643fb92549ee3018c90f4f6f81e626ca3f5c32f0fd53dae33987d90fee51227a5c499093633f2438c00b10e13ce622a942905793cde0bd89a29e6b192c34f4f298932126c2428cee9e4f126424289fa830f05840c34f25a4d21a3a78fc025017d3c76227860d05713c6e339863726b93c2e92d865e9e0b18dc31e8bf49b070bdc6c149e5893612744f24ed58852517a762c4a928a53b0e0a9926690bb030c42e4ebf82ba4d2a1a1c26506853af6134927680d3025c0344eb79e4a3c9a499c4e512653ace0ac945c9d0b13aca234e7b84e64fd273cc0d52519131e27184c6841b099410648138196204a408c4251021203e133880e901b019c40643698c4e0da24b1c1a112c51c3e0b6870e904305b4410494980822522721c0df28f136760648d9c9c7f0cd43f04deb82e64b0a6f0c4e7278937362729386900b018c40247f181821fc245dc16d1175090e2c182429b8b05b499f4dc384ee461a6d5c5770d49369e048809326bd366630e83189ad706e411c4d69832e079a6adc1b7113d355e1a894669307169c0d985d1278d25d613881ec92e31f2c38d496d8062007c0e347798ef200040088f0a92c70b3c0f5494b832e07aa488c6210b352416090801291d7089496a46a5a01a1a92461c19328b122ee073946280d301a495a48b7831e09a40ed485188761362426c16d0201212e29c8036908b0dbc1b68323063d20f62c283e48ff721440fb8daa8e1f135428646b38a76102c2e346a38d461acc52381b714b11ace0d881b314e11a8e5158a3f037228b2144c21b049d090e30c86130c3e479c0e8c27103d103fe02b920280bf122c24884971a2d006e2bb9470801701ac034801b0486002c02f80ff21d6374207fc3eb051201ac875841b1f65017e005801b048603fc0e8803b07d60fc441e86a30d0e01ac036805f09d64d0420d84111fa23fec75f8fa51fee17dc04784251e363f72351c41f05130fac41e868683a303fc00d806b00d207446cc80410016090c4a486cb0ed60a2420d84111bbe378c1cd842508090a26034806b1aae1a1a0e8c01b001601a40358d572545002e00d824301fe02e4036806b00d2017c87586a307620fac02483e91baa37440e88de90bee17c46ec8deb019609742168577051225d42098dcf1bc603440a6800b097e3cd425d93371bcd0a26034806b00da37542fb8dd904ba374406581d10d0a017c6cc84230d660a246e788b7268213546f346a3a1d601ac034801b048603fc3518dd11bbe10742078d991bc60104212839f12921b36365876b08091a8e1f8803b00d601b4875870f083a1a8c7d58fbb1d6617dca4480c11f5a3ea40fe822d04ba1b32351c06b083a0fc401d806f00da031c09387fb1d863f5c4a486cf0d864a7491a8fc90d463f923fdc06b083a01b42fb94890be21fec42281f303fa3f32422c127018e00ec036806b00fa1afc36086fb2466252475b8f1f1d891fee093803b00da01ac75a8fbd1b863f02387c06b21d602ec0368fb31fa23fec06381270bee17c47ee8ffd03ee097491a85770d7e1b1c37d87390e1e51cc4098fdb1f8a1fec7f8483d80d623ac6b4428980d201ac0368dd500be17dc6ec825d24fe48cc7b980a11ba6088c14441d1817601ac03480270126023c0488dd71b32373c12283130441006e07f801b023a20f20e7c4ed08d9006e00d81d101fe073c121883d023612dc034866721d621341f48e06907b07441218845096d006e0e881cf24ca006a014c4e5086a113200dc1d1039e090c07f884b107a047400d88bb096d006e014801b0796230ca4886650969230e0368069109a230c2b990eb1bfd230e4b180f3122122ee1bc847b078625b442685b31175213603490eb1c2120f612188451079212e0e884b701fe046c12188459b9a0de241ec1d1109612d40e88483048601bc036883d0786526c23d847d108a16642d785d50cb21fd48be868d29262132451c68d22fe197242ec0412619209e0c789048d9b1b347b9482189aa050a3fdc30d23611f1e0a780cb24351a9e31983858c5e12ba187c4110d0d075e02080c32045074e222862483a303fc0e8811d104d074607f81d10486047c45141d18486) (ReplayFast.packedGroup 6 0x13c45e54cc5998a3922792c2ad006d347e6f4847b1d01343e19a833b1665341613f81e899f318dca6248a38c6e228a673c0651ead1fce8658e5f22063fb43f9904c99a734146874cc583fa07c47154cbf8b522c5265dc4ef0d2932e668f8c8599f2339a184c32f1e4a0c22627c32f066a313a638cc8518e1126665c8cbf198a12646694cb99972127c24d8cba9a3f340c68f84991a9933e624f849b19f14db619783049a1f341c27e8d0e9433534c50c84fd14213c9e793936c9437286ca7bc4f1142d392685c94951c911de6033877881fb016c07e4ca3994213f4651474b8e96206aa7ac0db01ba1892a79c0e305e141c60799070a9e30ab417454ef82ca0daa9d8d24d065e3fd28e9c2a1053e314a7c0c90f24a92ef68e98ff89767196c92a93b0916b0cb445a46959f02527a1a4c6950c490d1e1a38348893b2f045d9849513a5017e02f849d17792ec624f84ab140d273e4e78bb1095627424e7c493092e273a5d7cbaf093e12245d84baf976e124c5d754ed856a114a5deca03090e28524eccbbd1792122c4ec4d8f9b1e0ada2aac1b90aaa1cb411b5479837251e28ddc4fd237553aea70874ea9d30cd41ba51bb886e46eaa68c2f50cd5494ea68823a8d1b190427e843724a61a32a59c35d0bd61a7299ec435267951c61ae94b30631212ea3885508a6f14dc42544c589fa1312a73c3bd08d953962e894e4a9c718a4a715341886a13163fb87f50f5e45f49a084c4902b18dc40a503d8d2240f440d54e58c5206e43f685558f9a46fc15e82b701d6182c2aa846ca6b7123c9ad44a9891e12a450754e38372338aa70c5e7289e537e92285f8a9bb1dac36554db8c9a16ec33554d98c8210dc27e925323a92c360dc8b0ca79f06dc9e753c1a7824752586cb0d1715535e29287e88f7b04747f045558762155228ec7bd0a39497e27a925ea9ab38fc8e9d1d322d1534e27a84f7141d534639887d0937f06cc4df54cf83aa15eaa4bc43709e2525c93a54cda6660f92a65c05301f9532613f946092670a7c49954c78ac201740e1536da6da337424889f8a7ab4f54675848b13f9531632e917f0d1d4d6e31d935aa2db0a1c8b654c184f650eaa44c0e3022950aea44916e9e37189c78d53d5890e1284508536d891a129c503535d896219c28dec43709e246f2499c0f3285624ca8dbc2d30631441607989328bff128c2ff45658a5a1592794d1b70cb93466318852d27a9338e9b68745056e181c300935c96ab2d542d485ab16852d5667185b516a9127624e84a119ed339e68c84a519cd3216642849918cd330e14f863d058d32e665c8cc298830a1c1ba49e593ca305c62084991849279679489e5094a302a794cc11093e307a65cc4a51971345e636849f18c51eb627287ac9a1b0ac418c4a0d9a2e3ca49c9805f941a017c6864d179a2e4414a6054c389ee410a68bcd071a2e124c66f500589c64012a60ccf7090e34aaa5fc0f31ef952f631b863d0c723232802d27509e2401261ec63d0c762fa2619d4bd187a13c461954bd89ee13d461449e1a976278424b8c2aa97712a424789de9e17189c78554b98132026c18e54b7a96e125c2558ceaa96f27f42498a1085630abc1588036a34318b48d0536d90024db2a5ac43718e952ce13d869ca9630d2c34f54af89e240148b74ffd886218347fe54ab853a0adaa54c61b08b219a2a52c1b1056d528627e949ea937467c2cd4ffd9ffa11b2a4cc1b122d141c62429070a92f1ec43d291bca92311fca44c7a50f6151e692a9473a30a1fdc30592faa8e31804417514d8ba24532a32c4370985348627a8d20960f06e40db8b06a8c716ec2f4859928bf09c42fc542da37e50b2a2ec4f51c7d45360dc914ca8b3195429c8624a8a706e40db8b0aa89313f427a8d2aa88f2bac2718ae2a86b29bc2718a6ca82f18cc2769450967716bc59d53cf83722c129e3caa709c62aa29b4c62726d14f163108318a76f14b42db8560a76318e457b53afa5c216629c9c4a5095226aa9c6c49317854e2e0d88b68a7130aa41ab83188a330cd49c485190a260ddc4a887e0a7130cd48bb900b0fea14548be87e0a70f13a421d937180ba01642365341a3ca04c49c9514d8c5a453268ad34115891ade35b865a9a17342c68a5359a36e51229a5c2a906414d062718ac6a67f0cd445a4d0b891e342a99ec4371a194cde2e887d8a65f10cc6924aff837206dc57f50e3a1c6196298dc0f3089d4c3624c83b508994c0e3e68766a60301741e552ed8c72443296ac4fd1a4d4b0e30082b6a56b13942738adc8bff03cc2ff52ad8c22184c2ca510b8286442c18e52a788f63ab2951d42b08a9202691a8808961b06dc586529d89ee1a32946c13d06be136430d869ea507139c542527989ce2ba293bc7610fe949a68b48a84a4cf0a7c32387d297e318e45f8525b8ad2158c1e3938aa3c30cac8f052358f8613dc28d521f8caa0bb28f4c5bd23c7193c8e8c4b10cd1471e3159416a36703cc4d550eda1da45da8d1c5b1146946562738a6ea30f192c34d51178c72445a8b4c29f056d3d867b0867ea2ab06ac897515186464bda8a7c6150d0d45369d8867ea27b0c8c154834506353c76a1782ba8bff17fc78e513ba3c61962897c52d0b6e158a88dc1b7278d445e2d1865a8c0b1d0c3a2879d0cfe1814229510f8ca61a7a7e8c5bb1fa14436316935ca0e3)))) (q (q (q (ReplayFast.packedGroup 6 0x27640dc8d311a393d2e67a8f4b19c1287e24d84a3143d56e656680f314e956de2f485f8ab6b1e2c2034a1b9432286c51155b3836e3e02a67c647299d56be2f195aeab6316f4ad7d5990bf156b6aac95ab92ea17e2ad4c5350bda1722ad3d5710b3d436e07590da9eaf0ba4176816f1eae044a86dc7630906436aad2d351109a135aad1c1b928e50b7616e81e6a9d716eca7555a1836e51caa9ac4ed0786119aa0cc33b0c7a16ac85f941924a941f60b6907c8b2f19442f68596a17f0754a9a470da17e1c3471250bfa17e07dc0f99088a17f41d40fe90be851b55f40fe828cab3f40b483a8fc91c4a3ddc84e54798c6e1744a3c559d8876556aacdc63309d21a1aaccd187248a4722acbc4f5293d56563428252ab27016c233430586760a9c182482184360c7418c862101ca20842e6550d8a6a5432ac8c0d901ba136266dc5e12685325613481de98bf336c64a833b18bd36ae2168daa8ea345cc1968750ab1f548c34f558d89da11baac5c1712aee14441a69466ab13467c0118088ab0f2dc459181b916152e560d881b3188d2dee5bd8bef03622e525bdc1b703662deaabec03d2af93f86ac3812d02423f82ac3d5891bb154feac3812d2a7d56260918e4eab0f38840918dd2ab0b0fbc842558383da07a416c91e6ab0338941f790a6aaff03540855299a9ea03e20d2c1a5044146e60d291b8851b4a641464fa382a23e8aabec1fd00f955ee01c807e860f0a9c183557982da0502abbc171022d555602e8037078255528b1c2e305ae0e52765c09301223b2a78ecf1d22c51b563b986d4aaeb2ba44db817b155955ce5608ab909ea2adaab8c19f04ee079aab7d54903da038c05e8118aadb1934ab5c1ed017a045a992d325022955a63be83d92acf004400b9212aacb13dcab1caa502f626baab0cab115da05ec4dd555f885e146aaaec06300ca0b2aaadc40d26a1556613f81eca8e751cc425c5fd109551cea39865aa75b13c49d655578bce1652aaac05d0391554e0f281c2a07b123c81e4f8f886612247c7844ea82718a4a0985fd0bf643d23eec7dd23a94c2e9858578aaa314d42cb45018a0202caaa7c34f072955363a2924c9ef30c8c18e8f7907254a6e193929a9937017464d4c638c86318aaa5c161013202fa958c061256155268f381ea92c7258c1f294cd006a0b640f55477885651daaa3c09b04ee02faaa2c425073e0f5a9a3c0d1029a04d20d3c221034e171a1bfc37f0d0d4bd60ae92f4900b25249a38804aa8714bc2e455418bc61722428c4e910a154fe0908fc6a8531d8ca148de0aa7b14d49b751c38c82470c348553b865a54daa9cc4010b8d54de1508306aa6b0a9c1635533823a046c70855318cee0a843e9552f9c5615dc72c53c3a78615f2a96c2a7065a0b1aa95c5e3272954a614c85f8aa4f1e5c47f552580de01b40358c718caa31c431082f0a6cf0c949b348419082159a9fed36f04364f1245bc5931a091c5e0c78717116d0d0e0ab8342a56b046ca924d15a56a3452034c17300d10a261928288a5cb030c9724caf8ce632ba9ddc4e92775408e3169022a3ff09b48ff52518c4e494290bc063242d0cfe0a8833ea4030244900484780c6211a916c57727fa48b40ef5525829e53f29fdc09127f54cde3149336903b146c40e91d49a8f18ac6a354118c525042a6fd44f0bce1d3c2db94deaa470d541a980beaa433df472e811d1fd5547e27a87e0aa3b025c04e8422a493026404e84dc9ceb3adc73a92491d15546e8b3915b07e23a22a8cc2a1065e1cfaa8bc61b0c3a03a2a8ac53107821582a89c6210c320baaa83c6af0d8116462c8862498e319542cd4c6198c231c2856d09b2a0e42b29e4c533037e158a873d0ab1d1607cc8734fe7865e3f9c92642db85b61892676c5ab19d945ae8b58e03279236faa84c2a12a1154461ea8d36836b06d492654af89c652ba657c6750cee32baa87c3c3276d54362f085c8aa17089497f54f98d16422a8a9c20b29f143be04c809b063d41de8a9914692d743bc4b590769937027464d507d82e60c6a77dc2ff22813b967728225045a3bea772cee5044e41f25c6c335065e2e32a84c32f060d541e34590a88a43139c2905157816e0a6a8a9d1530d16455aa82c50f09b5540e297912f0bc24fcc2e44bdb8a5e158c5ed950180ba1582a1bc5b7286d531e1438208a6a702f414d419b8c42066ca634ca580624d4a64dc3a5006d325e64b8c9b093e329264bc49b192d3dae3138f6a9f6f3edc79d8dc702423c823afc5dd0fae1d7aa7fc00d0f8953f6067810aa96b0a6412b4fb7a67637940938fb6a677046c08e8e0c98ff52d463f4d3d85da4cec1744d25a892349427b8d3c98c3345c2528c608e7f1cfc15b54fb9cba44040fb90c8a9f317542e454d384fa07a29cec0bd0a1d4cf61978376a65f14bc9ca85cd033239224e0c303138149261f48e7c9a27447489f868b2285319e99e932f1a25318e8b49249273931866308c630936319aa0ec637283a4e0aa4ac61b2935343e32a8bd30c492d061978c4c967300ec03f4b2996622ce41968b40964f343c5938b28998b331470c949520d952de9c994b6a98b06c4881c287046941360d88204992f129464b4fed836249327abc2ed1e4b038c3124b6796b200a45b34e498b9a17941104bdb8a5e1734940856297a70aac792405f975e017a5e5cbdb17a6) (ReplayFast.packedGroup 6 0x1b4c43e870d03fe1b4c70b48a7866a2d02450ccad18fa0cb4665488f96262bfc59f488986f2143c284816d2b3921961bc886483ff1c340ff820103ea38a243ec1f91c2521e621b847e90cb186c8ce850f02da556a099c0d50d9e1b2c368921d0df21c2c3ba92a902650de6a0f85e32b5e461c2778378909314b42f386511092165242ac87909ce22220e4c875039216d442a486189da0f0ca8e484987be4eda422c0b5013a0264a82483583f6080c7ac41c9805e467c0e4480d8452089c7a247b9864643ba3dbc09d013651b23c7c61d0c4216520e4c1c910aa20ac03d88748eef02d441d850a8da707ec101820120d51a662b98e828a0b026c04c82a92355137e92c924c86cb368c1b28d9f044a36921b2c2270452385a0e4d5c303910bbe05b80b504560d9216ec61d122107be74c854b1d490726923809b013207bc0e482dd06b64d2a16ec1c903de0b7443085052ba215bc2b98689057e02dc04b801d013600b404c85a11faa07a40e38e131c4e37bc6d08e3b032208a426f8e2d06860bbc10644df8d120b5434c8dd509be38da282c0b7003a026c01680990b42263c4cc894112b2254c0f488cf038e244c0db924d1bda3854709873d060607e497c41c983de0b7405b80b50b4207242828999133625044ac836b12a60cbc05b801d005a07a446781c71c5a07d470d4505839207bc16e88610b4215cc28285a711a602dc05a802d12b20dac0f488d7115e22cc7164505816e02d40168991132a24fc4ac836b129e0cbc0f48e2c839307bc16e8861016e007404d802d01320aa48d581c90a0a15cc36988e7119607a470946d390c215cc00e802d03920b742d380b7005a07a445388a10372384a282c01d005a026c04c82a9235607249e580b7131e244c47481b903d2233c14d88351c2507be16e8861016a00ac00e802d283e07bc2b989271092046446781c70a0a04140fa8dd283df02dc01681ef016a026c04c8e271bde12f431088451c5a575c1908303125a247419a89468a0b15cc4b944df813237bc0aa809d1c660e7c212847b097e1414ada87b6897b027404d85cc85bb02dc05a809b0132555c36982dd0c3a195442242dd89be1e3c3bb86d30656555c2b58861016e02d400e809b005a02642d082dd0c42211425e89590cd6071c1b5888f23560a6c71e87b908f621f23dcc09d011a02647438dfb1c4638dc728842502aa209a25ec09d013226744bf897708ea11f423d8e871bf612f440e898a85bb1b4c05b802d0b42166c16e85a10b361b4caab888f0cd6555c26f878f133a25fc4c584f51cbd137e3699557013a02642d087b909be186c30f86230b36223c33588988f73555c4a14777aaae02d428787768f1f555cae947778eee02d401581128eef15ac430809d005e007404c8dcf1bce378c25f842b02b20e7c203878d0f1e48bc90683dd07b251a423883e91b6637946ef846507951b4eaab8861013a026c04c89151252508c4aa89431f4e1b4c6e78dd71bce378c25f842b073e101c25f83030f1e483409b46d38b4224a4a1189550ad6026c04c86d31bf6391c18182650eee0274743839f084a02646fd80971b62019c05a802f003a16841ee83d908ea0fa4a8d8e77079611946e495d7008206240de8e0e8da715ac04e802f003a026c04c842b08f61b4c6fc8e4506061ee41ee839b1ce60f2c41d88648f73026404e8df90eef1ddc35793e68da715ac04b8099101a1ddc35787b90da6366c18180d51d651ee6406877b0f72162423d842b02b6026c04c8df101aa12fc08792c706761412369c56b101a48bc215815b00ce023404c8265125e48c40628df3231a1b4a4aac56b013a02647348df7128637744978e6c928702d4287492f873e109425f9485101924a632685a10cd6026404d934b0b4225644948955116624fc45785b3125d22ce00e802d038e026c04c832f129e23cc4a188b292ab007401681c7013602644ca894711ae24644a1c1b712a924a600e802d038e215404d8e41012e36a470d8229057e02d4015801d03ea38b416b81831bba38149a480f91b812456494809901364d2c4a18991003a00b446995d5122924a649482f72baf0c748fd4929aaae267448a8991003a026c016809912524d2c4a188d32bab071c0db8e1b12ab37b41818e149253264400e802d125257544aa831d1286234c0e3833b036e386aaeac3351ca90c7604d809906460c72aabc5a12aad4b1e04d80991be2375c723880d258e3aca71ec0b5012e38f46d281891b3938f606280c3031238026d1cda31c2a08b471e55578ca214d4aab55d3816a1442447c0b7016a026c04c82d31089218600e802d038e387c430888f036e2152ae8c9910b4e234a159c03500660acaae7c4b72775569e29695a6908313b41e18840ab9b2a642738a92ab9700cc2209579a6a255e426b423f864a08fc139831f02d602faae4cacd09ce2baaad0c67d0b625682ae3c4e71591571654b84e51525570e04d809d26093e0e1e48f82ab8314cc0df939a8487503412185c8a81f1f2c9c5d2fb0c16154a6b6c5f71ad930fe31786331419248e49186c097ab2bcc0db8a44970f18f4a079168963b2c7461f81b3170d2c1e583938b17a9482e9058b5cab7f182c15b47ab8d521eaaad1c5d12b4556f610d93caa3f347e42a755bba4662522698c6bf00f934760ad94fc93b318bc31989e50c62)) (q (ReplayFast.packedGroup 6 0x3ac42b5814b057e043437a877f0e420f7403c8011002a485c1368267173a3a8a100cd97017a08041018e991d423a7c6b4940105ae0b4c74980071d2e4ffc11e950c83df02f40f485871d5e22dc75381e7057e15ac0a581ef1b2e0fc42b28ead08561cd4749847b0e424694086456582e205cc0b38e93000e3a5a0f7ceaf0112201c027856503de271a423c3211381205e74c820103fa366a350c6a11d564fb409681631d2d1a863508eaf24ca3a823bcc0c906811d6e75386d78ad60f8a350cea1134202f436b8e9b0d423a4c36dc2d71bb91b5e2b881fb04d6052c36d8e9302c63a5c06386d707e20fdc753873787be3a9236dc26b02423a5c0b381651d5a3a8c16181df0e321f5c8ff46a182423a5c0b28ea302ce3ab434585d500c61b6c03b86a100ea2d32390c47b07b51b6e0b28ea304da059c756868b085e058474a8091029602f405986e10eb61f5c2ef856b03da503415f83431d39164e15f80bd03ce55c40cb8e9d1d32024c13385931222021c6cb4593857e55c474e8267012602f40f381971d3200840f680891b2e001c40b8eaf085a162c753428d800e3abc6cb80bd051a0afc6b4858f9d3207f41a0c5f71d3d0a360038eaf1b2e031c7518d5f01723a640fe8e9f1d4217cc758828d1d4e162c4b1428d829609b4216828d08f63ab40b68e9527ba024490b428d908e3dc404980d580223a741ee856b281902e60038eaf1b2e031c05e819728d65004753856b0b0e3ac421688a927b63a92003cd97018e3a8c0a580bd01723ac406a828d04023a646b494050ef20afc2b58ea707e21b6c756816d1d2a4f7491494090dea1624752877f0d8a01fc00383d9084a4f7a146c0d501723ac46cb80c71d46052c05e8061051a0afc8f58e99007a55640f3957100fa164c0c68e9d0d7e1b0c753826519961c842158ead02da250c74a428d81723ac46cb80c702960a3474c803d252a01f474a86bf02da1bac756894108f624bc753428d81723ac46cb80c71d461de475383f10db6021475686bf02da1bac9148e9481ab02e47588d97018e3a8c0a580bd1d3e097c1b9820301aa0afc975922681ab365c1018ea306e6097c0638d691d3200f414682251d3a460c8b88ea70ad6170c9a78ea88173365c0638ea3029602f46f580d51d2a05b4756868b01723a7c101834110260afc39b8d690d8655f474c40b99b2e031c06a8e9502da3ab42178deb1d46052c05e80b9016a01846af8ded04023a6475081971ad21b6ca0282bf05b20b3c753858f0c4a039c6568ea525265024a7f86be9bdb3ab42178ded057e47ac74c88172ae2024c74e4ded9d463ab4345842f0baa031c0a592270fbe47fc2b586a1280a235440b8e988683031c1b9820325a20d023bcc0bd0b26500236dc0c702960fc423d842b0ef209b412f8eb10d5b17d474f40d59bd6052c6cb80910db63a9c2b7842d07e21ab406a8201032e3a6236dc5d50db6068c0cf85c88db737ac6cb80d50852267206ac0d50122052c05e86da9bd702f405c8d97015a099c13682611d3a3a8c74f819f289605bc0b58e971d263a540908de31d3200f410092951bcf0afc0f34de3a3d60d649f94ddf80c209ac2b892130f8a00146984b4180de072405f93e304fa09cc74e8e9b16823a7a488c16502e63a5c4888eac975b02246cb4027805a009c6ef85931759377e01a802d004e0f945d6cbad1d4d2e765ce8e9c9bbb079c018811485c301b41708625074e038c8ba84449baf0fdc6e7c3e507463a926cdcd9b1d3d37262b582771d3a09c474f827f1d62018c12c94030fbe177c6e0c0bd0d121a2c2878eac821f0784378810e9b63094411281fd160136a60708f249b4b3aa49dc8ea69b470e046f54da1824231726cfc5f71d5d366e2f98eae9b07054412f87c49997024c1329230996f4ccc8cf4cad874e4f62649c15b19173a8416b8e9298bf390c74a4c5d82323a4a5d6d319254d1cd616b8ea08523096c04993d3044a1ca490c87d70e6a49fc2ee833905212e9e1339456973b55c45c7c2d31d4126669708ea68d2f024c78a44d380ba357c0a5815302a2053c0a68ead1d463a4c74a806b0132037c287850b27a21a5c26982df033a26625c6c1f103ee216c74c4b438be23aba5a0c57103f2359438c87d7260e268621684291d4e26769708ea88daf15c400786d690b748946cb400f8002003c42d499b80de161475781c90bd24d324ccc3a7006d26560a581169323489474c498fa73254da4c5cc5f196e0cb4646497f98be0cd41978c5692ef25dc5c78b9d06762eb24bbcb8d17360cb45d34973a2ee322a4aacc5d0676324a4a9c125025604b478948d3864a234a4a7c94f0452089475d494f9d6a089c7e04947934229440798a4692870c0c10849418242043249fc0cb246d24be45b8593125b00d41f24929885e1f1236bc26b03f61b5a48ecb4309362d1248ac9a3036e267a489c62f1b05244621788168bbb099c2ee48e98bc25542473d21b108e235e00a83d683eb07d484b90cd03e639820fac8d703f607d470c48d7a0da080471548d3a35605ac18c44cd936e2b2c0798a72828b05b42668144919f3ed453b48cb811607fa459c87d133d22be197833518a522262738a3690fb28f40bd8a3290cb143442280be906b2194334888909611c361c487148da752343698dcb03ee3d92369c83503f236ea0ffc70d03fe) (ReplayFast.packedGroup 6 0x3a7a03ac29305b600c40d0827704fa09c474e8ea31d3e01d419f41a18526068216dd30f1d4e00940158001085a3ac413f80be852700c4149827d171e079a149c2931d5e0b6c013834085b73a8c1498eaf0b06161c16d930f1d4e3ac421680031d2605540488063021e00940158001249e1d741ed80be867f000c749809102aa043c031924f0eba0c0c971833f06e2062c74b43db84ee3a746e0834285b70afcab885c88527000c98781310b420a4c13f819e8527545c3c785950c3e03a2146c27304f23a7c74e802703ee1a5a108cea327c63a72106c0031d2600940158001248a3a8c95e82c31d3508060908e96801f07ec00791d683df1bc446141dba57a3a6a071c2710062379a03ac2bf03d50046380875d0e4e1bf43898193058608340ed828725c5000e0cf80031d6209fc74d801104f63a7400f82751d3e006c8f982bf03dd006e0fb8bac8023067c0018eb104fe3a6c06f8e9505023a8c13d8e9d0606064c087828c8007067c07180e11abe000c74f826f04e23a7474d82110e22006c2b58d650116365c0fd8eaf00221604753401b84221c440cf80031d3e09c474d806501be3a541398ea304de3a74181819301c20c841498091021e080493f82db1d4e15dc00d808b1b2e01d44f742db80660f92108c0df1d2a067c0018e9f04e63a8c1378e9d060609c474d8193021e0842001c0031d363a8416b81ee80072e3400142d1804e15dc4138990800700cc168842d00050b46013829301be3a54048810f006600048cf8ea70aee4c9c8eb4293833e037c74a80e301c2043c0198025005600040558159029a055c7568e971d464c640458e7b04fa3ac46cb8e9f1d3607dc1498ea71b560fac7528189081e4d44ac542938002357c5a083e11d5d0a363888211a4320842100c42d085236920f7c001022d068601881e8833f0094015818d800202fa0b7c58d0b21043e000802b04b23c7a086c69b0c32171a085c6890bbd02e6135847b0aee043a057cea302b63a4c0ab8c5e810b00040894083855a038c16d403d84ea02fa00ac0c7025a01fa008c3cd0baa17dc2cc4007a81a3a6a001d19f1d4d000600a80011d3601940a580031d5e001c751816502d605cc0578e971d2a3ab40638091007a3a9c00885f707be3a7c752825d03ee00fc9084011885e109c75880111d5100f60038ea302d63a5404881731d5a05bc74980af00063abc0008e9b029610ac23d8ce70681001e0018eaf000e0d02008c3ab1079001e0038e9302c63a5c06381691d2a02440b88ead00063abc0008e9b03ee000474d826900ca052c2f888131d6224a4399400780063abc00386a10be23ac2003c0011d36000c757800703ee0d02003c0011d36000c757814b0ef2004a001c0011d3607ec00880c71d2e058c0b081651d263a5475182c3007a000c75e86f30b1200148fb86c5000e15ac64a403d8022032474f86a10bea3ac2008c08300023a6c0fd814b007a3a9c2b983f12ad209a475180af002247f4042403d80023a6c0fd80830296357c9708ea9012a00f40578ea301723a4c8cf803305a23a8205cc26905861b5c8eb40af82ca05bc74b81211d2500f69708ea9012a000474d81fb007a3ab4041814b1bbe3ac405792930e6d02be0008e9b00ca052c35f93f904ba1ab2041c0011d3607ec057803d1d5a10ac0418ea6807b000474d814b02e205cc0b38e93007a3a8a041c427133900f64828e96804f032400ac08b1b2d00460a5816f02d605cc74993dd1c963ab2006c2610525001e04183f707e23a948c78ea68007058c0b08e930eea3a52000c001017a1b6c75040018116001c7588e931b2e1a840008002800f3a4c00880bd001a079c0f788b7057e3a9c0458d9702423a5c750816102ce059474a93dd1d5a3a8c00392f4801b0084044800d00023a4a006c197033e3a740d080111d2e05840b28e9506423a8c18185f51d3a3a6474f8251044a2bf2003c6ed0dea48643bf8007031a065c0cf8e991d3a0834111822527fe3a7a003c1e9116e15ac2c38ea71d5e10ac1f8872080073a5c0b28ea302ce3ab40b08e95002202f400181e903ce07bc2b582bf1d621dd437987df23fd000e74b81651d46058474a80110342067c4238e9c8003365c00880c70242000475881ef032e067c74c8e9d007a01f435f86c70dd61ce40018ea3000e23ac6cd4003829605ac01393dd021500066cb8121018e00440a589a10b2600340008003007a485c74c826104ce02e474f8de31d39003609080110b26031c0a5801500fa0034a0340158d420184008814b018e164c94a92111d2a09b40b58ea2802302f4086801129020054645410d802a3a4c05e810d1b2e0224010873503cd043600a8e93017a1a847588ea1102e0b5c6b44015817a005415f808b1b2e0044350812100f63ac474b881702c2059c0cb940127ba3ab445b856b1d4e4bd423d842b0dea1dfc1ed4015817a079c0108197002a02246cb86a1102e3ac200ac0bd03ce00840448011817a365c1008eaf002250042c7401184023abc6cb8061029615ac2c3858b1d623a9c21680111d2605bc0b4817102c63a8c74a8ead1d2e09b43458091018e1b7a008c2011d5e161c758858b1d4e10b46cb810d00223ab40b98167002904361008eaf017a079c0cb8e991d4204342dd82f6821b365c75081fd1d3e0e341c08015851a3a5a008cea708f6))) (q (q (ReplayFast.packedGroup 6 0x2d0c7584005801e001c74d825d0116365c0fb80271d2600142b5800b1d622d0c0cf842b1d5a4644008400b800a15ac0458d97001e001c74d8e9304ba07dc01380011b5610b400b800b0d2e11ec74e8ead0a1e4f8c3a740059d26003c0038e9b04ba022c6cb81f7004e018400d8eb10aee10b400b88912426475c3e28005020a34c200dc00f000e3a6c12e808b1b2e07dc0008b430ae60fc48d68ea900363a746b286fb0d7e009200dc95b2565004e16180d4801b056c0094007803609dc74e800f004e022c6cb80071d5e080c00692371d31009620793451d490036007801b04fe3ac40038eaf0116365c101827700da000c0cb800d19363a941fb950d27722d242b78ea6801b065c007808b1b2e006c13b827f04b202dc03680031d5200349a28ea500ba00dc1d485ce800f043c00d82771d3a09fc7588007085a09f4751800f004e022c6cb8061004a0a4474c4025832e4f6a003c08b1b2e3a941f58025003609dc74e800f0506001c4a58db11d31001e0458d971d4a0fac01f8025003609fc758842d04ee3a74049827d1d460964007806b03fa3a647509265000d01ae013808b1b2e324c9584025803609fc758842d04ee3a74049827d1d46096400780270116365c2b5858303c601ac754840f1d4a00fc1cd83eb004a4b22035c4010b9d00962b5842d004e022c6cb8061000600040fe8e9927b63a941f583d9245e044c918815b1d25006e036800124423aa403680010802551c05f81c91686172a007c00f1d3d004e15f89951d25003e6cf81c90396003c0e480010ae215cc7588ea704ea200a007c08b1b2e003c0368e9b03f623340458d97001e01bc0368e9b03f601ac2d082dd00261954176806b1d26022c6cb8001031e20b2009cea1001e004c037806d0b42166405d80011b460e04a27836c8027022c6cb806d1d3607ec03580251d26168400180011d4654940ad80131b423a8495f8e96801f07240458d970002003c0fd81da801f01d475881c90b42022c6cb8001010204e474d859904d602fc04282731d46006c01e8e9302b60b0c4d0800e8037022c00d8d968273072409c4081839202040e5c1391d3506868f381e8810301d4758808b1b2e000413592b91d3a02146b286fb0d7e0204753842d033d02060458d971bae022c6cb8081007e373a0cfc3f10d4901d60e48074831f4afc100418d809e4a0209cc0012579043e9628ea6800f10b47558261004e0fbc0038e9d0126043c74d8b8d1b55043e75583ef241e252c75182d71d264fb423a815b11cd001e1308027000e50345c68e9a81cb4ee41f283af0b8d038e2978566800f0fbc6d5800681ab044c74940b9874620f2042c0251b2d00f60018084804b031c74b80271d3e000495f8ea080370fdc39b400d800201b4aa38e9d0d8e1ce435f878900c2072405f92bd04fe09f474f8eb11d46009c101842926aa003419c85dc80233a5c6cb801100361ab2008c025000200f40084025805e02740e48ea91d5e109441e8ea6803700040368e9b1eee4b3c75140119d2e365c74f818d04fe0a0474d8f771d45000e6af930f1d4e004474a80e501ce000c216842b084a3ac47568ea90b821894349870e8007038c74d80b91d5a4c3c75380010006009c0cf8e9f041a09d4137850b1d623a742bb88c305820352001c0031d2602e475680111d2a0094015801b029e056c74b8ea3269a4b4c1a981868037038c74d930f1d4e006c751819f04e609e41408e9f1d3a3ac404981930aee2e34a3e401b80063a4c0718e9b0586006c05c8ead00223a5401292cc8037038c74d80b91d5a004474a930f1d4e000400d8093012a3a74754827b09aa3ac428885c50aee3fbc448401b82723a7c0718e9b00063a4c031810f003e48c4389818f1d6209ec74e801b23e5063e9878ea7021e15dc5c681de8273038c74d930f1d4e000c7498063021e09d41378eb11d3a15dc04981cb1185038e05c8ead033e09dc74e8093021e09c474f802700063a4c031827d1d46056c370879301aa000428540d580223a549878ea7097613544088ea8817302e474d80d504fa067a06acea3261e3a9c06680031d26038c97a86f50efe487405c8e9b02ba11ec031810f027248f466580d48273009c74f8271033d038e05c8e9b01c63a7c01382bf00063a4c0ae803103d637240f340b982723a7c9878ea701723ac42bb819f261e3a9c0018e93019a09bc1398e9d1d460b0c0f792f4817304e405c8e9e8273007c09c8bac802f15dc5c680168273009c0018e9302ba4c3c753847b021e07dc00b85770ae63ac475781390126025474e85c31d5104e60018e93021e0574750930f1d4e11ec066921b247a04849f682bf05863a5c7518383253d005e3be956707b9004600880171d6202e6012802b00eb000401e40119d3e067c01380171d6201d474d80031d2605549878ea7021e0334000828104f63a8c74e82c30606004419f8139085612ec75685ef0a21005e03a8e9b00063a4c0aa8091261e3a9c0878577085a067c05c8e9f004e0b4400b8d9705860a3475140b9833e4c3c75380751d36000c7498155019a000413782731d3a3a8c0c98303058602e44078ead0e221abc99c8138802f4c3c753842d00063a4c0aa810f0122018c370877f249e47dc03a8e9b0aee033490b91d703c2005c0c783d91d3201ec42d407580620a4c03a802703a2) (ReplayFast.packedGroup 6 0x13dc26c8af9026254dca9d832b221e2a2a5c6c48d086e13c4a434b438e8a47045214b418786573a59dc327151f2abc575817b1371005e15086770c5a1234a4391df0a4614943d18af10e7a005c926424d8cea19dc5fe4245848a09342b384170b9923ae39e8797249a23ac0d5912f15e1287e31e8f5c941344ec3b149f9893e197a4f7c8a7193d27064e08c150b6a2c824cec6390b56196a35cc32f133913ce2d786b911d50c1e56f81b71475060619682a722ee3e24a0d87f71002046c0a980cf256a1d4c3b4921d22e60c1c1ba87090126096c97880cb0f8e13cc0c049c18b5632fa4d0c1231b6526761bb926124a9266e0f4940d04e209424adc325064e49c44ad48cf919e2b3a4ccc02b01f1265e4cb85b10b6a32f24cbcb3b167d265602e855f252d2646547895192a22ac419d8a7a92c756e44dc495ba70209424abc32d060d2546197832d1519253e4a0832f2b99250e79e95331f75250655184e7155109961348265216924be17f8590925326ac488caa102f62ae223fc43709fa11fa487c63d0c6e31f2482cd251a851b7e24386de91d7139c98648e78c824a72424c5b71091102620495ca90430c9441048cd8c9e55b2461c5b12b65205e30f88169007200c3a747ef817a1fba390c6130e4122de27694e68b2f14d42cb485b818255ea423c29925b120f62389476905b13a49bc4827811e3b2a119c62b046520763168ce28c0b18ac30248178882525240ac6412375203e2e88d6a9007524ca7047ef86a653023d5c11f26751e2619394b48efb141c9464779855651623bac5af21bd1d761d183ad08d91d6e6748cf309ee33c20ccc1c5038e0664aca40b789aa02da39cc05923b11cde07c80fb00b64eea39ac1552afd031606289568e47048c76147218c321884a66471984fa07b2388c4f710391c062d9864907aa14940ea857c8dff191c85f46fd8b7a256237dc5e71aad1bc608286f08de746d479746f186760a9c8e146df89ce48d236dc98326060dea0d4c1e503511b5e30582c68dab1904197926b0d8f25448ea46ad8c4e3dca352c5ad03aa4382040c32701011a86283810c8d2f18a43158ce08c07180c349c4931761180e301849709463372301c9f9091227ea2f7cf2727aa337c50484951a0d17a627684668bbf0e240c545dd88ca0b422e7c0930e45027e04f894f1d71170665293e88b33087c0d442bb85420aea2c9c46301f5164617582ed04fa06822c7d0331f9e0484715458d8c564e122c5c63d0b07189c92e45658cee0a9c3f445558f2e18b4a7687e8808b01141db86d50145145631687ef0cfe1f3c3a285148a3b17440dc87cb0e7a1456adf85508a2350e42e444d3801e187caad44c5865e3c6c9c18815100214543b4933c895b243c9c143e1894a4e0a1eec32f0d210f6e09081231b5d0f6609492f287af03cc55143af8a4a191430743418542363a19fc43b081a569423642e9894a13e49ac42db8b0e55620a0c141028e05b426b400588520012168c05b1fee0f2a04fc09f129e3efc1168fd88587027c113896a858309f498e429380b64c2211ec5e31aad063611e818c852310ac28b847107ae1eac256428da5ce1a7a13dc32d0676330213bc42727d509d6193959a84e703640b0814284df2d342d88cfe84bb313c62d42558ba21552108c4f50a3908362e6841704a908066928d4c821f06dc08782bc83df103499041e389364da20f0c53d001d077e929855083b714240e8c1730e9d072e10d832504a9067e0db82a12445063e61b8b1b170a260c61c415f8bc254f20aec5e5017d04e61e281ce826b180c8c2410fa85e154a085c033004603e206aca1f1a15001e0038f031dd2089477e40bb9a4613dc69d40b782da142a058d52101623c640958dda8163049408f8dbe815f186c31182ea810b34142e4408185320e3a03ace891d1a1a2c735406f8c9e390c175406d846a4b6c15b406b886e131201ec0cb23e1009e37f8134804b0cec1538105092e507200dc3351881005e0d5939a8027086c2e64011806e14f410f800f881a1732006c6210c320ba2005c28127e9001e00390f304524222003c22d044e41fa002c39d0809000e5068f7c8003002c0028ea700de003c0038e9b04ba022c6cb81f7004e018400080031686072405f827b1d3a024c00692310d2e1b0c2b593451b9d003600180051d4e01bc0008b43039202fc14080ae8007001475386d71d620014753800100de000c00893e31d3a001c74d800b001e09740458d9703ee3c5c6b24003801a3aa404a80051d4e002c037800f000e3a6c12e808b1b2e07dc013800100261a5c0018210802700143ad40038016003c0038e9b04ba022c6cb81f7004e000c000801323ad0046751800102be3ab41f1874f0a1d0036002899880170014753806f00022684758800b1d5a109c75492210bd24ee2005c9a11d6200f474980051d4e022c008899b07c500160018001001602c4002400b8006000400582bf18ba005c005800d1d4600040a78e97247e3a82005c0170116365c0078027000e3a6c12e81f70016067c5a18eb10d4a0fac752801b004a48b49ef40258006000408180d48037001c74d800b0116365c00781f704ba077c38c87d7002e009c0cf8b431d621a941f58ea5000600044cb8e9909a63a5c0898e9302ba3ab408592d2802f000c000800582260012005c5770ae6)) (q (ReplayFast.packedGroup 6 0x513c0edc1db0a150be617c89aa960316ac67d42f9957e2aec5508145031624a455c8b010ca60be425b904a960321d467b93631d891cdeac8873681d303a409c803690e354fc438902b024a3ea2438d53f1bf90bbe1a882ef1b7d1a5e34b8b148efb466434f469783722c021d7c3af15651126a178b40875f17bc5a2862f075e192ca598697157621c427593750efa13ac64e8a4f08920ec4a8e80be90e3192c2f19361230e0d7c285475990e21d62649c8711925322e4388c8a8e7321c439c453790e214da6f1c87129d50576438815c801721c4005423f90e208fa687c8711a1d377e438937a9bbb21c4ac74ddb90e2537a6ebc8712b31373e43895b09b9321c4aaa4dc190e24aca686c8711a1936fe43895229b7b21c4aa54db390e24dca6d8c8711ef10d1e438834697a721c45e942b190e20ac26d7c87124b536a6438903e9b4b21c4a254da390e24ae26d0c87127c5367e43893ee9b3721c49bb4d9790e24c626b5c87124890a5e4388296817f21c405f403790e200da6afc87122e933de2d085a310062af25a2c3af1576357c2738b4519ed357e55a8a0d157e18ec6af85d1149e02de2f1936f0436188430c9321235602dc34d4d5f827e443453346a18a4a06dc2a8954d0fa10ebe1d781ef90e2178ca0f840d03de351c3508215017d351e2f1840d03de52740d3861904f24d82606d2e10b3d11262e8813f0fda471c6a387cd086611240dc8c0c993b139c55c49ff82f627fa5a2cc112b422d122ffc1b70a4a0a7c9338fbc875f2acc2ff869715222adc55d8871086a04fc43a8a67146a53ac15091c1157a1d141d78ab4993347043a283ae903b21c493e85e31932469c20895231abe171a2ffcab30bfe2aec55b8a0d0d2e207455f8435027e299c55a82a10c763cbc3fb87971ad61fa264cc871283e178c308861326c21a6caa0817327c12076272843514ce04fc55f881d1e16152c8e345ff993a32642728bf70bfe27a26c7c5651ad7150c0144d698b7e21aa5a4c5b10b462d22086c8710bc621aca0f810d0b8e49146afc61926c10c5e31888650c360c5a432c8712ab604f49c8840d09d621940ae8d55843a172a6a4c8712ab64e4420683152632172a09fc13f0ce62b026a1c21b278a004a186c4eb26e904fe6a1813f0c9618bc6a485e306190c5e43895c30a5e473c18b93a2907716ac8b643a98bc6527218bc00f078e087c1888c92827f04fc506813f095e350c2f18d551a920c5c30c830d861a4d8218bc5e3293a352209fcd4909d210ec6af846d078a350c6a48633087620ec2748d5f08da4eac9ba8011074a0ea426e84b70c9652cc18b9320802321c4aad813f0021359629795409abf35246af84651aca014c7424d659a92350c21d80f9027e556a6afcd4909d210ec6a1840d09ba04fc39b4d4f90e24b72186c4eb081a172c18686869a9319d455b47e7816e171a0a2c7e70289350e33b8a909a7719d48c54d31877a17a2691cda90225347e1cd83b68b1b10cc2c64d0b8aee450a683d0a91d1207cc8724d018cea160a67fcf591b7a07cc7a24cfd86a20bc2679c4e9274d1ef63de8f7499e338047d68125208133be0f98fcc8de7123c3794a1f853e287a674c525021d02ae055807e99cf119407e4ce38c9a19b2670d49d0c3e4e425bac1fd1c692d2e10f831e862f189418b81a48f1f1e3c5a58d4f0b6634025a5c5ad0b4e33f23c7cb4b16e216945ba459b8c421874311859b29921e3a66fc40122dd210e8408667210d181e1e184ed1085181630282b90c0e18347ed43fd8a4a16cc1fe4cdd8cfa3ce20cbc533032e158a58ecb07163932fe56e8ad3186b13f45764b8d98662e3461a4cbd8c6628346ca4cad844a3b723c3c7870795326e04780951da132561928318921f18ec4874759a2ea11b2357c47508e6444a1a1c15706860c0c3ac86af026d0eee22580490775324e3128c8b8886110401b4c7da0d241742bb903a98bf4fa407e856687fb1f3c3c287d50aa60ff40f9857c98bb01540e3420f8326098c1074c5ba68e541c03e4c2b9a3e3a3a5d6c53d043217225c7c125206d05565c78155029e056c8084b8f971e05340ab8fb0971f3e8c7d04991864a086c12949519322254454f4b418a4a06dc5a04b8d988613f46154b43a5aa3522501c63325d123ae8bb917f1ff122ee94382f09133226452185a3148122662d385b115e922565868893964a06cc0db8b8a901b2034000484da34a1cd203ec03b018e049c03e47e7a96e33dc2488a028f3f204496095448c1f086caa142458ba20a1c0d981de828b52dc50a8cef094e34aa052c8bb109a05142344017957e02945788017159a2b6453a8325153a09147c98b430f3d091600b95c8814b29d41938aaf14862afc00b8acd064a2a7456c868515d657241228af50b5a0294322862d0cee0a845c68ae3090e10cca4384ef07aa183c3f3930b0eae1b7c2ea8af9175a2e3a122c4870866225444c88eb29be4e3c57c40a58a4629d400b8acd15b20c9454e8aeb285203bc07a84af157e121c4498897044615ac1ea85290a561aac12286cf014a0f8c7844bb1881a4d0a5d6c61b0d352d062d38552967754d430f939a802f2ceca878af515d60c9454e8a7515b22afc5a08ae3086e13c400b4b3b96760c9c5578a75064a2a741508af1148606dc39f832b065a0cbc5458af9173b178ca334b8f89de) (q (ReplayFast.packedGroup 6 0x270e31e86391911270609e898b09b6188c83e498b827a13724bfc97f1315166e30b859a932f18f45f8492f8c7224ba05dc0bb09ea34a2453d28314fd222619188a686a30d444448b50925f18ec31e8c7891d744cc1f88e5c87932cc48768b248783309c8768c7286a3139c51e42eba1da2dfa170c4e715d907962d791a2807b45dc400876911d610bc80594e902a600f20cdc4ab093e282a058c3c905c2194c05886310cae07242d089c103364f240e0951503ca2f4c01b8d5f0c4a28042ae892f01ae33cc17541e58a5a07242d095150ac2526c0f283c08337270417080b10792194c2d08ca503362774175c1c905c202c46ed89c307921684a8a92250ca6195c25b94b706a20bfc0c589c905d50d460e48ddb0ca60d44a2691a9132d27762748df30aba27724e0c3c901620f0c58348bb877e1582244c0bd1a451116296948f0746526a1e4c48903920b840588ddb06c2194c31883c90aba01741df8bd30c4a14cc1b086530b421a7c45d844500622804a7948bb8392141c05f43c986c207241e4853386c602fa1e4c3610392376c329869f0b422c040b883c88913072417080b11bb6270432b84af01620b8445d81c91bb616842448b550ac6277c29980d713860bfca5f45338cae072417080b11bb616842998a010c42187c318892e917716840e48ddb0ac614cc500862106c2194c1a8944d05e222ec08880be96a74654534492f8ca633f449743c9839202fa1b0c3610bd6519a1e0c3c107912d261e18560960f16842b443c98a5a0f246f749dd8b42545431881c90ac2187c30c89dc923b0444176448996aa2c1c48e848919d92c1e2da85a909262d82042d40d010928060f48d0528bd27b66698b589393272406b80f900b227b24cbc1c90b42265c2b0805d17a62c1c17849978c42265a4f6c1c90b4215a42b183c91bbd0b86a5b8df705c2195c5a482ff0b4202c45a189ec939339747be81272095270e4e185ab0b6a28024e1c9c30b5227225a4c5a101624c8c4518b47881e2f6a5a1c3c3277a54d2583c1971a0a54a40e14b018ad215843108619132f14cc4cb82f093db062c07d8f7d209613342d588b293bf07242d089db8ad20efc6d748e989e2352a005d52900160202175c2ed11d20baa4cbcd05280a17e2494c2712b0523a60cb94d285c3195c05888e9276e44bc02e852d0caa18c40e485a107860efc2578a0d29362f4c0f292251926142468c82e10316363c83088b30b6a24a2474d3b7225e017429686550b420efca4d81e50386228e193841b12bd22669c188010ed21fdc3a9832f095a542c9354817865e415a058c0b104dd1d6e32b88988b2b34bc6a28de11a35128e05781a0869f2d0c69c426f8eea2d243ba8b01168d069e0d385ca816302c407d8997282e19544cb85a111d102c64cb86fb0cae37e413789ed0972022c70281c51c2a02f41a780b1055244f4191907d1b7a0e4c2fa8cdb081e2d4a058c9971c2a38146fc89ed0df609bc9c187f70e7a022c32b84b90162059c0b88fb713b6277c3b1924d121606e44a340b1932e38541a78e05038a37e44f686fb04de4e0c3fb873d0cae12e404586550b4216542ea85f511461d6c251881709d6058c0b080b109b20e248a7481787261a147db8e4322c6205c26c44a38946276c4ef84f7160e49322cac5a11a2617e45a9838707be106c2ca86130d0d38560e485a1052e56dc05f4e05932e16842f0952891d354342f088e92a52370a700d3cf163537e632b8df91bf712dcac64df9881e336a6fbc657096d37ce319843b0c4937c64fd80369bdf18cc6af8d0e9bdb549c40c4deb8a6a1784a4e4de78cee2a7a6d4c2830bf1363e8cd8fb714350d5e1ab8359017d33d64fd8da898bb143c0b684dc932f195c17f84b7296e265a3adc26f0eb616d42d78d2116d127fe1278c5d04a5265e0c5904b132e22cc2d885b513fe33d2137c26f0b6a16bc5b94b53a0ee01d4a0590ac93f7564c23449ed8cae27b47a585b1123927b62da85af093e2d4a4edc9db0b5e278a4f4c63709c613d479449df93d216bc4f649dd8e7211b2251c9fb0b5e284a24bc4a313ba125c60d44a38912128c4ef4d5782e602fa67dd24d279a49aa675ce4305e1327627b848f1145323eae38ae698d30c949fe4c65993a2aca453c3471a1900964538025168125a627a829f0c7a189ca8f8969130e20642a492fa989b05d494d4025952226ac0128ab4981b13b48d34be5886a363a5a0c27515812cae21791f0914f09d46348c65114e31323adc75b09ea13f4675496989ea25a24f7d571275d229e5f288c3165509ee4538c59114e09ec64748a793de0cb44538c68875f30349a1427584ea0ebc5a08cf79aae17c44ac4b4184ea0ebc5a0864b26c932666d991c8968309d41d791fb0c961dde6df9360875f09d43258777075e0d6c9b047e785520c9464a947b2b3650347f282f0875f0ebc0e28abb149e062c17a8a35036624a481243af8eee40341d74777875e09d455d81ef0fce513c3bb8de2851b142c14647e78c5204fc5488abd14ce2ad455b8a35054210dc64c42f98bc64d84392861d0c321f9c18d4275957e0be413a8323168109d66f382f923f633ec55d83af04ea299c5278cf72b4509d613a8ab699f733ec6f3c23d05f133ee67d8abb027e29f45278ab914ce138c8a64cfb875e0be45a2c32714052d0650183ae962b) (ReplayFast.packedGroup 6 0x304460f8b8719fa06ac423828904160c145184c1f8cae2a0c60f8c6d18c227a260fcc1f09362a1260fc9e9150930461938cbb14060a6492a87fd0faa277c76c849713d2307c92a87f70f2e3ae44f48c109db314fc61c8b1b0a4a5064a678bfd0baa086c765cbad13fd277e4ef8bed13d22faa65dd1cf0c2a184c65d4ec1a4aa1fdc33986290a7e3b043ec8ecb1da31a8ca394ecba4aa1fdc3e5943516a638a621d8cbb282e38a419f4cbba93a4e442ea8cba9d8749543fb87531e22454c1824ec18a7e17445248a471d7b1a8c5c34ebb89ee2b4275cc3b5093d3ade20094428b330abc2cc4eb5903e3fe265ac673196938569b391e1051134c61ad8b9c9a1f14d468743afaa1a55c41d74d258a4a0cca449cf6b1126504a617cb191706260c6174317ab860c5a14ac5250529166629e85988a730f0c70a41a98a7206a229dc53b1a4910f621e8d3089cb13949a040e98fba03a2759c67526613ac631491f88eef507c3bb45ff8c5a17fa65ec62f197913ce24d84f28e231904388473789d21cdc9d54d99928e17444854d0187d6361a494c92905e1208610d88211b3131a66808b1a826b04d42c181b30cea2e12304c32b0baa31a22fec5d50c12533a09ac1350bfa160a757d5a3184d3ab632b89e528f2017a755c2fb071d027604c809d09b533ae5c6948286370aa4675831a9d531754a9c4ea7886617ea752ce9705e13a8e3fd8e771c3d3a865c088ff1705317ea7a8c5e83530aac0d44e9fa9e24a1c1734de78c7a160c3568de685f30c8c1a582f89d3b424c72e81fd22013a6e78285829d3319dc54b420d864a086c106497f86ce4474899825d84ba09ec1ea897e9d2f50348db4e958be2103c9ca449f893e00a2749c5a126d53a362d089ee9d1702240fa4e878be225325acc8b316b1366e6cd8d689d0717b4aa14e7ba3e648ac1074e778ff638c40f88e4c875f178c3288535075d00661cf8019102139a63248e688c8f126c5f242958c8e07542d393c31305094e14a8279083e094a73ac6510bda513c34e83550a1539ce0d98e369cdb4a9408b8163253539a695591bc9ccf10dca6b419783d637e40cb4e65a05a3f240908e24834707acab881a32a811a961ea86a49cc319d433b8ba09ca316849914e4b94ae294c8b78a548b2f22cc82542c18582165a4f5c6750cee27aa681d5111a0539260e985669c8f18a495b4e3d8bc638f49b04e45a30e4bbc8e44e41aaee1a7a71ed31d0d350e9e4068f4283a70e9c0e9402f803a00ba714c52326f900be01783cb2a39324664884bc9b3b18ec31c8d2e8bfb17f471b4d418a4638ca66ac5250af532c61708ace9923187c92442c18bda1944a2782c10d3925564ab8c8722e522be1d8833e865b0cb44578954990f082c09884d296b338348209065206e41648298d9d07d62d62627c4ef0baa33821b6c31906da250e18c816b063d027e04f811d06c924164a18e291b9522869dc83e5006a22822b8c9050ae23502482d1451cca0fbc8a3457187ea0f9c733456f8ae215bc868432d996233541968c86914314ec719425d9142097419d8c4f192102ee05d89049c77139c4d64e378c5243d2719ce490b8d350673583eb229134fe9398d3e9a4b102c2e64cb58cee32d205dc0bb1a8213c469a49058176352a100cd25040224142788d369c5f18f40f14b019f362c0474549439286049c0908f22929b39d475b8f31129926de0ea89b69b7336e40f88dba87b73b041ed8ed89c5b401c08e8f989c5354cc6f449ef8bc2336c4f7950c9c4f467c73a4a2194424502005c00b072d37e6ab882db2a8505166fc81449c2b17a44308d5e9c0b34ac1ca4df9a96e28526f9c4ed084536ae2848daa9bbf43240928fce9a533cfc6944db19c620f9c71745739b6215c42b991389b6343142b790ce8d331a64718856f1c7536be9708585272936aeab9913e9b3f17242e5809d1a9d2dd68318e8b02424022418cb75106238840fb908696eb42f45ba90729b1f016c1e547bd9b1e07dc3de4d8f9ec604747e9400ba4fa002a34cc5710d31350e6a18e349b073c1c0fb8d43a1b20fac86e4d2b817a06124a6ceb712992886a568e60942b2884253848d1429288651084951a5534a669491289a731d843ca4d299cba0fac8994d238e360822690ce111fae383268bd2770cb5344e2558493142514de9eb85371a1d3436ad18a4897cb1e5c5f244538c12114a682c841078657040e0875893e348247154333886e2d52164c63d0cb61fdc39e942701d627c45c341078666041c1644cfd836e45a2676c37b024e08224f8c1ab10810f5e7d783d713e1021e04381ea96fb12dc59d4aff95fe223c0d98b7c99370fac7304c73a366299a3c7c3ad08cd17ee316953085df0d2c177426f84de1e3a23fc64108fd04d62fd813497e30c946a1440989d6102245dc531117522de0488c9a8fbb10f445b406f85e601ba38bc0650e2d0c7633987dc847f0c746d841df8ba2077a0cfc5b1033d0846271821083c7139c0f14157812e08fa099c157026504d633c813485870a0c161433f89d60cfa5f3c0cb1b052d661358daa96ab18b49334b31a9723432592caab136a05ec5734b079e6e29ba062c08f01892c0608e900886bb0d7c1ae8d9e8723045c95281630721282e68b849b091e31aa4efcbed09362f9a4eed2791595272651389e7066a27da1a7cd21069d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38cc0109202841f06e4107440989ce2942107c629041d0fee90f80d71a790cb60b6850e85c314fc57f428f92da4fa2144c5e326c2355c34d424d9c7626ca107c7ed285a38da0e5c6b30b92087c01b41579a02363201ac0351f39041e2e88e7281a70c9c3094025a29615dc86a4019803216bc29f827501a6041c2f0815f004a14d4a4e80190b5e055c53e8a6715822adc1708ab882af04fc6008c5917524f1c8a641078eb60062069c84b003100f64aa949d0eae175475a4027864a086c14481cb0a76025c05382b102ae2cc200cc6570a7e006401e941f004e0c94410815f06be366a013c03d03de00641118b15125e0934196865b0fee1cf41fd828f053e509c5c381bb035e196c3fa87472aba1fdc3a986290fb2009c27185830a8a1fa4069843708722a5443d86b122e654b4393820e804f2a5c568917312ae54b4083820f01a2009a147c1ef162a24bc32d87f514f22a045418a89086e0a3a1fdc02503de2c54497865b0fee1cf453d8cfd14650cb6497865b0fea0cb43ec8add15d23494569432d98a6320c63f828f8a4a17ea126c03d03de2c54497865b049a1fda01ec019007a403429f802500320fec204828f15da2ac401289511d8a26ea147c02504460a3c4a88987207a13d4568428fa4aa20043b487f70e7a009419691d3130e0da415b842f036e2aa41ba8377019609840a99237051e3fcc399893b12721f12204cf050cb61fd4400917d0a9e3c1432d87f522fa29bc2048a76807b0fec01280190a7e124c192821b02be50cc29d94bd0cb61fd4400917d0ed2162c01e8a8d170e2ac40d584e58396385405382b0807b0094a5e865b0fea45f419282230b6215543fa917d007a2b14a2e8a7e807b1fd48be87f70f5e1cf424d803d09ea10d4272862117e100f6541887f11022b847fc8cfd1c7e176401e45559a2a1ab4339865b0fee34545428add15d22b1c5c38525086a15342aa45b1954e2aa427a95970c12261a2c5c0250a7e153e53b876904360c94532854f14c25174536454f97da3fe4a7485d505063b2a249c3fb1a2a32bc487865b0b061fdc3bb80250926254481e8ad10c0627a2249c32d197e261a204c95114c2547c53643fb804a006427588450b16103466d94bd0cb61fdc3a983fb087620b4aad84ef026205b40ae85cb0416124c9af8409153d124e53b840992a2261a1fdc0250032195c2068cdb0b16102450684af07ca0bdc4bf436d9ff2313c71f434787aa124c23f413584360db200cc01903de2c5409a83fb068e196a1fdc3fb148d1466252938c87f707bc52a86750fee1ebc3fa81ef161a29545248a5b1c96294c2928b5509824d6a09ac01903de2c542e895a3286a265c09a8c6883df507c2f181ef293a187c30c8d4926c10d1e40e8c3c80330d1c00c80250b62196c3fb85190a9e00941fd454f89da211421d939109de261c43289768a3319cc27687cb0ba251e499b9435108a10ec432854e87f729245268a5714aa291c170c33512d100662d8865b0fee006452f8657197217447578ac105c24ea200cc5b10cb61fdc3cb83fb003229445278eb914a90066012840d19b616c425d83fb111214647568657095e0f8c8ae801922c91f4e2778ce08a3300944a088a70a32295a00cc09500ce19cc32d87f70f2e1fd431486ad1126292450f8b87053e011c2a281af0fa6034c00c489396fe2e041da8ea0911310342f88cbb293a172c194861f0626556a1fdc6730ba251e41fd45b18c6e18f45cd8f04868f297c12ad5a314ed08fe32b85be804b09542d781c90b4214fc2d882992a5217940128347043608fa2d8c2550b5e14fc13a82550b5e14fc2d89417004916c612a85b10b5e2d3412a86730b5e195c632888913ca017c8a68c60911316bc63293831e361fdc2e885490e7a29248b48b7e909716bc29f8024903b18ec31e884b17210fee5a98e9a84ab0fec3198c0d04a90fee12a881d07f51f6633a8e988b1713ac42289de87f749f414c83fb0436264429d80a711110fee193927d0c2632bc1fd8d15151a18f42c583fb0cb61fdc3bbcc850c522a7c5678a8d17ca2b92309c4eb081a473c30a861309ae4d44a4e816d02b9191ea1a87d88a9f13b421d840d067e55e41d880311a82153a126c24d0c52298c5308a6d14e629ac1538e6684ab191c4499417045613b44f081ef0eee178c30d86190c6a19442e385c9041636fc39284ef04aa167c20785e9039e120c0758f2914122e8a586cbd717262f0c6928bcc84ab195c29f8255050635a24f0c3fb17362c345c3484b8372174442548938c8e505c44981ef0eee0934a1a863513c219643fb9337148d224e1fd8a768c8f0fec323889307f60be4ad18a5e91272d4c17c8c43184e126c32f87f711262e2c33c93369127310c24d88928c8f0fec3234b9bab462e6a323cc111a1a2fe468a863d0c52568c32d8e611496294452a8a570fee191c2c54bf997f207bc5678a8d05c2379a608ca4714c629845348a6f0ba219dc71747d98c521f64a08824d037239825fcc5d103de297a5f8d5971d52510a4efc40d00262fc430f8d488f0b0d1c9b3459f94aa138c52b43fb982214d42f0950d19b65274ab88ec1064e057c50184110d0e104c30887890b3e06ac1e683fb170e307a1fdc53f004a49543fe87850cae277c4f28ec307f60ed45fc4c119d820c9c65d8a03053249543fb87530e7a) (ReplayFast.packedGroup 6 0x138468a8845114e0c14ae689df081245444a08ff9103e1da411d8cb103be229c00d8350860b190c19d8304807b077c453823b1962190c68a84e10c6200f4a2895cd06761674182c68f10321d4c1828c870fc9167668a85d510c9139e0d58e92807b08ec65881df114e34544a0852f007a0c5cae6423b83de34520efc4e7191e13840ef92f72b9208ec5a944e789c2077c4af423bab420d420efcb5303be168405891e32b91077e1a884e704762cc44ee81df0812093432283252b9a0a8433e86a1191e31941ea91e92b9228347ee81fd0b39139e68a83b109ce4e8c64744e7966227740ef8409064a573433e86a106a1093656184e715a508ee1a881df08120c94ae686fd04761da41ba926b06562e74658423b847606dc64781ab16622774400899d2b9216f49b5423b83be102419295cd0dfa34549268cfb0e7a32c43b2865306ea0cac34e869f0a0e21546d941df8dfa2cc44ee8351050e06c411d8c8f0a4a169c4c181df0fa21d14a5282bd054a2d3211dcb3113ba1bf41a881b1050e31942d6823b0e36082403d824c84772cc44ee83510dfa31942d681b1050e19f4395873d0476529415e82a5169a20044ce91e92b912d3614387690e3e31041bd8209024e054445f84e710b91bf65988941064e0c8c5a995cd06a20a8420489dd294a1d043a287cf1002260c4ce8c8f0dfa5722598cdeb1a292cae3268668965331cc5594b27890e3ee2586c43b112518ae27c8ba68c0b18ac30244538f3a114a404c0c7240d11460798cdd08a11fee3fd8830900b00e40208dca8ebf12548ef441989ee413c47343a7873a09dca6e80a2868b0afc08283450cce0f8c18c932525ae495c73e9059024e3e321a2c3e306324b5c92b932520ba3e440938e808633400c3338ffe813f027c40483a6852f0084995423d89761422001c4b90005003689e93cb043a0aa43dc95bd068a0c8c11e8aff001a170c387875f052e36f409e8169161a280c68a86a301f602c40e282bf08320c647a488cf1b321ab220ccd75205e3f2c7aa8687100a10647754b0da796087489e8323068a00342e1875f05521ee414b813d047a1c3cade8aff038a01bc5548b0d063208048584b0d9ae20c3a3afcdbd07250c6618082bf06320c6e136842f255e1a2c3af43199ae60c3a006c3232796087c1548cdb06320d14586861906360032586c5c706464f2c10e913d068a36f42fa839295ff56f42978aff0b8e17c45ed4aff86463e7a554d58715522e54a298b8895532dc45ca8bde800b1e4c0024a959fea1d8a542d39b169206ac2d08f808e9710dc27e8eb2841b14bc10680e2858f190c163874b0fc120de0bd90708b471cf43cb85a286370c8c18d46ff86761bfa35bc4ed01f5168e15c860d26350c6e1548e970635067e197819f0b461ae47f995a306d2261c35b80cb02a6099c59547858646086c14c89ff055e1e123c3c0b128f10f1e32a852d117620dc2b083c72936554c3c34a7b8a6a336c9708fd0949313ac97b49cb8c5218b460949bb9c2e42141f79086934330649268c9e93230c9410d910a92530bd432782fe8dab13dc36a46b38c32188449495128b0f26cc4d789bb0d6626b2101d3f30bf107ee0fd82031d0207e47184203840607dc87041fba22a39340fd90ba82df09fcac1816f0b0e0b3c2cd48b180ce02542129230911f2c740bd82e185c2223c60381b1175520762dd89ee8d2f207434b434f9cb6397c25f8df4824b22c41a78d328247048c0928e10929b0f944a6448f93960fa41fb8e088893123c87143498b6e27ba009d3970c42004a140c449238104d6192863113be14bc307821b1f0e14ec59882b105024e5c469813522f60d2246bc62d1ec11bae3fb87f50f5e45f45f845858b0a0f8a354c6eb0d5211ec21588d71ce122c61a78d3e8d5f44643578fe308e23f7a3fdc9910ff622c40f88e7708ea3752458ce1f08ea374a3fdc7fb03fa07dc458495382ca059c79a47ab9f6e254c4d087ab025237424d0c953134236da504d0a9223207c487249e1891612445a84991932211d47e08cef1bb1276e5938b28939741441f88e06937f17d46eb49b7936e26924dec83116b1265e3698997137a047c0958dd903f237524dec7bd1c6a07e472749979602047c0958de8932339dc84246dd8e3255648e440af817e1b740b280ae92ff01840338e5892ef281451483d5142d1d6e30d875a92d3431421590ca92ab02c41b4419380ca064a131c32b0101085e10b81a88327064c13185ce86335034a69831892a313d475d41c1a79200dc0e089da9277187c7c18d5e927313ac81c490f891a4f02268c40d17b50d6e31886530bc64d846b2869b272a0d8c1ad91b909a2142a449c4eb081a55e2222c655276e16dc897844500ba554a444c22921e12196297949c8e431c848c7856087f719541fd484b886e34ea410c81f0d21083e2e8820e903b06dc0d98b7e8813102452b480d9c024f3c0d98b848947193c31784a305cd2026000880d045a3da2249c493137a06dc4e547e982161d72037c2a9068a01bc89e47d982161f723bbc50b28991d6e30f86231ead18262e886088e4f19cc40446b39bda239a309c2a926cd18260dc8e368c0710cc32282328b6313dc8ef45af85520d6c9b3458ba40637ca2aad391293a003caad816d1b81153e6818d52841f19cc1074493837226fa21cc40d1d0a)) (q (ReplayFast.packedGroup 6 0x4da01fc0052182054403190c90492431c04a80431eb609b401f90c300d23bb402080c302660d0c030839a826700fc8618063219204cc1988e2a826701a477680431eb6030c01f90c3000a430413681510492431c04a83df218a019c93f9233244a04cc972439ba3de0052034c03f083a430a01fc005218209b40a8806321920924863809500863d6c01c844b007e38ac0348009071722fc1c540a38492431c1ce80431eb6012401c83b70ee21b9c07b40698492431c04a806321920014860815104da00fc71580431eb6482477680c32b7649fa01fc06107ea031c8f7803e800b018c8648249218e010c7ad80a321860124225839d000a38ac1fa8923007d00160218f5b00c6432405190c30896432c01c8005219e01a46cb8eed013222fc068901a800b010c7ad80a32186012486581731b4242d413380051ad6026404b901b1dda208c0de40058492431c85a90c32172489483693d3000a1ca2051c34300c64324051833187de03e2051c41d01463bb20edc81317ce1cca031c0632196092486381db218a1094033809500863d6c19890c3287a0fa420490cd0bee17c485c90cf0196098493f923312920e2e9048eec8663432c12490c703b643141cf842500863d6c20e8eed0d9a2522031d0cb00863d6c01c8063066238ac01d80c700fe1b04919841d07150cc6403806380c6042606180c713e23bb2031c249218e076c8628425073e430c23a87070dda010c7ad8067012a00e4204927f04b212247e780cf0212018c04b8d5721820cc40bf40638072010c7ad90c30092092486381db218a10941cf84750d8201fc7158067012a102493f825909123f3c776839b10ea018a244c1710ddd11d63b6878b00863d6c0248249218e101c1dc84bb0a7e09d428441db8086076a239cc5d0a11076e8cf83e303b613ac3ae94db095d092697084131dda010c7ad840f2186012401c808b1c5650f412444718122053440443fb9ce211ec37a877f26290e9e06888d125bd04ce051906d045a42e411185f7219a201c71583f1218a463c89786a281470e9c1a1406380c6010c7ad80410072028c0de813304b2355c86043a780863d6c02080390491076e0ed83e28737010c7ad804100723f3c067814f07360e9c37280f71292217436584850ed64014408958921890e9e0218f5b0d9e25221cdc0431eb60e6695a95bb0dd90e2e4a48eec8607032c965403f807e0052148c807218509ce86782612171092642d80c1247504be12481f4808703ec021812f218a0f7c6bb85e90c36188c65b412f808610f4864827321864eec097427384e640cc02190c9088e00e420783c3218e0e7c18188071c560fbc13a829103be432a181c40f218e0f0c1399033008643242238fcf06060fbc1a1c8071c550c0e23a839f007209d414895450f3e432c3bd84bb0a1a16240b68735203509ce02182730786432401c88071c560fbc0c2827502c2059c50288511432432a139d0c90072430c9dd919904e64a14865901b1f9e11cc426883c8087111c01c804d08ca38ac861803f00860b7c862943d1a3e1dcc364885b00fe3bb4064933521710b7e3ec919e8087430c0268e2b2066010c1fb943d219a12dc2dd83e2825f467c86283e7156a11d42388fcf2352432a021c0c7007e00e403f86c10eda347c1db90c50732467a01cc0392066022c7158043025d04de2fa90b88087022c7158039206606140b18fcf023a3d6c0b2818b1a5604dc7768d770102164c1c5945121720b7c3f88043044e41b49f890b485bf00e4819818502ca43046bb818b011638ac0b18fcf023a3d6c2c9838b2172097c07d846521864644865814b026e3bb40608061011e1b3c36586c30f8a4d1421790cd0be2433a07cc3df2189037607d80f901ba119a09bc039206606149048e2b00c2107486180392066052c0b0816702ca058c80d90cb21823f3c048811d1eb64cd485c84130192097c863839d084e1b6413b40d781ae339a097d0c91bbe04ac9428f5a81531bdc0974039807201160458e2a807305d403881270b1e3d6c06b8039008a04541fd83e2808b01c40ba812d2192049c7ad858f01ae031c86280fb088e1194861943d073603e402980451dd900e60388175025a432432190cb024e3d6c2c780d7018e35dc30e862106063bb401c8501057e0b7c15482ab19ce430c35086fd218a25a4244869f0072432c0a980c7074e431c09890c10072432c0308343015242d413281368153023c11085c30446433c050826d01511bf6721901b074e4b8486346a181ae339c038943d0216467a280c07102ea049c7ad92570b1d0d0e350901b218200e404790cb00c20e9c98a90c7245e332c91890b504da170c867430380e205d40938f5b265a163a09bc30301224a3c1818091026e0d0c90685008c8740cc3218e2a8d43339c861469f9c86406a05cc3f507f20fbc86190cd01724312321c58f024e4a2c7ad459da5761e42204c14d029e406c7218fce86a34c0c4c143058162568a126c0b1130d08ee33391108313254c0c441df82e2143a01ec4e103be229c11d8cb1007a323c00c95c90c5e0c1497b859d08120c9c9ba894116a657344a78351049a0a7c0db93b129aa22d4631873f0fd6099c217828b020a48022cecb5306a2077c01e8c8f003257244538cfd0e821f3c4c1881d13b90c160ef803d191e0064ae4823b1962) (ReplayFast.packedGroup 6 0x80e12385f8832316e4595418d801a00620c3d2d7254a0e4a0bfcb29099a0f544d7416daa02158a0b4cc6b169e306ca4c8bb682cf012c194415d8a62159a0add4f9212905060f6940d269504f62f88068826f080caa14133aa0650da07bd2050845012e02581ef062d012e02580f6825f2dec5878afb03722cb208cc89516e62f840d88c4882130d5c9a54033892600ca07bc4eb081a324426985cb027a057204ec43d1be1012e20684eb01ee1a1ca2883110626136c9a8861b0876110402584230e2a0ec4149803d0796014408485d50be237040b88507106a283425787ab0b0d012e275809d01ee1a1c18984db26a211048cf84430876514402594cb2406015c38a81090be237040b88835095e3a1c3d589aa82134d4430f949c81ef185427584d71316184430b8683013602fca38850e813b03dc27583250d0e257ca1989c1013a042410980be8213185c1928c9506ba143a07cc2e5034103de04e832509d6135434383250c2e41f4a3d8da1063d0276275809d13bd03569528e40819305f429040c7886a1baa061c3610a66519a060cdbf239102e60ea8004816736a493540ad95b20f5455f40aba6a6368a051c61f0aba11b2050c4fd199901fe31c8d170af501d62b8807520ee0fac8ad868b22bd01f673181f7220d01a6a978e6280cf56b483a4063a2e225d412740498c9a16eca68404585ea0012021c32f12a901065c78dfe807f4f44abb948909b100ee1fa918f210500e658c81b3170500ce4ea89e30362271a011cfc31c320484812401587ca0acca66400995ea133406a8f7c800b0014819800900460052004c009233e0eb41f180332186022c715804307ee0fd486690c9039e0102011c009233e008c0218f5b011638ac01c8d7700762ce442d80c91dda42e420f824b240500ee55a8249218e109c01990c3073a010c7ad808b1c5600ec01c86bf0d821dac3b683b9080e14fc27e8275140900ce1ef8009800a40cc8cb90c5000a40cc7e7800908f600568c890ca8013431412490c7073e10940048db50dd9002612490c7218a3f3c1cf84250012010c7ad80cf00ce0014819809500723474860922520da011c202878d0d5606446d290b480133f3c8628249218e010c7ad80391c5600ec01f80150012551200ac03f006638ac7e78249218e431421283f1219a010c7ad80cf000a40cc12490c7012a00e46bb841d0836005477680c124364fec0ad901b21820dfc0c3403f806638ac7e78249218e43142128005206611ec8658167007e0f541f891990a1e433425d86890be20054408859d219d00fe8628005206609248638039233212ec20e88111dda1e34361885a8067010c7ad8e2b00763f3c0678249218e43141cf8425000a40cc01c90c3287a0fec86581672332143c25d88110f1a1dbc1dc853f04e900263bd877f0b121b2405594fc800b00140a980431eb600e4034806300123bb44a4885d0d9e48cc278921d00fa4ad48628fcf02d24c42004c0090066431401f9209287900ce0198068807f00fc0218f5b0012430c024800502a609248638039021222c4361804480c701a412490c70012430c1ce80431eb6001421380631dda00cc86295b500f9011603f8044806709246bb803280c70e744a494dd080d00ce8cf83ad004600cc20f806280fb00fc12490c7000a109c0a9809500ce042493f40698492431c00490c3073a00140218f5b203612fc9a387030f2609da031c14126ea480a020c5bb095d00fe0228009218601041fb803e8083002403880630086430c0028041218a467c3ee84b0808300e40218f5b009202b403f86bf0492431c21383cd11521aa47e78041217217d42b9803e80c738ac86180050072432428b83f513f9010612f825b04c2430485a90cf01364c4a01fd0cd002b17dc2f88272801300140a980431eb600e40048fcf019e005495a86ed243a162437187090d8a00fc056872302fe43244038e2b007601f407b8285088e42e425c85f726b900fe00280091f9e00540218f5b019e0924863842702a6025401c921b018e0d0a00ac47b01f1002640380152036002425d8fe480130f7c8628807002a406c0048249218e0e7c4038e2b018e0184002842702a60254ada927e801305a404c8008802b38ac06380431eb600ec0308249218e00142138153012a00e425f8c5b268e483437c86d101661c1412c817f06e20a1485c85f7053604bc11180a11dd9002612c80be800b09248638005084a431400483df218500260318249218e001421290c50852433c00490c900863d6c01f8e2b00760054360876d08960e741db403fa196018c12490c7000a10948628429219e002486480431eb60f7c861844b007e05c41f1919f0b0a19bc019946f219a33940588118807f010c7ad90c9089600e47e780cf0715002686483df21860fcc0044005807e433c03190c9000a02e47158291007e433c03190c9000a0f9c1f990c5001316148664005807e433c00290c100c643240218f5b001238ac01d80150d8a1c2c0344009807e433c00290c100c643248658249218e010c7ad80c30012010412f8265217237040c6816d20da406c06885f7100e4334861854b073a0f641dd87730dd1002603190c900863d6c0048067218a0f7c861844b0145030e0658136808300fc86780052182054412490c7012a1f14382804080d30544020c0390606))) (q (q (ReplayFast.packedGroup 6 0x28d2078cb4504ad03b60408a2d0c5a476c517829f023e267c12b93ab1476097c07880ed147a04143248853109e46f4188824b0f520e8435d91cd059609a40ca86b123ee07742b585750ada0d1212fd3ab1476267c51781051e4255dc7cc84f11479095e040899f023e476c07d839d13c228bc5168a3d146e041482194c31e4213bc52292411e69094e6f4812d1f75047e08f8a3880af0f2c02b8256823f471408f4237934a29fc0798a6082530a640e2411f935e2ad456b91db00f6094c54081d5011603ac8ed811f03d607b40188115046d047e71a8129023e37fc96b8dd484a72ad403d8ad70b5a02048ed808b04a6042c1f2829703d6097c0ea8a8084bf0a5c07d8ab5057638e471a8d89094e384c5378b3b2415094e03d85ad0c5e371c6e584a70cc631d40ea8dbb03da55bc11bcd2b0f55083e403804d08dd0666418812908e900e60cc8039185906660db84c082cb48249128256817306dc857404f84ae013c0cc4081841e19c40b285bd017230b42928b1923b62fa40ea8ab51206464c2d0866d0c32338c04081c5170600e461785d1052a1f243e887610e62533c2ea85c9041645c411b907305060f9c662880720dd02e60b2820f04be338c8ed80b9161e28d413189a28173338c8ed825302ca083c8ed80b914c1098e08283d5092a0f8c7ff92571f19094e38c81ed12ea38120b2c2db0cda186c671867123b616f418181650bde11ac233826310161a141c785f7198905960b283030ce216f416d825f19c6464c0db82531b563df484993bb051d0c0e16d825f19c628d44cf8253092a129c5ae42539efa01341f18d2882cb19c42de820f19c62aec0b28b5f04a6267a0b2c6710b7a2aec1078ce323b6059463b89e704a70f5424a830282cb0b6c107866d0c36338c8ed81d50a4200142f7838f0d0a119a040c32701020e5c81c878502ca094c1b742db8cda186427386708577350c6d883f507de435a131c04d08d5083e33885bd0cda186c28682bb05b6097c67186712326476c1318223038a083c6468d5102320a7c2e88d6f2341083e339820f1906351414f85d12341083e11181c50b42186430d820f1a5e2dbc27b81b1212a15548ce42bb89c2119c01e42638cda18d4671919304c62dac5bb8b0916c20c9c27b92f7072e020451a84e102ea0cac487426385b6097c671919323b614444938c79191a32246418b97036e098c3c28c5684c70aec39d917d04c61a42288c2db04be19b431a861919c6464c29981b71b5a3fec40c873b247214c44c48d4b17ae1e1454c833b25fe082c288453185b614cc0db825f1b5a206467191930a9615742488a2905b614cc0db825f1b5a20647fd87430f3a15746f0850d19c619b434888e7065602040e28bbb0a62056a2aec66d0c3a338c8c98d35178e15743f0893901751576195833b26ce32aa2a5d09312da097c9318f7c8a670b6c286825f0cda338c8c98d451a5e354427b8533227e46749dd8f8b0b2914ce6978d45091a2aea298d3bb2339143616d825f0ce2168467191db076214342de8533038a14c45ee8bc7176a2c240db848d212514c633885bd07620b6c12f85a119c6476c29882db0a1a19c42de81c523b6338c2d0825f076214cc0d88f0d1576424c2468d2e8a632cbc2988b6e8a67320c6a28bd70a630a7c0dc8f1c8a1b0c9c20d92f68a0f42540f98e5e85b7338c539425f85b6097c67184cc85b719b4075850c84bf19b4075861b25fa141c12f8ce30ce2476c16d800503aa28da1c7c71912ea0e3a290cce323b60754002894b03d625d401080891d39141e12f866d0a0e148451689a30916041405c88cd1fd5148612f867119c6476c079899f03aa001416dc2db22e207ac01080311b3d141e53580f3135d097e28380eb0cda186c97e825e8a1b186c97e425fa3b629fc33885bd0a1a19cc336863519c6476c316862f145e2a245408a8714fa10cc29283d5090e0ed412f879b0fb623fc15084e128a229e2286d19323b62a32283d1db14c114064a583e50532360c6f28e8908f639f2273c40f2741136e3f4919e89ab344c13a44c183622f12247c763153112262788ae48623525c12584c1062111d667f8db903fa07dc7a0445383fe24144cf44518f7e4dfa020c0411f55112e8158dfd02563cb2146c64b0519112614f94d5066a394c0f882c68887331433381fe88830ed422844298cfe391c3a295be884f493454c4423917600d2204c5250c11101e33489290ce1101630083fd8162196a1fdc63d237e1fe48b484e70cb50f662928cfd036e169ca1843bb922a284a1a8c35118810ee60db82bd021e114c3a143b7881a11cc9c843ad8f9606dc9c5439d946e03cc516439b878637ea1c5c27905110e0e2de837f8a5e2d22127c48f049d0d7630c8b4886af329493143438f824932198c63b0891034e93e80d2863f012c6a3427390c209ca18bc6311c910c4633a8e68861f0b3c74b430387c644ca172c64108660cbc1ee86bd063a20642a19526856702c492a414392da050a09bc13726d50a4eae18134852310843c4415f91464c8a099c15f02650a1631885e3061e4e5213bc583009650d20e0c8bb038109ce2768d0484cb06dc143851d1a45097e1da83fc84b70f5c532424fa0ba41541f58e10849750ac8de42498cea3c2a123d19307063cd206ecb4316760f0c2ad846f28aa0372109c5e114f5) (ReplayFast.packedGroup 6 0x6341918091012a25f49ab8a0312c1071e0e38aff0fee18c4a2883230f5e1cf4037865705f214bc0258a0303ba218c8b481ab0ace4dac21084150b8e4c1445b924b064617cc75541c7838e219a11bc8dd0f5e1cf43958091012a023c04981ab04720adc33e860d09924cbc2068936838f1fdc3a981c683f74d5c49b41dd812202540ee41f18ea643a20f2c2731261077647d9357120d065607d86332531059e037818d11ba369c46c4129a96e197a037c129011e024c42c816710ee217c0378853036208d439691bf032a0af2037c06f10da04a442c828710a5059e42f81dd110201bc09481672b350776443812910b2225c0488095011e024c0ee889d098e1ecc397880f070622320eec897011a02546f1889110e621ec0c8c4f122de10dc32283d5091a5242094c09502520644440888710be21ec8b787b50eae369c8068866838f369c42f41918252220442f8877105203cc6e6848b10f504a644b812910ce18bc186412990be04a40c88877032b03cc414419190be04a40758da70eaa46fc139888d2382214a0c3c21b272e4d9c267832b2872172a0bfc75710410596764857727723b3a091c1b1117101be4438123112e0244440816502fe01bc41c883f24ea1ed43ab8da7282e20ca037c17f012a01bc8b7887a80df1ed43ab8da710f60254125886300de219a0bfc091012a268c48088f5086e13c493a824b0f6223b43d282f30ebe536c448416590be025404893570f621e64882882882534e646d34123912e048c27591508247048c41a8015081a20b42584123927216ec44888a1081a048c2f8949d2406187c00f88928247025404780931df2370c2f88ed71de5047e2f9839482370f3c76a4107803202c408d810704a9046e08f801905661fdc3e580b102361744714811f00321e1c15987f70162046c2e88223282e191a08fc11f0c6e19cc2e8801901621e1c15985830fea45f45328a6f14c613142899482823f18dc33985d1003202c43c382768237041c01e85d102363214a71810714ee046e01e85d10cae046c4f28f1a823719cc01e85d10f0e45345058f1a820f041c0f295a2820f079408385d104460c7ca1a824914d9041ea5d8019060a29ba082c34d1c09007600e899881db123c53740dda6e2071a06dcb0714c903564b18f3281772dd40918252813b109c53740898a4a169c08340878066242c4a381b307390206403958c80c732fc27b8488807f37144fd903508d1005604591db007e55dc00a89a300c646443d540638d6e00544d191db007e018c04081c52aee4644044408181ba03ea01fc08709d6476c01f801514de1cdc07d92f7023e02044d1849106fa0e2479a809d09ee29da043c11f010200544d18a6f0922018c07691db010e495c07d82970fc62cec0268089071a34ac0f3883081131a8c4384087823e00544d18a6f0922476c0439325011202742788a6c813b3e64803811b20c1022608f8081134629bc24880ed23b60e346958247244a02245c6947f1411021e08f8081002a268c537849100c603b48ed809d010e1eac21e958d071a091c8cf83c3171a1abc0e28e8903fa42a204ed241022a045c79a8031194a02f45c681e71a0d018e00a91db127240e42768063011639b4043c0fb023e268c537849123b61eac1238b8d1c5a0412031c081207213b407d8939064e00544d191db2aee14248c887ab02ca0e040314015802a036c04e80ed023e476c2f780d5017647140438f4f099a2ca41ea83e32145021e0d889471eea07f40f88dc7010e3d8a05dd1c501b6005404e85ef01aa04a48ed808112ea022c1c0838725ee17cc27591c90a1202ea094c08101160e341c380ed23b619a447c86190c9a25d487381290f5655dc52480ba825326ac2d985ad1f2a289206ac08123b618bc8c081c5194a48940c8811501aa0e3499487ab135616f420d894c81ab46040e2819107ca476c4a59225194a045407685bd0251005606d809d01da476c1938015244a035433484230c9a0f944a58299030e04a60fd86d3132e05fa06ac5bd002a027406d9225006a467c8e280d4820b14247448dc71bca286c082823681ab047c8ed896d022a00d498094210bde24e4076812912960354284850113562ca43de8dc681ab09d474380c0802b0054904878880c7242447c4015864e509449c80db013a00542849191053236fc1c94015864e02048ed801503224ecc33185ef01aa018c05dc0ed023e341c50d80bb2ae60f5403d83e31cf90356076811f0102476c06a8f3507c61b741c087fa802b03b408f808123b618bc0ca864b01aa52c479a8e7507021b7400a87fa832b03b40ca890b036e17bc59490a91c4201ec50d4195832a06dc09285ef1f31065608f8f511e9e286c2458491158d036e07d809d832a0a5c04e853900b22cea04ec1951016020414b811f23b6495c276820f087a03b4a0b8481013a186c334919f238a17dc0f587fa813b0204276820f023e476c92b80ed0c5e17a404e80db03ba4ca43fd91c503d50776317918f0c9a16043344195a82e13b423784692952168481c83c30762476c040948908624eac10780ed14060e243d589a713d600cc92687410f9e06544da85ff12ce47144eb419593ce259c4e640ed823e267c0768495146903c633a833281db267c08f91db145e041407680eb24ae0a5c07887e31f8e1a8c0c88a4104c6)) (q (ReplayFast.packedGroup 6 0x43fb801b07fa18ec03688e300de00043fb801b07fa18ec0488093002216bc49a88bd12de094c480401180de00043fb8011003501b603780010fee006c1fe863b056625e403780010fee006c1fe863904c6224200dc01b1156000440c87f70eca01bc0b3917700da38fca1f851700362312036c06f00021fdc31e865b0036025444891170b5223240b3801b00fe0dc414988f5113e01bc00087f70c7a196c74981ab0b42023c049829f00da0a0c435895c812b01bc00087f70c7a196c2d0801b011a200c46a401b80021fdc0378095016618f432d85b512ba01bc0b380010fee02cc31e865b0b6a2674448853500fe20643b28ff9003617549b788de8167025400087f7049624aa04ac06f00021fdc4ce825e80ff00043fb87650e9201bc0b3807f012a251448d88ef053e22b44ce925112f6224204ac0010fee1d2403781670126025431e952d0ea2196c0fc82830b4221ac46a409580021fdc0378095038e196a04ac8ed012602447cb81ab1d26072a03fc0010fee01bc43392550b420244049816700de18dc18485d500021d940594011856600441fe4001800206ac03f802704a9000604a800100fe1cf40b3837100de023409a8019048d000603f80010e7a01bc2d782b307fa4b0c48b4095800201bc04a87530e7a059c048814312ae369c476409581be0ff203fc0010f5e024404a807f024605940fd828f26ae08d40ee81e4824701fc0d488e1024623ea0d4c859012a02443d79357035201fc0ee41a9835601fc00081a903f607960378e9303ca27e44ae41e5a4aa01ba0d4c1ab00de23844b288fb03724954749896082cb000439e806f11b245a415b840511b5050e47791691235037e3a9873d0122024c300830b056e23ba03fc00100de2164083888d00fe224431c865b0b420dfa03fc06f10b2041ca87888c802318ec4bc400190be07c43a9872b011e024c6d380010022237440782490a5e08dc9cd4011800207c43a9807f0356004412483c301c500460f8800100fe1d4c6d3801080ff1d4c6d3806f088e1ebc39e87cb0122025415e82b722d203ac305860d0c02246c0f280b10492154c8c283b10cfa0cfc2648936802306dc4564001828607c4000801107860712008c1f10e7a059c00081ab057a03ac15b860d02861cac047809319e600444729103118100463d7872b012202540478093099219f411c8858800307c40a18001078a038c395808f012622344078858800307c40a1800108160ef42c54001811a07c403784ed02861d4c6d387af0f96024404a808f01be182c306829f00fe087c6af816510821d640e583b1016200440d48001056a154c7718ec712fa170c18a84cb1dd60c6c76f41a989da023403f821f0eb2024404a8273082e3cac15a901682cb01fc901808d043e00dc06c863302ce0dc403786570122023c45b8ecd0b86171417e8ed31bde53d444882d902c901fe14f860b011a06a4901882701b2353c01b939b00fe072e13b806e83530a7c30584ed00de023442081a90396105c3ac807f04ef006449241cb812a024c83d82b51ed906a604780931db60ad4000407f80de02c404680310b3214f40d481cb039a22442ea807e81bf01bc0f887f522fa1ff43ea87af0ea61cf404682b901d6210406f861f087e357c0e5821f0b3217540e68295016206a4448863919aa550413b429582ce01bc00c89251ff255044c940df83e21cf415c80eb1082050c14a92030122023c06f8ecd04e70c4c50140df811a087c01b873d02ce01bc15c80eb04e618cc1b8865701be03a445b85c501060bf206fc08d043e00dc39e82730c660c4c18a80df0576343c1588ea48577059c1b8806f0cae0bf2158c06f0e7a0adc3d787530162194c13b95a31ab50a560f884ed0e7a0ae4075846d083a024c0478ef502ce0dc493d806e84e7188c14e82b901d61f7409c82b08287059c0f888010ed21cf4046821b0a761394192808d13be083410d81ab056e0a749cb89430285083610681ab057a03ac13941f190ee07c43d78091012a4d5c440808d13be095211ac09501221ebc9ab81ab0ea61cac0b3808f012608d414388a51182369c0258236851f1cac0b3808f0126238411a8287117107ee147872b02ce023c0498859101e510445241f190b21cac0b3808f012607c447d94c5117107c63d78091012a4d5c0f881dd8f5e1cf418f81dd118207eca4c8d3110c507c63a98295122e369c0f8429581221d4c0b38093274a07c604a80910f5e4d5c0f8804b110107c60f888ee851f1ebc3a9816701220254049896126ae25f418f804b13264e9449e427782ce024404a809313264db449e804b12fa131c4c24263811a376a12fc3af1121095e2d48274849701bc31b82b304bd071e31d892082cf059c03781c70566092c4ae88d522f226320e3c16700de095c131863d0c6e071a131c16704bf01bc32d899d0b4227bc448425780de28d445588c50c7a4e7a129c1b71f2d092e03780b102ce21b437d94b7276a22420e3c16700de023400c892b124a376c4ce889082cf21b43fb81c702ce1d4c125825304ab07c442f4253831a01ba125c04b0491059e0b387f6848f24948b4890c82cf1ebc3a9824703f6059c124c90d1b4e24f20fdc7af0ea6024404a81dd0492369c0fd416794061d4c395808f01260c9c0b3880f10bd09263d787531262369c0ee424780de) (q (ReplayFast.packedGroup 6 0x4e614a864b0ca22bd40258aeb157e04e4200952a852b192c57882950562192c52142b18c96194457a82b118ce0ad630c83a8856317fc33c83d8852b192c3298a8a825f192c506409592d602546568efe8037006c4cf40838106057c004808280af4c0402b408381060ac414c886a810707bc13a82b505720064158812f17de311404181ed163e0f8c3528c2c825f0ad415c801909aa270c13a865d0fee1cf43ba8ebd00320be4097829485730ac432b80b11bee05140e286a321550ad615882b50bce54a215ac6fb0e9e0d2c158822b10050ace2578cbc856308fc32882b10bce1d3c1a591fb05350ac637d823e853736fc34e4295a49a43b462a428f8b5616d45da428d907649b44ce428589620052049c699012502ce73f90010242416a031c063197e254456d40a38b7a028c00a84068147028c27684b0814716f414288bb051a1994ae188850ad21584652861f0166028c258428d8b7a19ac1ae935c850b09cc14281bf0c324742142c1bf02be101c5a484b084ef191475342738a5e06fc5a44263881e11ca12fc5f90d3a35ac34d42558c620c32129c1290fea45f44738043180506fe0df832504a61794a2241bf8c6206fa129c2170ab646c42f885c8849717c4061424797e6075459141d383a6290a10bce9501c5074e57a81d5151507069268a9e82bf057c3188327037f1a1c2f88411272906465bc84a5079104e6571819115b1039e26f8206813f19d498f40258ade0092038c1b900e101d614d85f88037027c515400980120f0c0048d650a5e570c2b3928100b24e1c03a8139043a186c1444009aa56002420780e28013170400d85e31aca14bc00482f901ce159c9f888650fdd039e207952a8037570c2f18dcf095d00261ad95c30bc6373c17b8d651bb645c4002952b2772002457a8a0d00350026ae185e31b9e28346b295c31bb60d6c8b8952b2772178c32b82f7000a44cc8a185770011020e05e83530bd650ea03acd65050a4fc43f7832880db01b4318852d0caa0aa43128075088a1414041893a80eb1114a5b806d0c6214b432a82a90c4a10c409487f70f2e02c432b8f87064a14140418c930b6e4edc2d7803d095e0ec4284806b00ea11348b38cd315b5020e0df821680eb1424123807500c6233c7cc40758a12018c31d86310552189421881290fea45f43d391d5293e0f3419585d528f6039c18b81d3244a01d2035c03d156a2b040358ab680db4554222912f037e14b47c3808300da04a43fb873d249a325c31886550f2e02c432b82b70c1a0a744348c932b8a376c2db93b7153e12bc28483b122ce11346514083888a01b409487f70e7a14b49cd81ab10c218c432a81bf127652ac312406daa1e21242db81290ffe29bc1258657095e2834296863101620f1c8a081c100da020c0458b011345092e48188fd12321b7c47b424994ee568c5794129816204a2123c63118bd076e15483250436473c46993891321000600081da833f00040cf423b80021c5a11cc001080508de00087c6846b0004a2d42338002485a116c0010dc108a6000927e83f700043e241f9800248c20f8c0010d61079600091f083bb4dd452741d196fe26847c08b9e839744b464d9136831f0f146af417f9fc233c2050c0a119b105ce3808d391f2503060bf92fe80e3174428a403b807605cc0609157137d00ee0b980c1156e14fc0e580710b4a07446028b85038a20340c78b1b0fa20a1c38f90890412210c01d958483a303044068071156e077429f81c5039605cc1f181d103ca271424a8b5a83cb16940f2849500f6099466341e593e6283c14383d52109074655b81cb01820744406807103ba0f8c29f81c502e6210c0f881e5214507c6060853f03a207144068843156e072c03881dd07c605cc333908f03cb0f545ad8287198d07760e880c103ba274c33380c1160a203429f81c5156e01ec0458e1883bb030424e8b05101a14fc0e28ab713a601ec2208e2117720206026808083a305cc55380c1101a2adc03885a5039614fc0e2908907c6429c1ea8b5b050e2f02038c1cb187207440b980c1156e14fc6678bd1037207145b28265050e01c484490810cce210c01d89ba83a32adc0f281cb8396142ca2741cb83960744a2741cb817a05cc32581cb06c60d7c71e41cb956e0794060880d0a7e07144a9817323920f8c2f8902d2112429c84e8373199e0f54663417381822adc325853f002a0714406817303ca072c05a895306aa37740b889bf072a199c179808b2b5a567c84441cb81821ddc17795d7193105ce344874f0396536a060c17324fa03042f580bf12a60d5494d41738c96220c0ee85e326c205cc8c341e58b6616945b241dd817e192ca5983610519013e904804e83970bcc572835506a60d2c8fd80be838f005416641a9847644520b3ce7d0cce3a020b2c4a10881050e03d85b307fe0eb43c041358bc604da091c65b0fee1cf49268a9681bf03cc2d140d5844e08b483c40b3a7d218cc39c409592d60b0c1149080812738e474085771d210246abc861f0b99023e0bd8ac6811b169c88d406f85fe01ba03fc62d0cee0a842fd823323121cec2a6924c80df03ec0c58a8f01a901b65a180fa8037342c899401189f2175c34a4001811a01bc00087f700360ff431c889100da376c008406d80da01bc00087f700360ff431d80b112de568c480406d80de) (ReplayFast.packedGroup 6 0x1da41ba8261085e0cd4a1f815300af032c2ed87d70fbe08b411a80650589013e15f8019009e16ac51f404f80320cd431e865b130e1fd48be8ae709ea0db456f402f811630fc01786a71ab900be02b802f0d4e0f7c6c3402f80ae01141fb86a71b2a17c402786a70c6618c4340802f0c221854970807f08e5015e03580450d4e015a035c62f0c6601ac31986310d0200bc02283f1070a013c34086151b2a103c23985f10c2201fe14d824b1225013e34086310c2218bc319861503b601140ee86a7009e015c207841d09ae28346c68d911ac210ac1f8839f197a17c434d81250402041c36687f080af055c1fa83ef1b09013e02786a703ba01140ed86810c621844319861507be015c2f8919f0d360eac26b8c3f1b0e4b140928d79076a07dc4f64057827e01fa027c6a7008a076c02786310d0618cc6bf83ef07f207446be8d81074626546b68057033d077631786330d4e28346c941db8c5e18cc61f84b31ab907460278d5907ea35ea0cfc0450c661a4c4ec413f87f20fd46c5407f9b0e0fdc6ca406b896a3632027c6310c5e17dc03585f5255a09bc027406ba5c2336c1f1404f8c5e18cc2fb82b2808b011455e821300d501160ee8045009e2adc0358939027d013e533806b014604fc022927d20721e1455d84ed156601ac00a84830a4a18fc0cf843500fe2a42022c04f008a2a82027ca350ad604fc0e88aa100d6028c00a9039064e0a64423804f281a110a0e8ca3503a2299c03580a3157606dc55a83711356062c488902b09222ae20e8c06b01462aec2d38a67036e01ac1b889ab0316244481686672049011651a806b01460dc42b5896d03b6074415f81d5129601120edc06b01462aec09f8685064a090455a8a67152206ac292863f23820a047f3873b076217542fd82771b3e10c402c846d1565074653e806b01462aec292863f027e074403580a312da272c1b8862f14ce076c50191cf15222acc55b9573065e0a8421a831c827f28d41068abb04ca2dfc0cf813f0111099651a806b0146067c09f8abb0b4e1024527420d814601aa0eecac103a301ac0518274833f067c53341af8a4a0cec153863f03aa169c37f82c70e921d342b287d508ee15f20cfc19f152201ac0518abb054228d4046c67d011a06dc417419f833e1384035862f03b9067e533806b01462aec51a89830fa21d147f68a9100d6028c55d89830fa21d140d982bd0b4e13848a88aa104ca1b6c09389aa82b7056c84c406b80d62aec55f801900d62afc10681d104f62aec13a8a4f157e02c44378a6715722a840cf8a910096184cab98fb2833f18dc09487f522fa1fdc39e80b1249a520c7f98043033e06bc315427b80d62d020e8c06b04ea0744146827b15810a36270803d0c66469a13dcab9157e074455a903d09ee0cac62686f283a32afc0358275157608340c681290fee1cf4058869703a108360838aba80d709ec0358a67157e04a43fb873d146a3fb4a52860d052a14bc55f8ac11522012c55b86eb157101ae5338a4f157e09ec09487f70e7a14bc0df85630356493454881bf04f614bc55f81290fee1cf42b181ab056e0a7414a820d064a012c035427b8a5e2afc14a8a7d051a0a4c9cd81ab05720dc4533829f07f645a43b3873b0e8a293c3a38801027209ec9288a3485730a3415c8c0102be2dfa15ccabf0a5e0a4c9cd81ab051a0a5453e863d07f62e1c40d85a10572057c09c8cc104f650e409b42b98b4228d44f7828e85270a3453e82b9052606ac9b581bf149d0a4e55f829302be300424c90ec85730a3414a8a7d157e299c1fd8ac110363fe452785d5027206fc09b428d85722afc14a828d14fa18f429785a10b6e28d432d87f70e7a52645378c0b183230540639419181e012c5fb42b9957e0a54146822314fa14bc15a89e514de302c60c84d122ee031c60742b58a5e158c0d58a0d21d90a3614a8a7d0a5e4e6c0d5828d169216842db8b87146a300460c8c152832505c5fb428da73606ac53e950f169216845c38a35051a3052149cbaf05d504e60af8292808f195c14a8139008e08be2f1941f03b316fc12f4139808e04e42f68e83272a076497095a683b301b409c41818cae0adc5c3874518c23d9a09cc1390bda1edc0238361051104e609c85ed0f6e011cad4821d051105ce00c8a70827300645388083003209d434982c10b42197c3fb8753008e2a6cad4820b26c64bfa09ac2af1695030e2f380c2825f296c5298b27149d03c600c8a86816f12d477d40478ca6194431a812f016e020c00c8135158e2a8c32e87f70fea1ffc39e87af0e8e1e843e18139052a31bc68d8d09284e45a402382b51a2213c48de93ad24ea03c421b87a7074e15d4a964139816e04d43298019052a308209ac653016e0064041812f007a194431a8619026a19d421a82950cba1fdc3fa88010f2e1ebc3a38769089e178c2e384010992130c0ac84ef0e4a0cac09c8a6f1a8a32044c08d2719a24bb48e590ed19863e2427d837503b2032c11781e4827345bc6168c7719920604499829f1cf2506a09ac295056a2b7a05bc03d0c9604e461282b902e6311c0df80b7026905ce3258b230ca6194457a8c3117e605cc60b42b98c962e243288af516460ae43e689830012311a15cca6f0f62192c61886190bc652742e38cdf18750a562f180090c1e0ac209cc29502720ac600481bf0269))))) (q (q (q (ReplayFast.packedGroup 6 0x2649e882e31ad63312100c2292466252420e8edc83ef201c1ef897f036e423c6b783b1029e11f423c81f7019a033c6738f4683ef18a41198239053e149c7f841e384c209ac1024143808a16cc1d883ad0fee03e440381b703c6050c03d84831bfa07dc50a41e387be01142d983b1075a1fdc07c80d1100e06dc4dc81e31bfa4094814866707de40aa0f1c0d103c601142d983b1075a1fdc07c89b903ef00540c541e3900e12dc2588459030a06263308667017a17dca6d81a1198903460db8807008a16cc84b8e2500f6078c85580d1205a12dc258840f14061c341c490af105a062450d40d1836e01142d981e32156201c712807b0a7e107477485dd09623d4c22388bf019e03447e48e432031078e40380450b6606dc1ef958083bb44ac89384bf203d076e05181c483ab0e744cf40f9825200a2017c02f01f105be017816e83a300bc35941cb805e1d6a0d0c02f0341070e0178536836700bc2c841a5805e32da0cfc02f2371067601781a4833700bcaa44197805e53d20c8c02f0ef10606017932882fb00bca304175805e06720b9c02f0c4905a654980f314c5056616782dc82af00bc3434139a486044c21f846c826b011426d81ca818f36bc1f1409f89d6003a014c045009e055c34980470cae14bc014815f037e04e42b0834905ee0d9c09a918f2242097489b40298052013c0ac85b702ea038c8c083e50cae055c02393a3001e06ac02286930b4224bc32c87fd0e3a1fdc39e87f91bf2189c0b9809f018e06440b48c4b17162fd40ea8207040a0fac11892051de105a68b48a8c818f013c0ab81752746003c022869302b216dc2d0892f0cb214bc063816882e749a45374169809e05d40ab93a3001e011434989e9158d00a602781590b6e05d40ab93a3001e011434985a1125e19643fa917d0fee1ebc3cb873d02e600a42ea8ac7272a10048b7816882eb013c74a815882e7011c0078029158e565c0b98b67177e06c4613415982b2013a0b9c04700522b1cacb83c082b32d1c9914157809e05642db81570a5e4e6c8c083e50abe195c912804505f612dc694415986fe013a0abc273009d04fe3dc822a81e3031c51b404f803203c40278a8681e301140b980f10032066c041813f0fee1cf44859427150d03c600c80451a2603c400c808315e503c60ab8019270603c43fa87a1001e2b5440a89b482af00640b9808328ea04fc3fb873d02ae1d8c412804b18a9055e21d84e901d637dc234413fa70625ca09ac045026a16a42d68a42826b16849b581ab008a2bd405885b5165e43b4590412f944223ac1f683f91cb1048e1f2918f0f1d043614f83350e7d032e25380448087495440087690fea45f43fb87532a123fcc35c948324d6010c0ac8267019610bc2e7406d876a0112031c8010ed21fdc3a9933d24d624fc9b64055805e4dd2007cadd00c626c40bd80551476028c56f800f0316011425385b300f6022c690405580aa018e0078aa680ab2b74571806d00c62a5c007807f15ca015409487f522fa2b7c0838a550c264efc5684063852a2b942978a6d021a4e6c02281ab094a0f843fb87f50e7a1e8415b860d2a1e2b84568806323bd043614a8ae5008a0f843ff8ac50dbe2b42036ca6d00da06ac571924d0e7a1d943a288010e7645f4180812900aa0ac457284ad267a145ca41406d854201b4926874510022b8c09480551d2600ec0c0406d95c60c1c29f803b225e3a4c01e8047008a2ecc57284a505d2200419786b9098a226467c876910fe0dd40bc817d04c2174c116403b9d262cec86d8840801f2b7401d8ae301062b9409a806d001e00ec57181290ffe1f0c0418ae5049a0cac94d81750952147a036c00f001a01b401d8ae301062b940868123179e2e844618b048247003c01d8ae301062b943c38ade821b2e140838c3680db003c006803b15c604a43fa87a101062b9431b80b10a5e01b40868a3b027e048c0d88bb924be04ba09fc03b15c6020c00781290ffe2b94614813f1839043601d8ae3008a12940418ae5001e02c4086943518664d62086c3c309da00ec57184a5001e01b409487f50f421fdc39e808315ca2a145708ffd0b62329a01dca6d001e0bcc0518cf70a1201140318a3b13622b7c03d81b71cbe489484a400f80762b8c007805580322b7a007c03b15c6003c041815f15ca00ec2978055282e0f0c5428e510592314202ac0550b422a0c5c38a55036228ea02ac2b51505003e017803b1876006461b815f170a2fac0ab8c1d14de020c57286730c7a067c0f1852f093619643fe87d50e3a1fdc3cb8045286a2c6c1a48c39032e50640ea8bfd0646514400781b301c606ac0e1926f040e0154118810d1ddd06ce1d88415089a17f42e3419f808a16d458d415781062b94a0b950f17fa30e4a0c8b1a827f1b7c022403b95a204fc572803b01462b7a09fcadd002a12c44d88a830de2505c54b41358d12018a092c1b3298d043625292550fea1d1c3fe87d50c6e0fac794857f0afa1a2c36b407f9a6201ae078804f857e00640278aaa801f14f4018821f055e04d400790fc809f0afc00c8a71009e507c2f1806b04ae011c50f80eb00fe043412f840f0c36073a03fc06b0ad608fa035c2bf00322bbc0278065ab52194498b838b0e9d013e15f801915e6013c15f806500323a345774065809e0cd431e865b06d2261c3fa88010e8e) (ReplayFast.packedGroup 6 0x2c8a023c00315b1010e0018b568077000c56640358b4a0112014c3bf02b9004621d800e8007000c00881bf000600440af8035008a16d4001837f0d26195c05b40038076195c001804f0ca608ba001c0290086000c5a28010800704a43fb873d0006010c0068cb50fea02c401d8d9d008e00441118035051a160c579888b15de2b2456a8a9b04ee3e3c0da85290a5603bc3dd81f0808701ac001805100be2aac09487f70e7a02c40238011044600d4001888b153649340d6804280bf000c579405180062bcc03580110c260cac19282a9043604a440087690fea45f4001803b1b3a255412685d5175a27fc1418375199202840c38156808f000c538801102be0044023802900a209540a74051802206fc537802900a2017c64e825317f5017e2ea813680a329dc023c295000629c2008c003002229c4023821726d5011e0088a6f008a129414a80470096003c4f48a76808f004414a8a6f14ee4cbc206800f008e0112008c03500220714028805f0362000c32b80fb12160af47a3874505f62004094405f8022000c52c40518022000c52c8011038a03e43fb873d0cae00ec2df826f000600d40d88fed212e0af4028941705fd014607587dd008a0f9465990a707aa32a2008c011006a06c414a802902521fdc39e82b70c1a014404e852f03821bac00784d11d2a10e2028c295002200d40d8802902521fdc39e82bd01d6014429786570096003c022839b0d2600f401a81b102521fdc39e82b705460a94300860b057a20043b487ff0f861ff43ea871d0f2e02c401d805f15622bdc44d8acf15da0a1c620837b01ea127c064904d041209a40bc83b304720facaaf857880bf00d40d8803d0d2604a43fb873d056e1834375811b15a5014657f802880230044041852f005204a400687f70e7a1ebc028939b09da0f0c99793a31ffa0744200800f0b3e130a028c011010600a409487ff008a297c52b8a510dbe294a008c0510076011414a802917661fdc3fa87af22fa1e8400883c32746078a008c657007a017c528803b17661ffc3e1800314be296c526885714ae1ab400880c9020e1ad419b83390451014601d828f006900ee028803b009d014629a84bd018600ec028800315cd014666d85e11762003c20080b10076000c19880451a66011e25289e8807714d489785b72a1a05b40999280806b00d414a8a45007601e451e939313d228f201dc003147e28b4023802902521fdc39e8a31249a06ac01d404780a228b451880470c6e07544634047808e2912028d393147900d60018a3e803333cc007400380c6006429f8051000625b409487f7016206aca0783b1013200d439e924d008a195c54c84a501a62c349128091095e389a069c00f003214fc028800328420634031896d02521fdc0d580990e7a493454c8045094a006402881290fee1cf492689e9153d026619282a90096086c87e939680070264001865701320bfc02287d90116034c8cf85f7096e04ba069c4b70316051474e8596812300f4022804700a2006409487f70f5e1e5c39e80630a7e195c2df8cdb0a6a1004206800f1d722b1c5678091036e03c204cc063064e1e2420f815681232b1c15b860d053a1324a218131272e0702001c04700a20064031800307ae233c048810706560cbc309805c81233dbc563400381f6195c17f800280bb05a44d3405181a629bc00c80b100c614fc32b809903b213ac206804b03c207bc66d81fb003e029c44980911d0a01142df8431281a017402884f3078a195c24b84af21ce2c5a0fdc4eb19160eda0ecc01901a60264031853f0cae053c3298b150bc607620a7c00f14de04a43fa87a122fa29dc083832b0c26053c29a86eb086e29aa0a7c14f0089078610c81e081a7018c537832701a6280c00781fb092e27a20fdc08314ed06361b086530511053e007814f19d62ffc1a38bfa829f30241a38aa4813304a43fa917d00c6026404d8505283e246447888f309a633aa083c1290fea45f4058895523ca3e942ea814e80c7041c29f86a3148e018c0c6801902521fdc39e924d149507de26b800e80ff2144007406380c601fc1948a0280c7041c03f8a4b020e011c52f8107148e006409487f70e7a041c150924d1186018c526407f8a7e01fc02581f703f6003c00c80b10a7e3b444e78045003204a433e8a5314be046e3fa87a122fa1fdc3d794a109fa046c13691e483f7291c0fbc01902521fdc3e580b10a7e17440fb86a30aad07de0228019016204a43fb851d134612ac0258019016204a43fb851d0fea1e843fe871d0a7e003c1248a6b14ca11fc1f581251459078e52f859f001e07448f2869504da1464529811b886e11fc8ef811b28c9074600791f51795054630f81d0829f1f4c007414d97aa29da0a1c0a31a89035e2438044802710dc473868d103204c43d78eb7002501e6025800e80e7050c02285b307620eb438d80d1100e06dc03c807303c607da03cc14f029a3f0a039c1b70a7e01142d983b1100e38641ef908f07de424c0a8841d1dba01e4039897f0286034406b8fc307323c347a3921508ca363c21283a52121035e0db88071c320f7c84783ef212601e44bf80d71e8e252436581fb085a07de2f8909882a306dc02288071c320f7c84783ef212601e4039807b12fe050c2d983d3079e07dc7e180d71e8e08040a6c15302a2053484a908b202a)) (q (ReplayFast.packedGroup 6 0x13d45084059a14a42a4102808b1c4501460b58870809f4714001404b8146000a014c003238a000c30d86690052008430f861b032a13b4273846e808f28f4573828115d100a6001861b002a062c0e3866d005201543f3845d05aa1eaa014c003001200546af861f09da063c053846f01d601642f885f7010a17241058017019606d454c8a6f154a34b41978a94802f000c00a818b137900361a1851a8007005c006800300520f0c07b400d82d2000c01486892a1e08f4058815d015a000c014800d06fe031c17f91348007013c02380f100a2002403580b10cea012c02f80030c5217443f691bf266e1e8c0dc807104520adc0e094a6809f0024027809100c601e419780828123003404880b30012013c028806b0162000c314804700f2020c07a84370c820a841ee831d1032150c2a08545281d02ce004804f00d6012c001862900c601e40418817008d01ae0048079000600a4276804b002202cc80680510ce601aa059c051001201e4041800d026602cc3208046816700a405981312a6e1d5c40f91d509de010a035d4e501e1018e006809080bf0514004805f0ce619d40b9813680bf017c00b804b00060144038806b036205740358cdb0802068ca5780c880bf005c0f8800303c6012c004862900be034c03180ef0ba21c9a00bc017140600a2059c029002213b40d181aa801b002400640a19cba44a41069132801b03e400680292a1e000c2e8902319b610040d1804b008e02c4425406789da00440d180b28087068c01d400d808600341ab8066801b00345be802880cf00a40068067108102760d8887880cf00a400680670abe37ea033c00d0c0e00a201dc01104550036137815d001a00ec0148b450012408c00185d1282e017c061806b013a06bc050403b801a00a45a2815d000614940a785510fa21d140e285bf02ba0f8c03390a702da06c48b48106801b00a45a281c5029e057400685bf04de228405690a6805303ec097803d005212cc5068d6700761634023415f854a08ea099c32f012100a6004802900061744078804f0106011c01d80430052000c33e867b00a20a8407a8079012213dc0af40f9808603c207bc1a30a5e027c07b8566805312bc506800901f200a48cf81bf026608042228348840302b40ae41bf83462f6c0d185f1272904ce058823d22b503e60df81330e422834257815d01f207bc056915c839338647e1811d1e8d006e662801a838744d481084bf2261064656b84fd11d105ce0d18cda82d7032c58e413b836e0822088d0271c3a04847e24029a30200a2074c1ad2009012611380a3009103561b2820101a901261ef82270b4208643268049002a256422c859b019b14d40b940498b42089c10c864d001219a4a548461081e0124059c1ab065a08aa024c2270b4208643268669100e103c1ef94db03161194a548009078a15ac0e4823d01d2390c117816b00920ef463882bf032200dc0b780cd027617e4141822d03c6267c45980b30222382c7048ebf1ba1044610094a2816702cc1008e0e80930864024822681d3089c10c85a10c9a19a41ef94db08ca52a41e2823105ea07242d081590322070c08880e88463089c10c83df039208bea3180be845b2b5454d8ae715e61b54555422b830e07da114c6290851089e1e1800303c603e2112c1ad0831086609483c304dd04a60948219006a290210cc0a3147d04a60f781e301462bba05bc011030e11a2058c129016213c405b404587fe011210bc3d1008908361f58044840b0fbc022407780ee0112100c3f1008907ee1fa804483e30fb4022407b80f601120f7c5ad0089078e2d9804483c30fa402241d987ee01120e9c4a1008907461f3804483830fcc02241b5892a01120d8c3d5008906b62468044829312ec0a441478976051a007c4d9001d06ae26e800e83471034007418d899e003a0c3c4e9001d05e6320874a8237049c08d414382860572017c02f0e31057e24282e482370184238402f84fa00ba06ac15f01aa3bdc1128f0081ab0354444404b8096046c01e83c32745012e08d804b000600f408d867d010603e402880450b6606dc457834082d3002403c41658aee41ca067c843211e3d1c7e19025212a10ac067847b046d0026004836102ca507c14441658ca6002208fd0490cce416204dc24f0089025e04b809b2842094206ec1bf13fd002606e800903de17c472240dd8012192c33582f500120de4004864b03de03741aa850b21d5037600a86670c9647243be811e80cb05d406e400980ca068c032800900860bdc0bc8004801301940ae80090bc607140a781650c32171c9dc826f0b7e429c83a8577216505960048065045d057e83c8ee1044e4212037ca6f131e2a62027d00d00de010e5a2804502be000c1938169097228340458157025e03ec6e3807b009e010c0b283b503560a447c2400380062bc20bcc00303a505b6001824680df000c0374169800626e2056c003015905760018af4829f000c55441378006153a097c00312c5005e00180168253000ca24411b8006511a083c00318f503e60018a4281eb000c57540f180062972077c00316d9034e0018b788193000c5ec40c380062f8a05bc0031a6d02c60018d4c8143000c5d2409d80062e62048c003155d020e0018a9c80f3000c57c406b80062f22031c00316c5017e0018b0a80a3000c53a404f8006) (ReplayFast.packedGroup 6 0x4e741f18011030e02c40d080651cb2522c002401f805e01e469980f915da05ec05084b1148a01ec00f8071039202ba00fd2d3003d01e605084b1005e01e409f80df024601ec0d884f700fa08f41f180b11cb101e605084b10006051c03c823d273a00440d091dd1d3d01e605084b1005e120c038807916be349c07a81ef00f605ec05880d5038501e60d881c909ee00ec0588b69277201e203ec08b1cbd01c60458e5f07c601ec89a81b116bd00be56b8d45020a3544512817b09ee2dbc03d801f01164b4c72f401f8116380a001c003264a465c9e895772912008c025800924ae4a9408a956b01c225b4002801f0be217dc6628a4502b601f4017807080fb51ec351401f8096000c08a896d003e008cab592a500123a2c522807d145e0cd4099407d804602b48904071813e003a017c19f148a448c88f8e55203a3dec82284f509fe09ac08d40038116008c050807d01aa012c001829702161194231880b03d60f94069802f000a02b40c281bf03e604f409a4003804603548b5899f0146028406a916b133e268c02580090046120c0f0871912ea07b4aac894b00e209649ce819d2b5606dc001407d89620282034c00500fa01a42bb90fe8143022c027815d01420f8c0ee80fd0c32139a050c04f014217dc0ae40a181fa051c30d816d0116079c52283e30142106c2078473227e03c40fb41e7a9f6252c74e41e1925a07aa0eec1dd1cb207ec89241dd83a2081472b41db85da0b9c154818e805b00c401680211a9e087c2e441d7838a267c01981d680b3012c0e2800900be00cc02c41d79d4620c410281d11c3907262788c34811f0b442ac808e8187013c061406b96ba05ec06f4007800e01aa067c00704b5000e06780028313062400141c7800e223a03ac00700e9070e690800282cf059c00141a98352000a06dc00701b502ae00380aa8383084c00141bf800e55d20d7c3190005067e00389da833b001c4e4419b9fd2000a0cbc4a3000506560038b24831f001ca77418b906a000a0c2c0071165060e00382e08303001c43e417d800e55920bac0072ac105ce003956282db464c001416b800e4f920b4d4a90005058e003938082bb19c40014155800e0ca20a7c669000505363318002828f193c0014145800e2ab209fc007167d04de0038aa28267001c519412f800e2aaa094c00706d5048e0038cd0823f001c0c14119800e27da08bc0071351044600389f4820f001c5894105800e335a07fc007167903f6336800281f3001c66c40f7800e2cca048c549012103d669984f51a4d03c627e84f516b903be00382f481bf001c55240d5800e062a022c1d300da0112064c00714c9031e58c8b5f03722c0a059c1d301962b1a057c0070006061c008804b0192119c05b8a4507be02c4405818b2ac202cc06380ae8193001c0c595610162032400c810b233e034e001848301361684333811f1a42083482340c98006001c05895610316120c0088187148a0f7c057864d00ca031e2dd8049029a40b2057c0af00923844063905c815f02bc00140c780f625da057c11f0b4202bc4bb40c389da048a059c0b3142e06b451140b3836a032c69640b1900e013400c40af80f6348204cc1c70005009e04c896d004d028e4db8004812b012c5af402f87c6006e847908d041a386200ac23d133e017c283400b83c6259a003c003050a2d14001802f002a006c33382f300160f7c2cd813f000e02f411740078006006c00a800b05e6199c01783df0b3604fc332845902fa001c05f402f968a000c00d82f3005e02f40f680078006002c07f80bd016a005400d88070cce199423084590092505c97b8095033a0e1c00381ff1455025665281751b9100be001801b05e6005408b800b100e199c332846108ca11641e181c50092060497b819b0712114a00dc00b083a2d1400d8023a9b6000a00dc00300160054403804908c2116405181c5004619842fb915100360e54017819f198a025200dc003002a002c2309151100e119422c8d2b030a06840ce81630035008e0e286a3212d002e045800301620064004823d002a002c33385bb004634ac05185f709da40e40e78185038a5474057816303da33140614023800600540058667072e02cc0018023002a002c333839701620064004823d014617dcaa79415027245ac019805f2129008e00180150016199c2dd85f7072a4a9438c80228167076c00140b1800600540588d2b0016118c22d801d052e199ca0b9039017e17dc8f682210fc6062404ac095145502c6001800b0b760a5c058925703d6008e00180150cce028c2fb8397038a33144cf86a3004502c600180150016199c00e85f7020a553c05f400b8116000c00a895901621864325864d0cca002c0598685030e118c2b08391071e08f40e281f50187267c0e48f7f023213d458e40b3815a04d2058c003002a19ac50183890d0a256419180b309b6026c1be8387064e0dc400480a30bf2071435180b1133e232cab8827f02fa079c21f801108b600840a3823d00be480c0aa8f511dce42bc06a81d6816302c473240b3a4ae522423640b1822207640f08e1e815b04a4001406380c60772054c17b014f03cc06f80a88123151c79c408f832e03f202fc05f29ee288a02fc4fd00bd020e2dd800280f301ec72c40719caa422c0fe90fa80d72a8c04789ac80c70d3c10681c280bf))) (q (q (ReplayFast.packedGroup 6 0x388a016c039018d00060138025005e15ac2ea80010096022c01981c51c4200b407290a2805b00bc2b585d50aee06c4106907321425034121841d210e3b944e84001804e009400085d50116012c0e2802f00f638842b580e5012600e2000c5d5004a022c013802f0b4215ac03980e50002024c03c807d0aee0cac0168e34800301dc039802700960714012808b006200bc2d080870bae176431f8001008600dc01180690aee08347e990d902420474020808f1ec501a60e290a321ba01ac0c18f5f024247dc1bb82350d8d000603085d5004e012c0e28025005e021c2eb85d90ad61a24195868b0002428c8ad8183067207e43898f5f21ba50342e5870f269500061958061005e15ac2ea8577036200b487285f7232242f40009036805b00b4a068069010a172c9a586850c3e33d40078b0280e701cc013804b038a0094017856b15fa22845888b370372428c0d88b3480e7009c02581c5004a00bc2eb85d90ad61a2418088a100e60cbc0c180a1214501ce2b588a1011600bc2d0807d00f601ca03ec0791cd615dc01b8e3480e715ac450804b038a022c01785a100c201dc0218037004605ac0398165214501ce2ea807304f2058c03e81a7029605fc20980c507b501ce044857700e648dc87c4089a17a48dc85b4043805e15ac8a4909b0bee15dc88490d3246e503487b40278ad60f8c2ea85d90bae021c0128027011a022c044802f0b42028c03d80431cfa15dc71a8037012a39aa021c0df019601ec025822314de010c0db8ad4811f008404740a38baa009401385d90bae021c0468a38812b0cbc06f408d81160224111802f0ad606c40da83e30126018403d8077012a023486e4095805e168401b8243229201cc19e81e4811b0c04111802f0b421a2473d90f9042a17dc03981e502960cf40949148804f17542b585d90bae00940448027036200bc04583e30126018403d8077044606d401785a10d1217dc03981e50206140c03581df22b5009e2ea80250112009c025809501be30b4654807b00aa138427680b31a4e02a468440278baa0094044802f0b4215ac05185c7097a4dbc9dc8bfb004e023465084ed041e00a2046c06d0119028e2ea8025011200bc2d0861f0146172c10d80278a4a009c59a8bfb011a043c65080eb25f9028e310861f011200bc20085c5004e028c5fd939700aa04c40c684ed01661eb460d402780960ec403685e9004e3282051c02f0b42023405184ed08d201540758ce91669028e5d685a119422d3c192807b075a037438d82830275023602580f319d2009c59a4089809602244d382a9272e015410d80a3026213b42e58a070bde10040c68a1300da1eb2044c9a3133e012c01780890b92172c30f8523011a284c14083b100da17a4503408d936a1004150862d011a05e40d140898112082c4d1804b01be0eec9d8408993460a844cf804b005e18fc2b5867303620f8c0608119036e022409b8111035a280c12090a28183082c4d1832f2762030448a8a1c81470aa430993970436015419581310b961384a6c818c812706c40da8e7c80eb384c2bb8e1e808733ec9d8951901ce0a2c0bb8192804b007c2b585d50bf2009401b940d00c605442e44025831617542b580e50bf2007c0458043028e053c818868b004a4a44258818518fa012404d4043803e1754045856b01ca07bc0c5804301263a3c01b868b1cdd010e0f785d50ad6039403d80430baa17e402581c5006601d413880a28087007c344818b0baa15ac0728147029e2eb450090310962017c02140ad809607141018156814741d42bb90a6814306c406f408980da00d429280d70866180c33e8eb0810f0afc00f407d84f2063a001c159000501e60b3800280e706a4001407182de000a035c1af000501a6187800280c70b5c001403785a6000a018c14d000500be932800280470b540014021800613b42ef8156803f03bc001401b9bfa40ac0fd9026801f003c07d803d01aa012c00f822301b61a8c00d401f844607143518f2c8037035411181c51ac63cb40ca85d111ad0056025812e801f033c0e084cd0096003c0ea82870446242c04385a713061f443b4871f19d9003e0ea80090096233c48586730b4e0d4436d80890a4a0ce471d885d0489000e0048023000500160b98ad28007000c0a380a1096200840028459001e02d405e81a1077a0f1401b8bd31239003e00f8003000a02842588459028e022c29f846100ca00540ab85dd023e45ac207800e802b268c039899e801f000c0cd85f1022600ac2e580bf042a08740aa400581420f8c04584b1001e390c0ef807f00c600142088138800b000c04580a107c6003c0ef8e43096201fc031919701a600bc0cd801f0a7e051c05e81a108220014032801503120602007c003001e4e748ee8196801f000c0458147005e06cc15480a107c6066c258801f0a7e006c0c38019001e019406a810101a606240c2401b805e0084001819b0bee17c405083e3011612c400f8147057e006c0d081db01a61fcc0c881c900be01a4035401b8006051c0d982a9055a14fc05080bd1a5605240698a0309da018c0328413003600c44cd895b05cd00c629f81c7092500be01080030c3e02140e540218006066c2f88147004200c41558d3d281a367a00fc04b005e007c5098a27143a06c427b899f00e20f8c89a4071814212c40018147047a) (ReplayFast.packedGroup 5 0xaa4015835928f64a8400c8109015602dc006803300c605c402580590d46112c0cc81848067000400f8359017a0aa401882f103820502015c02f09da11a421f80b7001200340008113023e1eac11e801d80aa016200cc00d005e00ac05a8113003a047c3d5882a801b00bc040400180120002001c02f08ca012448240018006007c0a38019047a0004537808b001a0354276860709b60094014816900ca00cc81690670392482a019c19501a20612014c23d013600140e4916122b2083474740258116012404d802503290036000801f028e0064576814f000603ac232845b01da1cec3d0802901aa0032014c01f028e00640a7846309b50036045809b028e053c2418005001a0724320809d037d0066000802f09da006423383b1153229bc0258083008d006600f81470c46069401784ed0116000402585f702ae05544d980970051000e0c38011000600bc01b8019014a06aa00cc187002200bc80740038022007c045800115da00e40c5807f1c86006406f80ff0006044403d8c2a800703fc0f180330246000c68c401980fe04c454c832f00de03ac00c40398022061c9708039007500de0c38011005e27ec01b80b68067078c0f78142801b051c00180cc8003007c06a800d0066010c020808b00020b7c069400189c600140ba82250baa00049a181be808703540068033047a138c017848308ca201c23084db083a0124021800502ea13c438882251e1e3a3c8b080e904da10b440280610379010e11e81c320ce13d402f807b1489010620792e10802120c04580d3295e001201cd2e108e500ce006802f031602c40c3800d005e035401d92e1006617d402580ad081e034c057817d01b606540c281e3017100ce01d92e100fe02c4008800d005e035400c846501b2034c9318185119601c42fc40198076103c00c400d81aa007c0a384ed029e083c2fb8033001a004405b846713f6098c01bd03500fd003611e800d006e291403d8e0d1d1205ec0e480de806f138c27a851b1d1241843df812700f605ec39e80f70ec6041a006c23d09c6269c4d1899f00be3a2488c81fd001900ce06581ad135d009e0db8bbd066a008467e81b708921cec086933f085e1d1c0a9826100ad00960f18184804300040128031005e0262000c0250b4215ac2ea80270002012c04581c501ca00844cf89a3006600dc03a8e1f039a06c40e882070e360eb45094037838a07ec102909f0bee3a8ca06840f0b9500862ea856b004e0004072804b038a06d40168037025604b40fd82051e9a427c814802105a100de01280270002012c0da802d0baa15ac07281c5011600bc03a803700c6386c438868b2322)) (q (ReplayFast.packedGroup 4 0x6ec10b92a302be1a3a007c4550f2e1142005ca2d0016012c538400b801e00040f181c10192268c03d801100162e0461180171305002e00889a300f603240368a4703c6002c00bc971024900460e08a73003e0324008832b065e184c5314011800200840f193f710361e0c4d1807b008a29a2007c00914ed00360008ace800b00040078946800700040078a5080030704000800d009a201c0e7400187c600640088009047a03540008e43002e0014024906700be000c05d401987c60044004823d01aa000400b8005081e0124833905f097e404a002c011001208f40258001000a06fc0ca81c9036200d48b040178012012c00880d5000200a404d81bf006a0652008c00900cd003606a80010c36053c22b801102d2002404584db009600940144001800200bc061400181aa0074000801f0552003401780190046018c72191af25120c84a3d805b00a602ac07185f103ae005c0da8005005a006a00cc02b003a0a5c00c80090a1e00c430f843f08be357c9318053006e17dc000800d005e13b4025804f00aa01642f88051010a005a018c001005e00642768467081e02fc2f88d548057007414b8001003e0aa4018802f017a0d64178804f03d10076006802f09da000405b802b00660584721803f0f560072019c0d5005e13b42378001003e) (q (ReplayFast.packedGroup 3 0x3457b8027151100360018a40800f000401e8003159601b400584cd01f603540df83b91e76074c4cf400583820514001c00500060052002c001000a012c004800b00062b9c5648af3106e2b52002c04b136a000e0008005146e00040028137001a008431f800b036e3f9c0018001152626b402a809f158e001c059821080070014001400d800a002400640058016005c0048fb50002008431f800b002e03cc00881b7022e00147f3805d007a3dbc02a809f002626ba00bc00b0022169c292806d021d0046000803d0016267c0048a45010e03cc010863f0a4a00d403681d3123e1e6c3ca87cf0faa45f42a985790af6) (ReplayFast.packedGroup 2 0x12c000800715ce00f40018aef01060354002800b1592002448589b501f606540538f3d03b2003a004c48303a6013c51240078002001400181c1159601b40038483005e0354000803d00062b2c00584cd01f606fc30280911e79001e0048007028e000c006800a800f053c2d08006801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30281 : (runProg 6 (evenMask 217) (s30281,get4 s30281 0) p30281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h76 h78 h84 h90 h102 h104 h107 h117 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30281 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,Z7275,(R u1 Z4 1)⟩,⟨Z986,(R (R Z4844 u76 76) u100 100),Z986,Z986⟩,⟨Z1871,(R (R Z5340 u90 90) u100 100),Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6782,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z164,(R (R Z4091 u14 14) u78 78),(R Z7512 u28 28),Z164⟩,⟨(R u71 Z1175 71),(R (R (R Z4957 u14 14) u78 78) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,(R Z5488 u112 112),Z2212,Z2212⟩,⟨(R u126 Z3205 126),Z6867,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4279 u90 90) u107 107),(R Z7693 u28 28),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1447,(R (R Z5061 u84 84) u100 100),Z1447,Z1447⟩,⟨Z2418,(R Z5700 u100 100),Z2418,Z2418⟩,⟨Z3447,Z6985,Z3447,Z3447⟩⟩,⟨⟨(R Z780 u14 14),(R Z4649 u112 112),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1637,(R Z5198 u90 90),Z1637,Z1637⟩,⟨Z2642,Z6526,Z2642,Z2642⟩,⟨Z3653,Z7145,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3895 u76 76),(R Z7355 u28 28),(R u65 Z22 65)⟩,⟨Z1070,(R (R Z4887 u76 76) u112 112),Z1070,Z1070⟩,⟨(R u102 Z1968 102),(R Z5376 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2962 121),Z6802,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4124 u84 84),Z7542,(R Z268 u14 14)⟩,⟨(R u57 Z1242 57),(R (R (R Z4979 u14 14) u78 78) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2257,(R Z5542 u107 107),Z2257,Z2257⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6891 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z551,(R Z4335 u107 107),(R Z7739 u28 28),Z551⟩,⟨(R Z1499 u125 125),(R (R Z5083 u84 84) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5790 u107 107),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3517,Z7049,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4734 u14 14) u76 76) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1678 1),Z5227,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2666,Z6718,Z2666,Z2666⟩,⟨Z3716,Z7173,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4018 u76 76),Z7440,(R u1 Z40 1)⟩,⟨Z1107,(R (R (R Z4916 u14 14) u78 78) u84 84),Z1107,Z1107⟩,⟨(R u121 Z2126 121),(R (R Z5401 u90 90) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),Z6820,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4159 u84 84),(R Z7588 u28 28),(R u7 Z335 7)⟩,⟨Z1355,(R (R (R Z5001 u14 14) u78 78) u100 100),Z1355,Z1355⟩,⟨Z2313,(R Z5597 u100 100),Z2313,Z2313⟩,⟨Z3352,Z6913,Z3352,Z3352⟩⟩,⟨⟨(R Z646 u78 78),Z4404,(R Z7764 u28 28),(R Z646 u78 78)⟩,⟨Z1578,(R Z5126 u84 84),Z1578,Z1578⟩,⟨Z2561,Z5831,Z2561,Z2561⟩,⟨Z3568,Z7082,Z3568,Z3568⟩⟩,⟨⟨Z909,(R (R Z4754 u76 76) u84 84),Z909,Z909⟩,⟨Z1746,(R Z5277 u107 107),Z1746,Z1746⟩,⟨(R u117 Z2757 117),Z6739,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3760,Z7204,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4060 u14 14) u78 78) u90 90),Z7483,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2173,(R Z5444 u100 100),Z2173,Z2173⟩,⟨Z3105,(R Z6846 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z427 65),Z4215,Z7616,(R u65 Z427 65)⟩,⟨Z1381,(R (R Z5031 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2348,(R Z5666 u100 100),Z2348,Z2348⟩,⟨Z3390,Z6952,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z733 71),Z4567,Z7830,(R u71 Z733 71)⟩,⟨Z1597,(R (R Z5160 u84 84) u107 107),Z1597,Z1597⟩,⟨(R Z2607 u118 118),Z6086,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3613,Z7101,Z3613,Z3613⟩⟩,⟨⟨Z943,(R (R (R Z4792 u76 76) u90 90) u112 112),Z943,Z943⟩,⟨(R (R Z1814 u100 100) u103 103),Z5302,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6757,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3824,Z7244,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3874,Z7288,(R u1 Z9 1)⟩,⟨(R Z996 u28 28),(R (R Z4861 u76 76) u112 112),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u102 Z1902 102),(R Z5347 u90 90),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2945 57),Z6786,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z4096 u14 14) u78 78) u112 112),Z7520,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1194,(R (R Z4961 u14 14) u78 78),Z1194,Z1194⟩,⟨Z2245,Z5494,Z2245,Z2245⟩,⟨Z3211,Z6878,Z3211,Z3211⟩⟩,⟨⟨Z514,(R (R Z4286 u90 90) u112 112),Z7701,Z514⟩,⟨(R Z1471 u30 30),(R Z5068 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z5755 u107 107),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,⟨Z3471,Z7018,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z4656 u112 112),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z1644,(R Z5206 u90 90),Z1644,Z1644⟩,⟨Z2647,Z6621,Z2647,Z2647⟩,⟨Z3661,Z7151,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3975 u14 14) u76 76) u78 78),Z7404,(R u65 Z27 65)⟩,⟨Z1082,(R Z4897 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6807,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4130 u84 84),Z7561,(R (R Z294 u72 72) u78 78)⟩,⟨(R u121 Z1274 121),(R (R (R Z4984 u14 14) u78 78) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2261,(R Z5553 u107 107),Z2261,Z2261⟩,⟨Z3320,Z6895,Z3320,Z3320⟩⟩,⟨⟨Z559,Z4364,(R Z7744 u28 28),Z559⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5089 u84 84),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u57 Z2521 57),(R (R Z5797 u107 107) u112 112),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3525,Z7057,Z3525,Z3525⟩⟩,⟨⟨Z859,(R (R (R Z4738 u14 14) u76 76) u78 78),Z859,Z859⟩,⟨(R u65 Z1695 65),(R Z5235 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,Z6722,Z2674,Z2674⟩,⟨Z3724,Z7188,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4032 u76 76),(R Z7446 u28 28),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z4922 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2145,(R Z5407 u90 90),Z2145,Z2145⟩,⟨(R u57 Z3034 57),(R Z6829 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4167 u84 84),(R Z7593 u28 28),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R (R Z5015 u14 14) u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2320,(R Z5619 u107 107),Z2320,Z2320⟩,⟨Z3359,Z6919,Z3359,Z3359⟩⟩,⟨⟨Z651,(R Z4422 u100 100),Z7778,Z651⟩,⟨Z1582,(R (R Z5133 u84 84) u100 100),Z1582,Z1582⟩,⟨Z2573,(R Z5842 u112 112),Z2573,Z2573⟩,⟨Z3574,Z7086,Z3574,Z3574⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4763 u76 76) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1758,(R Z5283 u107 107),Z1758,Z1758⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6745,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3775,Z7213,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4068 u14 14) u78 78),Z7488,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,(R Z5453 u100 100),Z2185,Z2185⟩,⟨(R Z3118 u128 128),Z6850,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z436,Z4236,Z7629,Z436⟩,⟨Z1389,(R (R (R Z5037 u14 14) u78 78) u112 112),Z1389,Z1389⟩,⟨(R u126 Z2380 126),(R (R Z5672 u100 100) u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3420,Z6957,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4594 u107 107) u112 112),Z7851,(R u71 Z742 71)⟩,⟨Z1602,(R (R Z5172 u84 84) u112 112),Z1602,Z1602⟩,⟨(R Z2612 u118 118),Z6202,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3619,Z7107,Z3619,Z3619⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4814 u76 76) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1821,(R (R Z5318 u90 90) u107 107),Z1821,Z1821⟩,⟨(R u120 Z2858 120),Z6762,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3835,(R Z7250 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,Z7298,(R u1 Z14 1)⟩,⟨(R Z1049 u53 53),(R (R (R Z4869 u76 76) u107 107) u112 112),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u121 Z2949 121),Z6791,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4103 u14 14) u78 78),(R Z7525 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z4967 u14 14) u78 78) u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2249,(R Z5512 u107 107),Z2249,Z2249⟩,⟨(R Z3234 u64 64),Z6883,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z531,(R Z4294 u90 90),Z7714,Z531⟩,⟨Z1478,(R (R Z5074 u84 84) u90 90),Z1478,Z1478⟩,⟨(R (R Z2453 u103 103) u107 107),Z5762,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3500,Z7037,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),Z4688,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1655 u128 128),(R Z5213 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2657,Z6658,Z2657,Z2657⟩,⟨Z3668,Z7156,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3990 u76 76),Z7412,(R u65 Z31 65)⟩,⟨Z1092,(R (R (R Z4907 u14 14) u78 78) u84 84),Z1092,Z1092⟩,⟨Z2083,(R (R Z5388 u90 90) u107 107),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6811,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4138 u84 84),Z7565,(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),(R (R Z4990 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R Z5571 u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3325,Z6900,Z3325,Z3325⟩⟩,⟨⟨Z599,Z4383,(R Z7748 u28 28),Z599⟩,⟨Z1558,(R Z5101 u84 84),Z1558,Z1558⟩,⟨(R u121 Z2541 121),(R Z5805 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z7071,Z3534,Z3534⟩⟩,⟨⟨Z875,(R (R (R Z4743 u14 14) u76 76) u78 78),Z875,Z875⟩,⟨Z1712,(R (R Z5249 u100 100) u107 107),Z1712,Z1712⟩,⟨Z2681,Z6728,Z2681,Z2681⟩,⟨Z3737,Z7193,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4050 u14 14) u78 78) u84 84),Z7461,(R u65 Z65 65)⟩,⟨(R Z1125 u118 118),(R (R Z4927 u14 14) u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2160,Z5423,Z2160,Z2160⟩,⟨(R u121 Z3055 121),Z6836,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4182 u84 84),Z7598,(R u1 Z392 1)⟩,⟨Z1370,(R (R (R Z5021 u14 14) u78 78) u107 107),Z1370,Z1370⟩,⟨Z2332,(R Z5632 u112 112),Z2332,Z2332⟩,⟨Z3376,Z6926,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z713 7),Z4450,Z7801,(R u7 Z713 7)⟩,⟨Z1586,(R (R Z5150 u84 84) u112 112),Z1586,Z1586⟩,⟨Z2582,Z5856,Z2582,Z2582⟩,⟨Z3589,Z7092,Z3589,Z3589⟩⟩,⟨⟨Z919,(R (R Z4775 u76 76) u107 107),Z919,Z919⟩,⟨Z1768,Z5287,Z1768,Z1768⟩,⟨(R u62 Z2790 62),Z6749,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3783,Z7219,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4074 u14 14) u78 78) u100 100),Z7494,Z141⟩,⟨(R u71 Z1161 71),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,Z5471,Z2194,Z2194⟩,⟨(R Z3123 u128 128),Z6856,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z454,(R Z4260 u90 90),Z7636,Z454⟩,⟨Z1393,(R (R Z5045 u14 14) u78 78),Z1393,Z1393⟩,⟨Z2402,(R (R Z5680 u100 100) u112 112),Z2402,Z2402⟩,⟨Z3427,Z6964,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R Z4602 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R Z5181 u84 84),Z1606,Z1606⟩,⟨Z2620,Z6366,Z2620,Z2620⟩,⟨Z3637,Z7121,Z3637,Z3637⟩⟩,⟨⟨Z971,(R Z4828 u76 76),Z971,Z971⟩,⟨Z1828,(R Z5322 u90 90),Z1828,Z1828⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6767,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3841,Z7257,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z7318,(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),(R (R Z4876 u76 76) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1959 102),(R (R Z5362 u90 90) u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2955 121),(R Z6796 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4116 u14 14) u78 78),(R Z7530 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z4972 u14 14) u78 78) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2253,(R Z5524 u100 100),Z2253,Z2253⟩,⟨Z3257,Z6887,Z3257,Z3257⟩⟩,⟨⟨(R Z545 u107 107),(R Z4312 u90 90),Z7727,(R Z545 u107 107)⟩,⟨(R Z1495 u125 125),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2467,(R Z5773 u112 112),Z2467,Z2467⟩,⟨Z3506,(R Z7043 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),Z4704,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5220,Z1659,Z1659⟩,⟨Z2662,Z6714,Z2662,Z2662⟩,⟨Z3710,Z7167,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4011 u76 76),Z7420,(R u1 Z36 1)⟩,⟨(R Z1101 u30 30),(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2100 57),(R Z5392 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3020 57),Z6816,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4151 u84 84),(R Z7578 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R (R Z4995 u14 14) u78 78) u100 100) u112 112),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z5588 u100 100),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3337,Z6905,Z3337,Z3337⟩⟩,⟨⟨Z625,(R Z4393 u112 112),(R Z7753 u28 28),Z625⟩,⟨Z1563,(R Z5114 u84 84),Z1563,Z1563⟩,⟨(R u121 Z2548 121),(R Z5817 u112 112),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z7076,Z3550,Z3550⟩⟩,⟨⟨Z882,(R (R (R Z4749 u14 14) u76 76) u78 78),Z882,Z882⟩,⟨(R Z1735 u38 38),Z5269,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2694,Z6734,Z2694,Z2694⟩,⟨Z3754,Z7199,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4055 u14 14) u78 78),Z7470,(R u65 Z69 65)⟩,⟨Z1129,(R (R Z4931 u14 14) u78 78),Z1129,Z1129⟩,⟨Z2164,(R Z5431 u100 100),Z2164,Z2164⟩,⟨(R Z3092 u64 64),(R Z6841 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4191 u90 90),Z7608,(R u65 Z418 65)⟩,⟨Z1376,(R (R (R Z5027 u14 14) u78 78) u107 107),Z1376,Z1376⟩,⟨(R Z2344 u125 125),Z5642,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,Z6942,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4486 u100 100) u112 112),Z7815,(R u7 Z720 7)⟩,⟨Z1591,(R Z5156 u84 84),Z1591,Z1591⟩,⟨Z2589,Z5986,Z2589,Z2589⟩,⟨Z3608,Z7096,Z3608,Z3608⟩⟩,⟨⟨Z935,(R Z4782 u76 76),Z935,Z935⟩,⟨Z1788,(R Z5296 u112 112),Z1788,Z1788⟩,⟨Z2843,Z6753,Z2843,Z2843⟩,⟨Z3816,Z7227,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4084 u14 14) u78 78),Z7505,Z160⟩,⟨(R u71 Z1169 71),(R (R Z4952 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,(R Z5476 u107 107),Z2204,Z2204⟩,⟨(R u62 Z3181 62),Z6861,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4274 u90 90),Z7669,(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5056 u14 14) u78 78),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2409,(R (R Z5692 u100 100) u112 112),Z2409,Z2409⟩,⟨Z3441,Z6976,Z3441,Z3441⟩⟩,⟨⟨Z768,(R Z4619 u107 107),Z768,Z768⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5192 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2634,Z6434,Z2634,Z2634⟩,⟨Z3645,Z7127,Z3645,Z3645⟩⟩,⟨⟨Z977,(R (R Z4839 u76 76) u100 100),Z977,Z977⟩,⟨Z1838,(R Z5330 u90 90),Z1838,Z1838⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6773,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3860,Z7268,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,Z7276,(R u1 Z5 1)⟩,⟨Z989,(R (R Z4847 u76 76) u100 100),Z989,Z989⟩,⟨(R Z1893 u38 38),(R (R Z5343 u90 90) u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2942 57),(R Z6783 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z165,(R (R Z4092 u14 14) u78 78),Z7514,Z165⟩,⟨Z1182,(R (R Z4958 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2242,(R Z5489 u112 112),Z2242,Z2242⟩,⟨(R u126 Z3206 126),Z6868,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z500,(R (R Z4280 u90 90) u107 107),(R Z7694 u28 28),Z500⟩,⟨Z1461,(R (R Z5064 u84 84) u107 107),Z1461,Z1461⟩,⟨Z2420,(R Z5707 u100 100),Z2420,Z2420⟩,⟨Z3449,Z6990,Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),(R Z4650 u112 112),(R (R (R Z805 u72 72) u76 76) u78 78),(R (R (R Z805 u72 72) u76 76) u78 78)⟩,⟨Z1638,(R (R Z5199 u90 90) u107 107),Z1638,Z1638⟩,⟨Z2643,(R Z6554 u28 28),Z2643,Z2643⟩,⟨Z3654,Z7146,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3898 u14 14) u78 78),Z7367,(R u65 Z23 65)⟩,⟨Z1076,(R (R Z4888 u76 76) u112 112),Z1076,Z1076⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5377 u90 90),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2963 121),Z6803,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4126 u84 84) u90 90),Z7548,(R (R Z269 u14 14) u38 38)⟩,⟨(R u57 Z1244 57),(R (R Z4981 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2258,Z5543,Z2258,Z2258⟩,⟨Z3317,Z6892,Z3317,Z3317⟩⟩,⟨⟨Z553,(R Z4342 u112 112),(R Z7740 u28 28),Z553⟩,⟨(R u126 Z1530 126),(R (R Z5086 u84 84) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2507,(R Z5791 u107 107),Z2507,Z2507⟩,⟨Z3519,Z7051,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),(R Z5228 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z6719,Z2668,Z2668⟩,⟨Z3718,Z7179,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4022 u76 76) u112 112),Z7442,(R u1 Z41 1)⟩,⟨Z1108,(R (R (R Z4919 u14 14) u78 78) u84 84),Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R (R Z5402 u90 90) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z6822,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4162 u84 84) u112 112),(R Z7589 u28 28),(R u7 Z336 7)⟩,⟨Z1358,(R (R (R Z5012 u14 14) u78 78) u107 107),Z1358,Z1358⟩,⟨Z2316,(R Z5610 u112 112),Z2316,Z2316⟩,⟨Z3353,Z6915,Z3353,Z3353⟩⟩,⟨⟨(R Z647 u78 78),Z4416,(R Z7765 u28 28),(R Z647 u78 78)⟩,⟨Z1579,(R (R Z5128 u84 84) u100 100),Z1579,Z1579⟩,⟨Z2566,Z5837,Z2566,Z2566⟩,⟨Z3569,Z7083,Z3569,Z3569⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4756 u76 76) u84 84) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1755 102),(R (R Z5278 u107 107) u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u117 Z2761 117),Z6741,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3762,(R Z7205 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4063 u14 14) u78 78),Z7484,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,(R (R Z5447 u100 100) u112 112),Z2175,Z2175⟩,⟨Z3106,(R Z6847 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z428 65),(R Z4219 u107 107),Z7619,(R u65 Z428 65)⟩,⟨Z1384,(R (R Z5034 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u62 Z2351 62),(R Z5667 u100 100),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,Z6953,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z736 71),Z4570,Z7831,(R u71 Z736 71)⟩,⟨Z1598,(R (R Z5163 u84 84) u107 107),Z1598,Z1598⟩,⟨(R Z2608 u118 118),Z6115,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3614,Z7103,Z3614,Z3614⟩⟩,⟨⟨Z956,(R (R Z4793 u76 76) u90 90),Z956,Z956⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5312,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6758,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z3825,Z7245,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,Z7289,(R u1 Z11 1)⟩,⟨Z1023,(R Z4862 u76 76),Z1023,Z1023⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z5353 u90 90) u100 100),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u57 Z2946 57),Z6787,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z4097 u14 14) u78 78),(R Z7522 u28 28),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1199,(R (R Z4964 u14 14) u78 78),Z1199,Z1199⟩,⟨Z2246,Z5498,Z2246,Z2246⟩,⟨Z3231,Z6879,Z3231,Z3231⟩⟩,⟨⟨Z515,(R Z4290 u90 90),Z7705,Z515⟩,⟨(R Z1472 u30 30),(R Z5071 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z5756 u107 107),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3472,Z7026,Z3472,Z3472⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R Z4668 u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨Z1646,(R Z5207 u90 90),Z1646,Z1646⟩,⟨Z2649,Z6622,Z2649,Z2649⟩,⟨Z3663,Z7152,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3976 u14 14) u76 76) u78 78),Z7407,(R u65 Z28 65)⟩,⟨Z1083,(R (R (R Z4904 u14 14) u78 78) u84 84),Z1083,Z1083⟩,⟨(R u7 Z1995 7),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4131 u84 84),Z7562,(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R (R Z4985 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2262,(R Z5554 u107 107),Z2262,Z2262⟩,⟨Z3321,Z6897,Z3321,Z3321⟩⟩,⟨⟨Z561,Z4367,(R Z7745 u28 28),Z561⟩,⟨Z1553,(R (R Z5090 u84 84) u100 100),Z1553,Z1553⟩,⟨(R u57 Z2522 57),(R (R Z5800 u107 107) u112 112),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3528,Z7062,Z3528,Z3528⟩⟩,⟨⟨Z864,(R (R (R (R Z4739 u14 14) u76 76) u78 78) u100 100),Z864,Z864⟩,⟨(R u65 Z1698 65),Z5241,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2675,Z6724,Z2675,Z2675⟩,⟨Z3725,Z7189,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4042 u76 76),(R Z7449 u28 28),(R u65 Z62 65)⟩,⟨Z1116,(R (R Z4923 u14 14) u78 78),Z1116,Z1116⟩,⟨Z2151,(R Z5411 u90 90),Z2151,Z2151⟩,⟨(R u121 Z3045 121),Z6831,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4168 u84 84),(R Z7594 u28 28),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R (R Z5016 u14 14) u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2321,(R Z5624 u107 107),Z2321,Z2321⟩,⟨Z3372,Z6920,Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4434 u107 107),Z7780,Z705⟩,⟨Z1583,(R (R Z5136 u84 84) u100 100),Z1583,Z1583⟩,⟨Z2576,(R Z5846 u112 112),Z2576,Z2576⟩,⟨Z3575,Z7087,Z3575,Z3575⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4768 u76 76) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1762 u100 100),(R Z5284 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6746,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3776,Z7214,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4070 u14 14) u78 78),Z7490,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z4943 u14 14) u78 78) u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,(R Z5464 u107 107),Z2186,Z2186⟩,⟨(R Z3119 u128 128),Z6852,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z440,Z4246,Z7630,Z440⟩,⟨Z1390,(R (R (R Z5040 u14 14) u78 78) u112 112),Z1390,Z1390⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3422,Z6958,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4596 u107 107) u112 112),Z7852,(R u71 Z745 71)⟩,⟨Z1603,(R (R Z5173 u84 84) u112 112),Z1603,Z1603⟩,⟨Z2613,Z6322,Z2613,Z2613⟩,⟨Z3620,Z7110,Z3620,Z3620⟩⟩,⟨⟨(R Z967 u84 84),(R Z4818 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1822,(R Z5319 u90 90),Z1822,Z1822⟩,⟨(R u120 Z2860 120),Z6763,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3837,(R Z7253 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,Z7305,(R u1 Z15 1)⟩,⟨Z1051,(R (R Z4870 u76 76) u107 107),Z1051,Z1051⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5357 u90 90) u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z2951 121),Z6793,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4113 u14 14) u78 78),(R Z7527 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u56 56),(R (R Z4969 u14 14) u78 78),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2250,(R Z5514 u112 112),Z2250,Z2250⟩,⟨Z3254,Z6884,Z3254,Z3254⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4296 u90 90),Z7715,(R (R Z541 u76 76) u107 107)⟩,⟨Z1481,(R (R Z5075 u84 84) u90 90),Z1481,Z1481⟩,⟨Z2455,Z5766,Z2455,Z2455⟩,⟨Z3501,Z7038,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),Z4691,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1656 u128 128),(R Z5215 u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2658,Z6690,Z2658,Z2658⟩,⟨Z3670,Z7157,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3995 u76 76),(R Z7413 u28 28),(R u65 Z32 65)⟩,⟨Z1095,(R (R (R Z4908 u14 14) u78 78) u84 84),Z1095,Z1095⟩,⟨(R u57 Z2086 57),(R (R Z5389 u90 90) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6812,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4140 u84 84),Z7566,(R u7 Z317 7)⟩,⟨(R Z1282 u90 90),(R (R (R Z4992 u14 14) u78 78) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z5572,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3326,Z6902,Z3326,Z3326⟩⟩,⟨⟨(R Z620 u14 14),Z4384,(R Z7750 u28 28),(R Z620 u14 14)⟩,⟨Z1559,(R Z5102 u84 84),Z1559,Z1559⟩,⟨(R u121 Z2542 121),(R Z5806 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,(R Z7072 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z877,(R (R (R (R Z4744 u14 14) u76 76) u78 78) u112 112),Z877,Z877⟩,⟨Z1714,(R Z5250 u100 100),Z1714,Z1714⟩,⟨Z2682,Z6731,Z2682,Z2682⟩,⟨Z3738,Z7194,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4051 u14 14) u78 78) u84 84),Z7464,(R u65 Z66 65)⟩,⟨(R Z1126 u118 118),(R (R (R Z4928 u14 14) u78 78) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2161,(R Z5424 u112 112),Z2161,Z2161⟩,⟨(R u121 Z3057 121),Z6837,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4184 u84 84),Z7601,(R u1 Z396 1)⟩,⟨Z1372,(R (R (R (R Z5022 u14 14) u78 78) u107 107) u112 112),Z1372,Z1372⟩,⟨Z2334,(R Z5636 u112 112),Z2334,Z2334⟩,⟨Z3378,Z6931,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),Z4452,Z7812,(R u7 Z714 7)⟩,⟨Z1588,(R Z5151 u84 84),Z1588,Z1588⟩,⟨Z2584,Z5868,Z2584,Z2584⟩,⟨Z3591,Z7093,Z3591,Z3591⟩⟩,⟨⟨Z922,(R Z4776 u76 76),Z922,Z922⟩,⟨Z1770,Z5291,Z1770,Z1770⟩,⟨(R (R (R Z2795 u38 38) u53 53) u56 56),Z6750,(R (R (R Z2795 u38 38) u53 53) u56 56),(R (R (R Z2795 u38 38) u53 53) u56 56)⟩,⟨Z3784,Z7223,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z157,(R (R (R Z4075 u14 14) u78 78) u100 100),Z7497,Z157⟩,⟨(R u71 Z1163 71),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,Z5472,Z2196,Z2196⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6857,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z456,(R Z4264 u90 90),Z7641,Z456⟩,⟨Z1427,(R (R Z5046 u14 14) u78 78),Z1427,Z1427⟩,⟨Z2403,(R Z5686 u100 100),Z2403,Z2403⟩,⟨Z3428,Z6965,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),(R Z4604 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,(R Z5182 u84 84),Z1614,Z1614⟩,⟨Z2623,Z6390,Z2623,Z2623⟩,⟨Z3641,Z7122,Z3641,Z3641⟩⟩,⟨⟨Z973,(R Z4830 u76 76),Z973,Z973⟩,⟨Z1832,(R Z5325 u90 90),Z1832,Z1832⟩,⟨(R u120 Z2911 120),Z6768,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3854,Z7262,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R Z7322 u28 28),(R u65 Z19 65)⟩,⟨(R u117 Z1058 117),(R Z4882 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5373 u90 90) u107 107),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u121 Z2956 121),Z6797,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4117 u14 14) u78 78),Z7535,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z4973 u14 14) u78 78),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2254,(R (R Z5525 u100 100) u112 112),Z2254,Z2254⟩,⟨(R (R Z3258 u125 125) u128 128),Z6888,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z547,Z4315,Z7729,Z547⟩,⟨(R Z1496 u125 125),(R (R Z5080 u84 84) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5774,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3509,Z7045,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z845 65),Z4708,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5221,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z6715,Z2663,Z2663⟩,⟨Z3712,Z7168,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4012 u76 76),Z7421,(R u1 Z37 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z4913 u14 14) u78 78) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2115 121),(R Z5395 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z6817,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4154 u84 84) u107 107),Z7581,(R u71 Z328 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z4996 u14 14) u78 78) u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2295,(R (R Z5591 u100 100) u112 112),Z2295,Z2295⟩,⟨Z3339,Z6906,Z3339,Z3339⟩⟩,⟨⟨Z637,(R Z4395 u112 112),(R Z7755 u28 28),Z637⟩,⟨Z1566,(R (R Z5115 u84 84) u100 100),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5818 u112 112),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,Z7078,Z3563,Z3563⟩⟩,⟨⟨Z884,(R (R (R Z4750 u14 14) u76 76) u78 78),Z884,Z884⟩,⟨Z1736,Z5272,Z1736,Z1736⟩,⟨(R u120 Z2697 120),Z6735,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3756,Z7200,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4056 u14 14) u78 78),Z7471,(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R (R Z4932 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,(R Z5434 u107 107),Z2166,Z2166⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6842 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4195,Z7610,(R u65 Z421 65)⟩,⟨Z1377,(R (R (R Z5028 u14 14) u78 78) u107 107),Z1377,Z1377⟩,⟨(R Z2345 u125 125),Z5646,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,Z6947,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z722 7),(R Z4494 u100 100),Z7827,(R u7 Z722 7)⟩,⟨Z1592,(R (R Z5157 u84 84) u107 107),Z1592,Z1592⟩,⟨Z2590,(R Z5990 u28 28),Z2590,Z2590⟩,⟨Z3610,(R Z7097 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z938,(R (R (R Z4787 u76 76) u90 90) u100 100),Z938,Z938⟩,⟨Z1790,(R Z5297 u112 112),Z1790,Z1790⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6754 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3817,Z7230,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4087 u14 14) u78 78) u107 107),Z7506,Z161⟩,⟨(R u71 Z1171 71),(R (R Z4953 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R Z5479 u107 107),Z2207,Z2207⟩,⟨(R u62 Z3188 62),Z6863,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4275 u90 90),(R Z7688 u28 28),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5058 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2412,(R Z5693 u100 100),Z2412,Z2412⟩,⟨Z3443,Z6978,Z3443,Z3443⟩⟩,⟨⟨Z777,(R Z4620 u107 107),Z777,Z777⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5193 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2635,Z6502,Z2635,Z2635⟩,⟨Z3647,(R Z7128 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z980,(R (R (R Z4840 u76 76) u100 100) u107 107),Z980,Z980⟩,⟨(R Z1839 u40 40),(R (R Z5331 u90 90) u107 107),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z2938 57),Z6776,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3861,Z7270,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,Z7279,(R u1 Z6 1)⟩,⟨(R Z992 u28 28),(R (R Z4848 u76 76) u100 100),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5344 u90 90),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z2943 57),Z6784,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z166,(R (R (R Z4094 u14 14) u78 78) u112 112),Z7515,Z166⟩,⟨Z1187,(R (R (R Z4959 u14 14) u78 78) u112 112),Z1187,Z1187⟩,⟨Z2243,(R Z5492 u112 112),Z2243,Z2243⟩,⟨(R u126 Z3209 126),Z6870,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z503,(R Z4282 u90 90),(R Z7695 u28 28),Z503⟩,⟨(R Z1469 u30 30),(R Z5065 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2427,(R Z5753 u107 107),Z2427,Z2427⟩,⟨Z3469,(R Z6999 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R Z4651 u112 112),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112)⟩,⟨Z1640,(R Z5200 u90 90),Z1640,Z1640⟩,⟨Z2645,Z6602,Z2645,Z2645⟩,⟨Z3656,Z7148,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3947 u112 112),(R Z7401 u28 28),(R u65 Z25 65)⟩,⟨Z1077,(R Z4889 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z5380 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6804,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z4127 u84 84) u90 90),Z7549,(R (R Z272 u14 14) u38 38)⟩,⟨(R u57 Z1245 57),(R (R (R Z4982 u14 14) u78 78) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,(R Z5544 u112 112),Z2259,Z2259⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩,⟨⟨Z555,Z4347,(R Z7741 u28 28),Z555⟩,⟨(R u126 Z1535 126),(R (R Z5087 u84 84) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),(R Z5794 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,Z7052,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4736 u14 14) u76 76) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z5233,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z6720,Z2669,Z2669⟩,⟨Z3719,Z7180,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4026 u76 76),(R Z7444 u28 28),(R u1 Z42 1)⟩,⟨Z1110,(R (R (R Z4920 u14 14) u78 78) u84 84),Z1110,Z1110⟩,⟨(R Z2131 u107 107),(R Z5403 u90 90),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3032 57),Z6823,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4163 u84 84) u112 112),(R Z7590 u28 28),(R u7 Z337 7)⟩,⟨(R Z1362 u28 28),(R (R Z5013 u14 14) u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2318,Z5615,Z2318,Z2318⟩,⟨Z3355,Z6916,Z3355,Z3355⟩⟩,⟨⟨(R Z649 u78 78),Z4419,Z7769,(R Z649 u78 78)⟩,⟨Z1580,(R (R (R Z5131 u84 84) u100 100) u112 112),Z1580,Z1580⟩,⟨Z2567,(R Z5838 u112 112),Z2567,Z2567⟩,⟨Z3570,Z7084,Z3570,Z3570⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4760 u76 76) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1756 102),(R Z5279 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u117 Z2764 117),Z6742,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3763,Z7207,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4064 u14 14) u78 78),Z7485,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,(R Z5448 u100 100),Z2177,Z2177⟩,⟨Z3107,Z6848,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z430 65),Z4223,Z7627,(R u65 Z430 65)⟩,⟨Z1385,(R (R Z5035 u14 14) u78 78),Z1385,Z1385⟩,⟨(R u62 Z2354 62),(R Z5670 u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,Z6955,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z739 71),Z4587,Z7838,(R u71 Z739 71)⟩,⟨Z1600,(R Z5167 u84 84),Z1600,Z1600⟩,⟨Z2610,Z6138,Z2610,Z2610⟩,⟨Z3615,Z7105,Z3615,Z3615⟩⟩,⟨⟨Z958,(R (R Z4797 u76 76) u90 90),Z958,Z958⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5315 u90 90) u100 100),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6760,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,⟨Z3830,Z7246,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,Z7290,(R u1 Z12 1)⟩,⟨Z1044,(R Z4866 u76 76),Z1044,Z1044⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u57 Z2947 57),Z6789,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z194,(R (R Z4099 u14 14) u78 78),(R Z7523 u28 28),Z194⟩,⟨Z1203,(R (R Z4965 u14 14) u78 78),Z1203,Z1203⟩,⟨Z2247,Z5502,Z2247,Z2247⟩,⟨(R Z3232 u64 64),Z6880,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z518,(R Z4291 u90 90),Z7708,Z518⟩,⟨Z1475,(R Z5072 u84 84),Z1475,Z1475⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z5759 u107 107),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3489,Z7032,Z3489,Z3489⟩⟩,⟨⟨Z811,(R Z4671 u112 112),Z811,Z811⟩,⟨Z1649,Z5208,Z1649,Z1649⟩,⟨Z2652,Z6638,Z2652,Z2652⟩,⟨Z3665,Z7154,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3978 u76 76) u84 84),Z7409,(R u65 Z29 65)⟩,⟨Z1088,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6809,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4135 u84 84),Z7563,(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),(R (R Z4986 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2264,(R Z5558 u107 107),Z2264,Z2264⟩,⟨Z3322,Z6898,Z3322,Z3322⟩⟩,⟨⟨Z564,Z4372,(R Z7746 u28 28),Z564⟩,⟨Z1554,(R Z5096 u84 84),Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R (R Z5801 u107 107) u112 112),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7068,Z3530,Z3530⟩⟩,⟨⟨Z866,(R (R (R Z4741 u14 14) u76 76) u78 78),Z866,Z866⟩,⟨(R u65 Z1700 65),Z5246,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2676,Z6725,Z2676,Z2676⟩,⟨Z3733,Z7191,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4046 u76 76),(R Z7450 u28 28),(R u65 Z63 65)⟩,⟨Z1119,(R (R Z4924 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2157,(R Z5419 u100 100),Z2157,Z2157⟩,⟨(R u121 Z3046 121),Z6832,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R Z4170 u84 84),(R Z7595 u28 28),Z387⟩,⟨(R Z1366 u28 28),(R (R Z5019 u14 14) u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2325,Z5626,Z2325,Z2325⟩,⟨Z3373,(R Z6922 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),Z4446,Z7792,(R u7 Z707 7)⟩,⟨Z1584,(R (R Z5137 u84 84) u100 100),Z1584,Z1584⟩,⟨Z2579,(R Z5852 u112 112),Z2579,Z2579⟩,⟨Z3577,Z7088,Z3577,Z3577⟩⟩,⟨⟨Z917,(R Z4769 u76 76),Z917,Z917⟩,⟨Z1765,(R Z5285 u112 112),Z1765,Z1765⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6747,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3778,Z7216,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4071 u14 14) u78 78),(R Z7491 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,(R Z5466 u112 112),Z2187,Z2187⟩,⟨(R Z3120 u128 128),Z6853,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z443,(R Z4255 u90 90),Z7631,Z443⟩,⟨Z1391,(R (R (R Z5041 u14 14) u78 78) u112 112),Z1391,Z1391⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z5675 u100 100) u107 107),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3424,(R Z6961 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),(R Z4598 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1604,(R (R Z5176 u84 84) u112 112),Z1604,Z1604⟩,⟨Z2617,Z6358,Z2617,Z2617⟩,⟨Z3633,Z7112,Z3633,Z3633⟩⟩,⟨⟨(R Z968 u84 84),(R Z4820 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1826,(R (R Z5320 u90 90) u112 112),Z1826,Z1826⟩,⟨(R u117 Z2862 117),Z6765,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3839,(R Z7254 u28 28),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R Z7310 u28 28),(R u1 Z16 1)⟩,⟨(R u117 Z1053 117),(R (R Z4874 u76 76) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1955 102),(R (R Z5358 u90 90) u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2952 121),Z6794,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4114 u14 14) u78 78),(R Z7528 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1212 120),(R (R (R Z4970 u14 14) u78 78) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2251,Z5516,Z2251,Z2251⟩,⟨Z3255,Z6885,Z3255,Z3255⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4308 u90 90),Z7716,(R (R Z543 u76 76) u107 107)⟩,⟨Z1487,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1487,Z1487⟩,⟨Z2458,(R Z5769 u112 112),Z2458,Z2458⟩,⟨Z3503,Z7040,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z827 1),Z4692,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1657 u128 128),Z5216,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2660,Z6694,Z2660,Z2660⟩,⟨Z3707,Z7161,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3998 u76 76),Z7416,(R u65 Z33 65)⟩,⟨(R Z1097 u30 30),(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2089 57),(R (R Z5390 u90 90) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6814,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4142 u84 84) u100 100),(R Z7568 u28 28),(R u71 Z324 71)⟩,⟨Z1296,(R (R (R (R Z4993 u14 14) u78 78) u100 100) u107 107),Z1296,Z1296⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5576,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3327,Z6903,Z3327,Z3327⟩⟩,⟨⟨(R Z621 u14 14),(R Z4387 u107 107),(R Z7751 u28 28),(R Z621 u14 14)⟩,⟨Z1560,(R (R Z5106 u84 84) u107 107),Z1560,Z1560⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5810 u107 107),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3546,Z7073,Z3546,Z3546⟩⟩,⟨⟨Z878,(R (R (R Z4745 u14 14) u76 76) u78 78),Z878,Z878⟩,⟨Z1726,(R Z5253 u100 100),Z1726,Z1726⟩,⟨Z2686,Z6732,Z2686,Z2686⟩,⟨Z3741,Z7195,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4052 u14 14) u78 78) u84 84),Z7466,(R u65 Z67 65)⟩,⟨(R Z1127 u118 118),(R (R Z4929 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2162,Z5425,Z2162,Z2162⟩,⟨(R u121 Z3059 121),(R Z6839 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4187 u84 84),Z7603,(R u1 Z398 1)⟩,⟨Z1373,(R (R (R Z5023 u14 14) u78 78) u107 107),Z1373,Z1373⟩,⟨Z2336,(R Z5637 u112 112),Z2336,Z2336⟩,⟨Z3380,Z6939,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z716 7),Z4464,Z7813,(R u7 Z716 7)⟩,⟨Z1589,(R Z5152 u84 84),Z1589,Z1589⟩,⟨Z2585,Z5939,Z2585,Z2585⟩,⟨Z3593,Z7094,Z3593,Z3593⟩⟩,⟨⟨Z926,(R Z4778 u76 76),Z926,Z926⟩,⟨Z1773,(R Z5292 u112 112),Z1773,Z1773⟩,⟨Z2825,Z6751,Z2825,Z2825⟩,⟨Z3789,Z7224,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4076 u14 14) u78 78) u100 100),Z7499,Z158⟩,⟨(R u71 Z1165 71),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,(R (R Z5474 u107 107) u112 112),Z2198,Z2198⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6859,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z460,(R (R Z4267 u90 90) u100 100),(R Z7650 u28 28),Z460⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5049 u14 14) u78 78),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2404,(R (R Z5687 u100 100) u112 112),Z2404,Z2404⟩,⟨Z3430,(R Z6972 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z758,(R Z4614 u107 107),Z758,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5185 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z6398,Z2629,Z2629⟩,⟨Z3642,Z7124,Z3642,Z3642⟩⟩,⟨⟨Z974,(R (R Z4831 u76 76) u112 112),Z974,Z974⟩,⟨Z1833,(R Z5326 u90 90),Z1833,Z1833⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6769 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3858,Z7265,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R Z7353 u28 28),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R (R Z4883 u76 76) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5374 u90 90),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u121 Z2957 121),Z6798,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4119 u14 14) u78 78),Z7537,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R (R Z4977 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2255,(R Z5530 u100 100),Z2255,Z2255⟩,⟨(R (R Z3259 u125 125) u128 128),Z6889,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z548,Z4316,(R Z7737 u28 28),Z548⟩,⟨(R Z1497 u125 125),(R (R (R Z5081 u84 84) u90 90) u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2477 u64 64),Z5777,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3512,Z7046,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z847 65),Z4732,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z5222,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2664,Z6716,Z2664,Z2664⟩,⟨Z3713,Z7170,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4014 u76 76) u107 107),Z7427,(R u1 Z38 1)⟩,⟨Z1103,(R (R (R (R Z4914 u14 14) u78 78) u84 84) u112 112),Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R Z5396 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6818,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4155 u84 84) u107 107),Z7584,(R u71 Z330 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z4997 u14 14) u78 78) u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2304,(R Z5592 u100 100),Z2304,Z2304⟩,⟨Z3341,(R Z6907 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z641,Z4399,(R Z7757 u28 28),Z641⟩,⟨Z1569,(R (R Z5120 u84 84) u112 112),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5821 u112 112),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3564,Z7080,Z3564,Z3564⟩⟩,⟨⟨Z888,(R (R Z4751 u76 76) u84 84),Z888,Z888⟩,⟨(R u102 Z1743 102),Z5275,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 Z2703 120),Z6737,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3758,Z7202,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4058 u14 14) u78 78) u90 90),Z7472,(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R (R Z4935 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2169,(R Z5436 u112 112),Z2169,Z2169⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6844 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4199,Z7614,(R u65 Z422 65)⟩,⟨Z1378,(R (R (R Z5029 u14 14) u78 78) u112 112),Z1378,Z1378⟩,⟨(R Z2346 u125 125),(R (R Z5663 u100 100) u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,(R Z6949 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z723 7),(R Z4511 u100 100),Z7828,(R u7 Z723 7)⟩,⟨Z1594,(R (R (R Z5158 u84 84) u107 107) u112 112),Z1594,Z1594⟩,⟨Z2596,Z6014,Z2596,Z2596⟩,⟨Z3611,Z7099,Z3611,Z3611⟩⟩,⟨⟨Z940,(R (R Z4789 u76 76) u90 90),Z940,Z940⟩,⟨Z1791,Z5298,Z1791,Z1791⟩,⟨(R (R Z2849 u53 53) u56 56),Z6755,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,⟨Z3818,Z7240,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4088 u14 14) u78 78) u107 107),Z7508,Z162⟩,⟨(R u71 Z1172 71),(R (R (R Z4954 u14 14) u78 78) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2209,(R Z5480 u107 107),Z2209,Z2209⟩,⟨(R u62 Z3191 62),Z6865,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4276 u90 90),(R Z7689 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5059 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2413,(R Z5696 u100 100),Z2413,Z2413⟩,⟨Z3445,Z6980,Z3445,Z3445⟩⟩,⟨⟨Z778,Z4627,Z778,Z778⟩,⟨Z1633,(R Z5195 u90 90),Z1633,Z1633⟩,⟨Z2637,Z6506,Z2637,Z2637⟩,⟨Z3649,(R Z7133 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z982,(R (R (R Z4842 u76 76) u100 100) u112 112),Z982,Z982⟩,⟨Z1842,(R Z5332 u90 90),Z1842,Z1842⟩,⟨(R u57 Z2939 57),Z6779,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3862,Z7271,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,Z7287,(R u1 Z7 1)⟩,⟨(R Z994 u28 28),(R (R Z4859 u76 76) u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1897 u53 53),(R Z5346 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2944 57),Z6785,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4095 u14 14) u78 78) u112 112),Z7518,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1193,(R (R Z4960 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2244,(R Z5493 u112 112),Z2244,Z2244⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6871,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z512,(R Z4283 u90 90),(R Z7696 u28 28),Z512⟩,⟨(R Z1470 u30 30),(R (R Z5066 u84 84) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2443,(R (R Z5754 u107 107) u112 112),Z2443,Z2443⟩,⟨Z3470,Z7016,Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),(R Z4654 u112 112),(R (R (R Z808 u72 72) u78 78) u112 112),(R (R (R Z808 u72 72) u78 78) u112 112)⟩,⟨Z1643,(R (R Z5201 u90 90) u112 112),Z1643,Z1643⟩,⟨Z2646,Z6614,Z2646,Z2646⟩,⟨Z3658,Z7150,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3974 u14 14) u76 76) u78 78),Z7403,(R u65 Z26 65)⟩,⟨Z1079,(R Z4893 u76 76),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z5381 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6806,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4128 u84 84) u90 90),Z7550,(R u102 Z292 102)⟩,⟨(R u57 Z1248 57),(R (R Z4983 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2260,(R Z5551 u107 107),Z2260,Z2260⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩,⟨⟨Z557,Z4352,(R Z7742 u28 28),Z557⟩,⟨(R u126 Z1541 126),(R Z5088 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2516 57),(R (R Z5796 u107 107) u112 112),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3524,Z7055,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4737 u14 14) u76 76) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),Z5234,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2670,(R Z6721 u28 28),Z2670,Z2670⟩,⟨Z3722,Z7185,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4030 u76 76),(R Z7445 u28 28),(R u1 Z43 1)⟩,⟨Z1113,(R (R (R Z4921 u14 14) u78 78) u90 90),Z1113,Z1113⟩,⟨Z2136,(R Z5406 u90 90),Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z6826,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4166 u84 84),(R Z7591 u28 28),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5014 u14 14) u78 78) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2319,(R Z5617 u107 107),Z2319,Z2319⟩,⟨Z3357,Z6918,Z3357,Z3357⟩⟩,⟨⟨(R Z650 u78 78),Z4420,Z7772,(R Z650 u78 78)⟩,⟨Z1581,(R (R Z5132 u84 84) u100 100),Z1581,Z1581⟩,⟨Z2572,(R Z5841 u112 112),Z2572,Z2572⟩,⟨Z3572,(R Z7085 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4762 u76 76) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1757 102),(R Z5280 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6744,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3764,Z7211,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4067 u14 14) u78 78),Z7486,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,(R Z5452 u100 100),Z2183,Z2183⟩,⟨Z3117,Z6849,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z431 65),Z4232,Z7628,(R u65 Z431 65)⟩,⟨Z1388,(R (R (R Z5036 u14 14) u78 78) u112 112),Z1388,Z1388⟩,⟨(R u62 Z2360 62),(R Z5671 u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3417,Z6956,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z740 71),(R Z4592 u107 107),Z7849,(R u71 Z740 71)⟩,⟨Z1601,(R Z5171 u84 84),Z1601,Z1601⟩,⟨(R Z2611 u118 118),Z6155,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3616,Z7106,Z3616,Z3616⟩⟩,⟨⟨(R Z964 u84 84),(R Z4807 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1820,(R Z5317 u90 90),Z1820,Z1820⟩,⟨(R u120 Z2856 120),Z6761,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3833,(R Z7249 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,Z7294,(R u1 Z13 1)⟩,⟨(R Z1046 u53 53),(R (R Z4868 u76 76) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5355 u90 90) u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u57 Z2948 57),Z6790,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4100 u14 14) u78 78),(R Z7524 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u56 56),(R (R Z4966 u14 14) u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2248,(R Z5509 u100 100),Z2248,Z2248⟩,⟨(R Z3233 u64 64),Z6881,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z519,(R Z4292 u90 90),Z7710,Z519⟩,⟨Z1476,(R (R Z5073 u84 84) u90 90),Z1476,Z1476⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),(R Z5761 u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,⟨Z3498,Z7034,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1654 u128 128),Z5209,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2655,Z6645,Z2655,Z2655⟩,⟨Z3666,Z7155,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3986 u76 76) u90 90),Z7410,(R u65 Z30 65)⟩,⟨Z1089,(R (R (R Z4906 u14 14) u78 78) u84 84),Z1089,Z1089⟩,⟨(R u7 Z1997 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6810,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4136 u84 84),Z7564,(R u7 Z306 7)⟩,⟨(R u121 Z1279 121),(R (R Z4989 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z5565,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3324,Z6899,Z3324,Z3324⟩⟩,⟨⟨(R Z572 u28 28),(R Z4376 u100 100),(R Z7747 u28 28),(R Z572 u28 28)⟩,⟨Z1557,(R Z5097 u84 84),Z1557,Z1557⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5802 u107 107),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,Z7069,Z3531,Z3531⟩⟩,⟨⟨Z873,(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107),Z873,Z873⟩,⟨(R u65 Z1701 65),(R Z5248 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,Z6727,Z2680,Z2680⟩,⟨Z3735,(R Z7192 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4049 u14 14) u78 78) u84 84),(R Z7451 u28 28),(R u65 Z64 65)⟩,⟨(R Z1124 u118 118),(R (R (R Z4925 u14 14) u78 78) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2159,(R Z5422 u107 107),Z2159,Z2159⟩,⟨(R u121 Z3048 121),Z6835,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4172 u84 84),(R Z7596 u28 28),(R u1 Z389 1)⟩,⟨Z1369,(R (R Z5020 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2330,Z5627,Z2330,Z2330⟩,⟨Z3375,Z6925,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),Z4448,Z7799,(R u7 Z710 7)⟩,⟨Z1585,(R (R Z5148 u84 84) u107 107),Z1585,Z1585⟩,⟨Z2581,Z5855,Z2581,Z2581⟩,⟨Z3579,Z7091,Z3579,Z3579⟩⟩,⟨⟨Z918,(R (R Z4772 u76 76) u100 100),Z918,Z918⟩,⟨Z1767,Z5286,Z1767,Z1767⟩,⟨(R (R u117 Z2771 117) u125 125),Z6748,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3780,(R Z7217 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4073 u14 14) u78 78) u100 100),Z7493,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z4945 u14 14) u78 78) u90 90) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2188,Z5467,Z2188,Z2188⟩,⟨Z3121,Z6854,Z3121,Z3121⟩⟩,⟨⟨Z450,(R Z4259 u90 90),(R Z7633 u28 28),Z450⟩,⟨Z1392,(R (R Z5042 u14 14) u78 78),Z1392,Z1392⟩,⟨Z2401,(R (R Z5678 u100 100) u107 107),Z2401,Z2401⟩,⟨Z3425,Z6963,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),(R Z4599 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1605,(R Z5178 u84 84),Z1605,Z1605⟩,⟨Z2619,(R Z6363 u28 28),Z2619,Z2619⟩,⟨Z3635,Z7120,Z3635,Z3635⟩⟩,⟨⟨Z969,(R Z4821 u76 76),Z969,Z969⟩,⟨Z1827,(R Z5321 u90 90),Z1827,Z1827⟩,⟨(R u117 Z2866 117),Z6766,(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3840,(R Z7255 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,Z7314,(R u1 Z17 1)⟩,⟨Z1054,(R (R Z4875 u76 76) u107 107),Z1054,Z1054⟩,⟨(R u102 Z1957 102),(R (R Z5361 u90 90) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2953 121),Z6795,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4115 u14 14) u78 78),(R Z7529 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1217 120),(R (R Z4971 u14 14) u78 78),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2252,(R Z5522 u100 100),Z2252,Z2252⟩,⟨Z3256,Z6886,Z3256,Z3256⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4311 u90 90),Z7719,(R (R Z544 u76 76) u107 107)⟩,⟨Z1490,(R (R Z5078 u84 84) u90 90),Z1490,Z1490⟩,⟨Z2461,(R Z5772 u112 112),Z2461,Z2461⟩,⟨Z3505,Z7041,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z4702,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1658 u128 128),Z5217,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2661,Z6713,Z2661,Z2661⟩,⟨Z3708,Z7162,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4002 u76 76) u100 100),Z7419,(R u65 Z34 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z4911 u14 14) u78 78) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2095 57),(R Z5391 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),Z6815,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4150 u84 84),Z7574,(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z4994 u14 14) u78 78) u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z5580,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3333,Z6904,Z3333,Z3333⟩⟩,⟨⟨(R Z623 u14 14),Z4391,(R Z7752 u28 28),(R Z623 u14 14)⟩,⟨Z1562,(R Z5109 u84 84),Z1562,Z1562⟩,⟨(R u121 Z2547 121),(R Z5816 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,Z7075,Z3547,Z3547⟩⟩,⟨⟨Z879,(R (R (R Z4746 u14 14) u76 76) u78 78),Z879,Z879⟩,⟨(R Z1734 u38 38),(R Z5268 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 Z2693 120),Z6733,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3752,Z7198,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4053 u14 14) u78 78),Z7468,(R u65 Z68 65)⟩,⟨(R Z1128 u118 118),(R (R (R Z4930 u14 14) u78 78) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2163,Z5426,Z2163,Z2163⟩,⟨Z3071,(R Z6840 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),(R Z4188 u84 84),Z7605,(R u65 Z415 65)⟩,⟨Z1375,(R (R (R Z5024 u14 14) u78 78) u107 107),Z1375,Z1375⟩,⟨(R Z2342 u125 125),Z5638,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,Z6940,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4478 u100 100) u107 107),Z7814,(R u7 Z719 7)⟩,⟨Z1590,(R Z5155 u84 84),Z1590,Z1590⟩,⟨Z2586,Z5962,Z2586,Z2586⟩,⟨Z3596,Z7095,Z3596,Z3596⟩⟩,⟨⟨Z928,(R Z4779 u76 76),Z928,Z928⟩,⟨Z1787,(R Z5293 u112 112),Z1787,Z1787⟩,⟨Z2842,Z6752,Z2842,Z2842⟩,⟨Z3811,Z7225,Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4083 u14 14) u78 78),(R Z7502 u28 28),Z159⟩,⟨(R u71 Z1167 71),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,(R Z5475 u107 107),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6860,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4268 u90 90) u100 100),Z7656,(R Z462 u14 14)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5050 u14 14) u78 78),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2407,(R (R Z5691 u100 100) u112 112),Z2407,Z2407⟩,⟨Z3433,Z6975,Z3433,Z3433⟩⟩,⟨⟨Z764,(R Z4616 u107 107),Z764,Z764⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5186 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z6410 u28 28),Z2632,Z2632⟩,⟨Z3644,Z7126,Z3644,Z3644⟩⟩,⟨⟨Z976,(R Z4832 u76 76),Z976,Z976⟩,⟨Z1834,(R (R Z5328 u90 90) u100 100),Z1834,Z1834⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6770,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3859,Z7266,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R Z7354 u28 28),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R (R Z4884 u76 76) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5375 u90 90) u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u121 Z2961 121),Z6799,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,(R Z4123 u84 84),Z7539,Z247⟩,⟨(R u57 Z1239 57),(R (R Z4978 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,(R Z5531 u100 100),Z2256,Z2256⟩,⟨(R (R Z3260 u125 125) u128 128),Z6890,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z550,(R Z4334 u107 107),(R Z7738 u28 28),Z550⟩,⟨(R Z1498 u125 125),(R (R Z5082 u84 84) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5788,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3515,Z7047,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R Z5223 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,Z6717,Z2665,Z2665⟩,⟨Z3715,Z7172,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4015 u76 76) u107 107),Z7437,(R u1 Z39 1)⟩,⟨Z1105,(R (R (R Z4915 u14 14) u78 78) u84 84),Z1105,Z1105⟩,⟨(R u121 Z2119 121),(R (R Z5397 u90 90) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R Z6819 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4158 u84 84),Z7586,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1341,(R (R (R Z5000 u14 14) u78 78) u100 100),Z1341,Z1341⟩,⟨Z2310,(R Z5596 u100 100),Z2310,Z2310⟩,⟨Z3351,Z6909,Z3351,Z3351⟩⟩,⟨⟨Z644,Z4400,(R Z7763 u28 28),Z644⟩,⟨Z1574,(R Z5121 u84 84),Z1574,Z1574⟩,⟨Z2560,Z5827,Z2560,Z2560⟩,⟨Z3566,Z7081,Z3566,Z3566⟩⟩,⟨⟨Z897,(R (R (R Z4752 u76 76) u84 84) u90 90),Z897,Z897⟩,⟨(R u102 Z1744 102),Z5276,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6738 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3759,Z7203,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4059 u14 14) u78 78) u90 90),Z7477,Z88⟩,⟨(R u7 Z1137 7),(R (R Z4936 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,Z5438,Z2171,Z2171⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6845 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4207 u100 100),Z7615,(R u65 Z424 65)⟩,⟨Z1379,(R (R Z5030 u14 14) u78 78),Z1379,Z1379⟩,⟨(R Z2347 u125 125),(R (R Z5665 u100 100) u112 112),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,Z6950,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z725 7),(R Z4556 u107 107),Z7829,(R u7 Z725 7)⟩,⟨Z1595,(R (R Z5159 u84 84) u107 107),Z1595,Z1595⟩,⟨Z2602,Z6030,Z2602,Z2602⟩,⟨Z3612,Z7100,Z3612,Z3612⟩⟩,⟨⟨Z942,(R (R (R Z4790 u76 76) u90 90) u107 107),Z942,Z942⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5301,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R Z2850 u56 56),Z6756,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3823,Z7241,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4089 u14 14) u78 78),Z7510,Z163⟩,⟨(R u71 Z1174 71),(R (R Z4956 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,(R Z5481 u112 112),Z2210,Z2210⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6866,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4278 u90 90) u107 107),(R Z7690 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5060 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2415,(R Z5697 u100 100),Z2415,Z2415⟩,⟨Z3446,(R Z6982 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z779 u14 14),Z4644,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1635,(R (R Z5196 u90 90) u100 100),Z1635,Z1635⟩,⟨Z2638,Z6518,Z2638,Z2638⟩,⟨Z3651,(R Z7134 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z983,(R (R Z4843 u76 76) u100 100),Z983,Z983⟩,⟨(R Z1844 u40 40),(R Z5335 u90 90),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z2940 57),Z6780,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3863,Z7274,Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30281 ok30281)
