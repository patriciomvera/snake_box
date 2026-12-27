import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30450 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837769595577647158) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 954862082821095476) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 7674476113383164837896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941351) (lf 972870984980430890) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 614411) (lf 8053850123) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 1026920778115612726) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 7453160222693544607756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129386946608) (lf 1071975465952804952) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 14026940553) (lf 109959216431128) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 954875279242330188) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 8781343815899115896854) (lf 14295916739) (lf 14295916739)) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 8486484144393913319452) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34088820293674) (lf 125351842578518) (lf 34088820293674) (lf 34088820293674)) (node (lf 120410617757850) (lf 999883786651680794) (lf 120410617757850) (lf 120410617757850)) (lf 9329115143))) (node (node (node (lf 1138823) (lf 102262634921991) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 981883681256456244) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 792708305771692040) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 104465953521726) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95118293049477) (lf 126453166309478) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 102262635151418) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 738667311682322444) (lf 1695823) (lf 1695823)) (lf 8523817079)) (node (node (lf 12013723795) (lf 126450683002904) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 1035940072535146572) (lf 12550856883) (lf 12550856883)) (node (lf 14497259668) (lf 792716002353086486) (lf 14497259668) (lf 14497259668)) (lf 3326247)) (node (node (lf 18143888236565) (lf 810742498980167724) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216672815) (lf 119855223930970) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 1071944679626932256) (lf 53332689952801) (lf 53332689952801)) (lf 9060483096))) (node (node (node (lf 2483134469) (lf 116557293027412) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 98964503199796) (lf 99517413499013) (lf 99517413499013)) (node (lf 119311039013063) (lf 7969903241739952013320) (lf 119311039013063) (lf 119311039013063)) (node (lf 129207851638955) (lf 1071975470918910040) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 85769960259608) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 109957605933128) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 972854492306014220) (lf 14966972619) (lf 14966972619)) (lf 69826438225983)) (node (node (lf 117110136283269) (lf 1035953265466703896) (lf 117110136283269) (lf 117110136283269)) (node (lf 828761849185206420) (lf 981901275455766612) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332287348761) (lf 1071939182068793366) (lf 53332287348761) (lf 53332287348761)) (lf 3227973)) (node (node (lf 1302559) (lf 1026915279752052780) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 125352782102624) (lf 1564833) (lf 1564833)) (node (lf 15504007363) (lf 7674638258362913259556) (lf 15504007363) (lf 15504007363)) (lf 954848892238331932))) (node (node (node (lf 1237127) (lf 9329164374) (lf 1237127) (lf 1237127)) (node (lf 11879637157) (lf 100062001283126) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385855918090) (lf 7010429357724455305228) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361574202983892762670) (lf 118754235842628) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1140957193) (lf 98964502642712) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 1026930674257133640) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461164236816) (lf 6493992585651732906004) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3178765)) (node (node (lf 819742003734659206) (lf 810733702350274588) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322647) (lf 116556689178708) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564360392) (lf 6493992588950267789338) (lf 14564360392) (lf 14564360392)) (lf 3293521)) (node (node (lf 12819095707) (lf 7822239241346715402292) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 125352782200932) (lf 15235375299) (lf 15235375299)) (node (lf 1876132) (lf 972868785957175334) (lf 1876132) (lf 1876132)) (lf 94567060668460)))) (node (node (node (node (lf 155659) (lf 100064886964278) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 8486457135990288580660) (lf 3422871587) (lf 3422871587)) (node (lf 127007083520195) (lf 7305586267904576503816) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720846502) (lf 972878686393663536) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1663115) (lf 1035953267681312868) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 1035927977907241014) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 5903651734897633214476) (lf 42336231399437) (lf 42336231399437)) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 116554004594712) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 112158239801420) (lf 11879686289) (lf 11879686289)) (node (lf 981901281160872082) (lf 828750302432985110) (lf 981901281160872082) (lf 981901281160872082)) (lf 3293467)) (node (node (lf 120407194837147) (lf 1053928081825988636) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276715) (lf 126451891093590) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701915) (lf 8781415878990712094752) (lf 69825498701915) (lf 69825498701915)) (lf 98965375057944))) (node (node (node (lf 1204363) (lf 102263037575179) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 981883683269722164) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745223) (lf 8191210127429340741640) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196222757368004680) (lf 972886383511928902) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 6346382602072256233604) (lf 128652189565034) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 1035930176930496570) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 765688909446594572) (lf 7449747535) (lf 7449747535)) (lf 8523800679)) (node (node (lf 7748434236364146507923) (lf 8456421400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 112158642733132) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 891813891356016662) (lf 48934106488855) (lf 48934106488855)) (lf 3260715)) (node (node (lf 17594132414484) (lf 819749697698054188) (lf 17594132414484) (lf 17594132414484)) (node (lf 12819325103) (lf 8634112174264247173210) (lf 12819325103) (lf 12819325103)) (node (lf 53332622835744) (lf 8191327234213792120864) (lf 53332622835744) (lf 53332622835744)) (lf 126452897726488))) (node (node (node (lf 9463472261) (lf 116556286296075) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 900819988549009462) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118761216090310) (lf 8191327221019652587528) (lf 118761216090310) (lf 118761216090310)) (node (lf 129207784521898) (lf 7969885257028256448574) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695889) (lf 981879282806915096) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 109958679674952) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 5903633724897170210836) (lf 16040845519) (lf 16040845519)) (lf 69826371108926)) (node (node (lf 954862087049461892) (lf 1053968763756265496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307680295) (lf 116556286394452) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332425) (lf 8191291199919214952470) (lf 53332287332425) (lf 53332287332425)) (lf 3227975)) (node (node (lf 6375612447) (lf 981879283209945132) (lf 6375612447) (lf 6375612447)) (node (lf 1450145) (lf 128650914381920) (lf 1450145) (lf 1450145)) (node (lf 8634112179769926238370) (lf 8781442902787499622436) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1026906486276390940))) (node (node (node (lf 9739988966106397196292) (lf 119854821228551) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 100063611895862) (lf 11879637129) (lf 11879637129)) (node (lf 129206509478091) (lf 7674512144379207122956) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407344877742) (lf 8191327255104513048646) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2214731785) (lf 100063611633688) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 1035937873511891016) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 101165002719252) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326221)) (node (node (lf 18143619768329) (lf 819740902544556060) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925142) (lf 1035947767908483158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 828755800259641370) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 14966841503) (lf 8633895980591412068404) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 126452293828710) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 792726999885283370) (lf 61029942616103) (lf 61029942616103)) (lf 954862086377865268)))) (node (node (node (node (lf 548883) (lf 100064618807350) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 954862085505450036) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 8191075019440519381000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 7969849220534656024624) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217674757) (lf 125353386246244) (lf 42334217674757) (lf 42334217674757)) (node (lf 129204361732267) (lf 100063612108854) (lf 129204361732267) (lf 129204361732267)) (node (lf 43985633050636) (lf 6272613637970259607564) (lf 43985633050636) (lf 43985633050636)) (lf 2023651)) (node (node (lf 1812127763) (lf 1035944469373550616) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 1053954470105055308) (lf 3959857203) (lf 3959857203)) (node (lf 48384216547396) (lf 6493992586751244533782) (lf 48384216547396) (lf 48384216547396)) (lf 3277089)) (node (node (lf 120409073901723) (lf 8634112140179386712092) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155454634) (lf 8053981270) (lf 104466155454634) (lf 104466155454634)) (node (lf 105785658228184424395685918) (lf 8781442900588476366880) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 102263909990424))) (node (node (node (lf 1597587) (lf 109960491827272) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 98964503003188) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 972852292208853000) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 999910180299456586) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 9329164400) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 8486421118188385828936) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 999900281742016524) (lf 6375989319) (lf 6375989319)) (lf 7986798647)) (node (node (lf 46732801155093) (lf 119854284357656) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557179428) (lf 1035944469373567060) (lf 3557179428) (lf 3557179428)) (node (lf 4353854987594686316566) (lf 1071957876451164182) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3244337)) (node (node (lf 88521223397517) (lf 900814491527741484) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309487) (lf 1053962167089184858) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 6494019616045590200356) (lf 7181475939) (lf 7181475939)) (lf 9329049624))) (node (node (node (lf 11074117765) (lf 9060483158) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 918834387595395126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 972891882211819656) (lf 5534689831825006821388) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 69826572574827) (lf 972881980096708670) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302663) (lf 98961818288152) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 981894677983346760) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 8191029990041315360788) (lf 53331750395977) (lf 53331750395977)) (lf 3260675)) (node (node (lf 84022336846697872777953286) (lf 128650914381848) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 531454995955236886) (lf 1026937271729553492) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 48933972287513) (lf 999881587628425238) (lf 48933972287513) (lf 48933972287513)) (lf 3162443)) (node (node (lf 4228112407) (lf 1053936877919010860) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 8456700000) (lf 5033730115) (lf 5033730115)) (node (lf 57181383442500) (lf 101166076461092) (lf 57181383442500) (lf 57181383442500)) (lf 85770967646236))) (node (node (node (lf 9740205143287027277830) (lf 119855828156506) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416491657) (lf 981884781841825846) (lf 12416491657) (lf 12416491657)) (node (lf 120410416439491) (lf 8781316788803793485836) (lf 120410416439491) (lf 120410416439491)) (node (lf 1076488969238724782) (lf 8191327257303536304202) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5436088337) (lf 918844280247222296) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 1053952272424058952) (lf 16040583343) (lf 16040583343)) (node (lf 114912656949392) (lf 7674755343157132083220) (lf 114912656949392) (lf 114912656949392)) (lf 3260687)) (node (node (lf 48929945329673) (lf 8412670146501176623132) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639157) (lf 119855223881814) (lf 12416639157) (lf 12416639157)) (node (lf 51683154083866) (lf 999900282681540634) (lf 51683154083866) (lf 51683154083866)) (lf 3162479)) (node (node (lf 53328528777241) (lf 837768494790950964) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926090784102505085681668) (lf 128651317149802) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 999900283755282474) (lf 61029808136231) (lf 61029808136231)) (lf 1035926879402246196)))) (node (node (node (node (lf 1138821) (lf 102263910301754) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 1053941275965440052) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 8781388844198808289288) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 8781623053369664536624) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017446539126980612) (lf 126452897808486) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 918836586618650682) (lf 102816082649251) (lf 102816082649251)) (node (lf 114362968260748) (lf 828752500785184780) (lf 114362968260748) (lf 114362968260748)) (lf 1859763)) (node (node (lf 10403094675) (lf 116556688949272) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 8486529206778466173004) (lf 12282405043) (lf 12282405043)) (node (lf 14497259730) (lf 828755799991205910) (lf 14497259730) (lf 14497259730)) (lf 3211559)) (node (node (lf 8043618172539944263818) (lf 1053928083168247836) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 1035947767908532314) (lf 1564735) (lf 1564735)) (node (lf 122610177917086) (lf 972878685319921696) (lf 122610177917086) (lf 122610177917086)) (lf 116557561364504))) (node (node (node (lf 872488965) (lf 112159515148364) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 1053941276905127988) (lf 15369347237) (lf 15369347237)) (node (lf 57730333810761) (lf 7969885227341442498568) (lf 57730333810761) (lf 57730333810761)) (node (lf 58830449360938) (lf 114361558171728) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 385055) (lf 954848888546885656) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 8634031099575349706824) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 7674737324360576057356) (lf 14027448519) (lf 14027448519)) (lf 66528373178456)) (node (node (lf 117110136283283) (lf 126450683084824) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 116556688965716) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 8781505945485701529622) (lf 66526426882133) (lf 66526426882133)) (lf 3277119)) (node (node (lf 87971467575444) (lf 8634031084182186917932) (lf 87971467575444) (lf 87971467575444)) (node (lf 12819308705) (lf 119855224062042) (lf 12819308705) (lf 12819308705)) (node (lf 15772459235) (lf 7969759141945038684196) (lf 15772459235) (lf 15772459235)) (lf 9060728856))) (node (node (node (lf 188423) (lf 9060679766) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 8486457137089800208438) (lf 12282355879) (lf 12282355879)) (node (lf 50032947060803) (lf 6124985642184786214924) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324327) (lf 108858631045188) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695903) (lf 1035926877187244056) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 109959619280968) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192721) (lf 6272613642368306118676) (lf 62128917192721) (lf 62128917192721)) (lf 3227913)) (node (node (lf 819742003734659206) (lf 8456699928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 1053958868554301524) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769369) (lf 6493974574551758274586) (lf 66526963769369) (lf 66526963769369)) (lf 3342667)) (node (node (lf 10805829783) (lf 1053936878858616876) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 1053967664647323748) (lf 13624729795) (lf 13624729795)) (node (lf 1876194) (lf 999900283486847014) (lf 1876194) (lf 1876194)) (lf 819749699509993516))) (node (node (node (lf 1138699) (lf 128652189450336) (lf 1138699) (lf 1138699)) (node (lf 96768164659336) (lf 1053942375477149750) (lf 96768164659336) (lf 96768164659336)) (node (lf 8043708269824413548682) (lf 6272568601973985820684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454063665) (lf 8781623070961850581072) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 1026930672914726936) (lf 11879456909) (lf 11879456909)) (node (lf 1369121227842879504) (lf 954875276960628812) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107619411) (lf 6051225692985136201750) (lf 6107619411) (lf 6107619411)) (lf 3227927)) (node (node (lf 50031738724379) (lf 85768350122012) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 7516979286) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 7674755346455666966554) (lf 122610245001371) (lf 122610245001371)) (lf 3342703)) (node (node (lf 10625756950164884619280) (lf 7822338320538517733428) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 6272523563778688778248) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 8781505956480817807402) (lf 131407143526599) (lf 131407143526599)) (lf 98965107179572))))) (node (node (node (node (node (lf 155653) (lf 954863185889493046) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 8043735278220454035508) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 828743704423596040) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 8781623050071129653290) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 9329115232) (lf 1155211) (lf 1155211)) (node (lf 32438747504683) (lf 1026920778652483638) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 7674521151578461880332) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 1071978764487688286) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 112157702848536) (lf 11879587985) (lf 11879587985)) (node (lf 1450159) (lf 954875279644983372) (lf 1450159) (lf 1450159)) (node (lf 14295916691) (lf 6051252714582900473878) (lf 14295916691) (lf 14295916691)) (lf 3195163)) (node (node (lf 85232590957989897410068490) (lf 981870488190664732) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820293658) (lf 125352379449430) (lf 34088820293658) (lf 34088820293658)) (node (lf 999919527894007962) (lf 6493992592248802672672) (lf 999919527894007962) (lf 999919527894007962)) (lf 85771235328024))) (node (node (node (lf 1204359) (lf 102263642062906) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 8634058110177997701172) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 972878683709308936) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 118759604551748) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112710479093893) (lf 126452293746699) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913991695816810634) (lf 981886981401952314) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 828755799320117260) (lf 5436465227) (lf 5436465227)) (lf 8121147495)) (node (node (lf 14161207443) (lf 128649974693912) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 1053954471044661324) (lf 12282388643) (lf 12282388643)) (node (lf 48934106587207) (lf 8191147084731138834454) (lf 48934106587207) (lf 48934106587207)) (lf 3162411)) (node (node (lf 18143888236557) (lf 819749695953223724) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672799) (lf 8634103167064992415834) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332287299617) (lf 8191246169420499304480) (lf 53332287299617) (lf 53332287299617)) (lf 9328918552))) (node (node (node (lf 4630618117) (lf 116557561462868) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 8412553067204515938358) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 7969930263337716285448) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857656139978) (lf 122058139566174) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1187975) (lf 85770362912792) (lf 1187975) (lf 1187975)) (node (lf 96768634470540) (lf 1026930672914841672) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714443) (lf 8781623033578455236620) (lf 16040714443) (lf 16040714443)) (lf 69826908110942)) (node (node (lf 810733704834072708) (lf 125351842578456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517749035156) (lf 1035944469373648980) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526426882121) (lf 7674737329858134196246) (lf 66526426882121) (lf 66526426882121)) (lf 3342661)) (node (node (lf 2214846491) (lf 1053936877918928940) (lf 2214846491) (lf 2214846491)) (node (lf 12416589985) (lf 126451891093600) (lf 12416589985) (lf 12416589985)) (node (lf 15504007331) (lf 7969786163542802956324) (lf 15504007331) (lf 15504007331)) (lf 85770967367708))) (node (node (node (lf 1368199) (lf 119855827910746) (lf 1368199) (lf 1368199)) (node (lf 12416508069) (lf 1026920777310191670) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385788735498) (lf 666609715228344332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994831) (lf 7674755370644922777670) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731789) (lf 1026920777309929496) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 1026930674659786824) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 828755799856988180) (lf 114912858317001) (lf 114912858317001)) (lf 3195149)) (node (node (lf 18143619768341) (lf 810733702887145500) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 116556689244244) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777876) (lf 828752501724708890) (lf 1777876) (lf 1777876)) (lf 3342673)) (node (node (lf 14966579355) (lf 819754094670823476) (lf 14966579355) (lf 14966579355)) (node (lf 1017928978064261315) (lf 125352782266468) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1892455) (lf 828759099868315690) (lf 1892455) (lf 1892455)) (lf 94567329103916)))) (node (node (node (node (lf 286731) (lf 981884783653765174) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 8634031088580233429044) (lf 6644097059) (lf 6644097059)) (node (lf 127007486189767) (lf 8191029983444245594120) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 999900284157935664) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 1035953267949748324) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1035927978309894198) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 6051225687487578062860) (lf 44535388872717) (lf 44535388872717)) (lf 811059)) (node (node (lf 1204243) (lf 981901273039798296) (lf 1204243) (lf 1204243)) (node (lf 1450129) (lf 112158642454604) (lf 1450129) (lf 1450129)) (node (lf 1744981) (lf 8191075027137100775446) (lf 1744981) (lf 1744981)) (lf 3326235)) (node (node (lf 102814874558611) (lf 85769960816668) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 126452293746774) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 792721499911225376) (lf 69825498701911) (lf 69825498701911)) (lf 100064618266648))) (node (node (node (lf 1335435) (lf 102263910547514) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 1026919677798645812) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964745) (lf 891787497708224520) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860044872) (lf 999907981276201030) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7526974222789667537028) (lf 9060679792) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 1053944575440011322) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 7969786150348663422988) (lf 5302214727) (lf 5302214727)) (lf 8523800663)) (node (node (lf 1220629) (lf 119853210615832) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 981901273039814740) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641470535) (lf 972878684648833046) (lf 52232641470535) (lf 52232641470535)) (lf 3309867)) (node (node (lf 15944663597068) (lf 819749698234925100) (lf 15944663597068) (lf 15944663597068)) (node (lf 12819325087) (lf 1035947768579670106) (lf 12819325087) (lf 12819325087)) (node (lf 53332220182560) (lf 972865487422292000) (lf 53332220182560) (lf 53332220182560)) (lf 126453166161944))) (node (node (node (lf 10000343173) (lf 116557561659476) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 900819989085880374) (lf 56628540203047) (lf 56628540203047)) (node (lf 972891882211819656) (lf 972852293282758664) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1071985919098699946) (lf 8191246185913173721150) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302667) (lf 94564442800152) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 109959216545864) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 6272568606372032331796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3187075)) (node (node (lf 954862087519248516) (lf 126451354222616) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638307581975) (lf 116556689047636) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 8781587010278994346006) (lf 66526963769429) (lf 66526963769429)) (lf 3260743)) (node (node (lf 2080595991) (lf 8634058105779951190060) (lf 2080595991) (lf 2080595991)) (node (lf 104465954111648) (lf 128651317035104) (lf 104465954111648) (lf 104465954111648)) (node (lf 1876069) (lf 909828290805055524) (lf 1876069) (lf 1876069)) (lf 1035913685531148316))) (node (node (node (lf 79791760533807327459983364) (lf 119855828107354) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416508041) (lf 100064014549046) (lf 12416508041) (lf 12416508041)) (node (lf 120410282221763) (lf 7969660049559096819724) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 972886378143219782) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473609) (lf 100064014286872) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 1035937873914544200) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 909808493555908628) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162383)) (node (node (lf 48930482233367) (lf 837755300651417628) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076626847213796245654) (lf 1053962166686400598) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 765696606027989018) (lf 52232909840411) (lf 52232909840411)) (lf 3342687)) (node (node (lf 8191210140627843104918) (lf 819754095744565300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 126452293894246) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427989127207) (lf 909828291207708714) (lf 65427989127207) (lf 65427989127207)) (lf 98965106901044)))) (node (node (node (node (lf 548899) (lf 100064887242806) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 981883680853770292) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 6272631650169745866760) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454243941) (lf 7969930285327948841008) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42334217805837) (lf 125353654681700) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 100064014762038) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 828750301761896460) (lf 114912724082829) (lf 114912724082829)) (lf 2023635)) (node (node (lf 3422740499) (lf 1053958868151468056) (lf 3422740499) (lf 3422740499)) (node (lf 3959873587) (lf 112157703012428) (lf 3959873587) (lf 3959873587)) (node (lf 48384216547348) (lf 8191093041535610290198) (lf 48384216547348) (lf 48384216547348)) (lf 3178789)) (node (node (lf 120409073868947) (lf 1035913684256079900) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155454618) (lf 8456634454) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967062734) (lf 855785095008075808) (lf 14967062734) (lf 14967062734)) (lf 109955994812427))) (node (node (node (lf 1597603) (lf 109960491892808) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 1026919679140855860) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745221) (lf 74773770567688) (lf 57730333745221) (lf 57730333745221)) (node (lf 60480320979018) (lf 111063023288394) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 385041) (lf 9060728952) (lf 385041) (lf 385041)) (node (lf 26391299309604) (lf 918844283200045128) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731143) (lf 101164465848332) (lf 7449731143) (lf 7449731143)) (lf 7986667575)) (node (node (lf 46732801187861) (lf 119854821228568) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557179412) (lf 1053958868151484500) (lf 3557179412) (lf 3557179412)) (node (lf 1777753) (lf 7969849206241004863510) (lf 1777753) (lf 1777753)) (lf 3309873)) (node (node (lf 86322065875085) (lf 918828890037256236) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309471) (lf 1053962167626055770) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 828755800930730020) (lf 7181492323) (lf 7181492323)) (lf 8053260295))) (node (node (node (lf 11074183301) (lf 9328918614) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 918834387998048310) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118761216090248) (lf 5682263784414951669772) (lf 118761216090248) (lf 118761216090248)) (node (lf 69826572574823) (lf 8781623061066245931070) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433735) (lf 981883680853491736) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 981894678385999944) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 6051225691885624573972) (lf 62127843418185) (lf 62127843418185)) (lf 3318163)) (node (node (lf 84023517438318590189256710) (lf 128651317035032) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 8634112170965712289876) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 8781650060673777647638) (lf 66526426865689) (lf 66526426865689)) (lf 3195211)) (node (node (lf 6375596055) (lf 94566053838892) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1035953266137808996) (lf 5033746499) (lf 5033746499)) (node (lf 57181383442468) (lf 1071957877390688292) (lf 57181383442468) (lf 57181383442468)) (lf 85769960259595))) (node (node (node (lf 13490004101) (lf 119856096591962) (lf 13490004101) (lf 13490004101)) (node (lf 12416589961) (lf 981884782378696758) (lf 12416589961) (lf 12416589961)) (node (lf 129206509461699) (lf 5682272791614206427148) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856913489) (lf 8781650089261079969866) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219409) (lf 954873077803057176) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 109959216758856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 8191291198819703324692) (lf 1728595) (lf 1728595)) (lf 3293455)) (node (node (lf 48930482233353) (lf 954848890426392604) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416639157) (lf 125351037239382) (lf 12416639157) (lf 12416639157)) (node (lf 51683154018330) (lf 101165405372442) (lf 51683154018330) (lf 51683154018330)) (lf 3260783)) (node (node (lf 53328528777233) (lf 7822320306140008218676) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681079912863791333380) (lf 8456700016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65427854647335) (lf 101166479114282) (lf 65427854647335) (lf 65427854647335)) (lf 1035926879670681652)))) (node (node (node (node (lf 1204357) (lf 1035930178205564986) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 98963563397172) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 6494019600652427411464) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 8781650074967428808752) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95118293082253) (lf 126453166243942) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167055019) (lf 954865383637680186) (lf 129205167055019) (lf 129205167055019)) (node (lf 114362968260748) (lf 7674584201973245181964) (lf 114362968260748) (lf 114362968260748)) (lf 1728691)) (node (node (lf 12013707411) (lf 119852807929880) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 1026932872743518284) (lf 12550840499) (lf 12550840499)) (node (lf 118761551708308) (lf 7453250300183650320406) (lf 118761551708308) (lf 118761551708308)) (lf 3227943)) (node (node (lf 8043618171440365453450) (lf 85769960947740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823216705591) (lf 1053962166686449754) (lf 69823216705591) (lf 69823216705591)) (node (lf 14966964382) (lf 999900283084193824) (lf 14966964382) (lf 14966964382)) (lf 9060401176))) (node (node (node (lf 1409359877) (lf 116557292945492) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 1053941277307781172) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852041) (lf 8191246156226359771144) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962059) (lf 1071971072872398928) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647199) (lf 85768349646872) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 954873079682203720) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 7969903243938975268876) (lf 14966989007) (lf 14966989007)) (lf 8121139304)) (node (node (lf 99516339626117) (lf 7516979224) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 981901273442500692) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603545) (lf 909809593067536406) (lf 48934106603545) (lf 48934106603545)) (lf 3309887)) (node (node (lf 87971467575436) (lf 954857687056285740) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564857) (lf 119855224127578) (lf 1564857) (lf 1564857)) (node (lf 15369789635) (lf 8191120070829955956772) (lf 15369789635) (lf 15369789635)) (lf 9329164312))) (node (node (node (lf 319495) (lf 9329115222) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 8634031089679745056822) (lf 15503581351) (lf 15503581351)) (node (lf 58829979623499) (lf 6272559594774731063308) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 972891874627551300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695919) (lf 1053941275965161496) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 8486529204579442917448) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 828750302298767380) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3260681)) (node (node (lf 86871553228934) (lf 8633850931400998748188) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015642841255) (lf 1053958869091172436) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426767385) (lf 828750302701420570) (lf 66526426767385) (lf 66526426767385)) (lf 3178833)) (node (node (lf 12819112095) (lf 1053936879261270060) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 1053967665184194660) (lf 14161600707) (lf 14161600707)) (node (lf 15369781412) (lf 101166210678822) (lf 15369781412) (lf 15369781412)) (lf 94567328907308))) (node (node (node (lf 106507) (lf 9329049696) (lf 106507) (lf 106507)) (node (lf 101166211170440) (lf 100063075106870) (lf 101166211170440) (lf 101166211170440)) (node (lf 8634004080183119200394) (lf 6493929530858903093260) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129789796432) (lf 8781650092559614853200) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14026940557) (lf 1035937872303685656) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 954875277631717452) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839151171) (lf 6272586621870053474326) (lf 5839151171) (lf 5839151171)) (lf 3277079)) (node (node (lf 50031738740763) (lf 85769960734748) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115739) (lf 8053850198) (lf 34638576115739) (lf 34638576115739)) (node (lf 122060489244874) (lf 8191291202118238208026) (lf 122060489244874) (lf 122060489244874)) (lf 3252619)) (node (node (lf 10805829789) (lf 918833286473154612) (lf 10805829789) (lf 10805829789)) (node (lf 56630687899719) (lf 6493884492663606050824) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 7674755355251759988778) (lf 131407143526567) (lf 131407143526567)) (lf 98964099989515))))) (node (node (node (node (node (lf 286725) (lf 100064618528822) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 954862083492184116) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8191020976244990836744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 8781650071668893925418) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269899) (lf 8456503303) (lf 1269899) (lf 1269899)) (node (lf 32438613270563) (lf 1026920779055136822) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921925) (lf 8191029985643268849676) (lf 44535388921925) (lf 44535388921925)) (lf 974931)) (node (node (lf 14027071633) (lf 112158239719448) (lf 14027071633) (lf 14027071633)) (node (lf 1450157) (lf 112156629188684) (lf 1450157) (lf 1450157)) (node (lf 14698569923) (lf 6272613643467817746454) (lf 14698569923) (lf 14698569923)) (lf 3244315)) (node (node (lf 87421711769747) (lf 981870488727535644) (lf 87421711769747) (lf 87421711769747)) (node (lf 34088820228122) (lf 125352782102614) (lf 34088820228122) (lf 34088820228122)) (node (lf 1826911) (lf 8781388857392947822624) (lf 1826911) (lf 1826911)) (lf 94567328481304))) (node (node (node (lf 1335431) (lf 102262634921995) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 981883682330198068) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 999900281473581064) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 122058139484228) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552835717) (lf 128652189499498) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913990596238000266) (lf 102262635233338) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 7969759128750899150860) (lf 5436465223) (lf 5436465223)) (lf 8121147479)) (node (node (lf 12013756563) (lf 7516897304) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 1053954471447314508) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 8781442895090918227990) (lf 52232775721031) (lf 52232775721031)) (lf 3195179)) (node (node (lf 15944730714125) (lf 819749696624312364) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732412989545260630046) (lf 1026940569861783642) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332622901328) (lf 936836690403262496) (lf 53332622901328) (lf 53332622901328)) (lf 125353386082328))) (node (node (node (lf 2483200005) (lf 1026937272601968724) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 837769594302578742) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125705) (lf 8191291192222633558024) (lf 119310502125705) (lf 119310502125705)) (node (lf 130857656139946) (lf 1071978769453793374) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1302673) (lf 954857684640038936) (lf 1302673) (lf 1302673)) (node (lf 95119165653132) (lf 1035937872303800392) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972615) (lf 999876090070286348) (lf 14966972615) (lf 14966972615)) (lf 69826908110910)) (node (node (lf 954848892909928580) (lf 125352379449368) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101167217803412) (lf 1053958868151566420) (lf 101167217803412) (lf 101167217803412)) (node (lf 48934106505241) (lf 8191246163922941165590) (lf 48934106505241) (lf 48934106505241)) (lf 3162439)) (node (node (lf 2214846487) (lf 94566053756972) (lf 2214846487) (lf 2214846487)) (node (lf 1515697) (lf 126452293746784) (lf 1515697) (lf 1515697)) (node (lf 15772442819) (lf 8191147092427720228900) (lf 15772442819) (lf 15772442819)) (lf 85771235803164))) (node (node (node (lf 1630343) (lf 119856096346202) (lf 1630343) (lf 1630343)) (node (lf 11208532105) (lf 1035927976699150390) (lf 11208532105) (lf 11208532105)) (node (lf 113813212455107) (lf 7305577262904345001996) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411994799) (lf 7969930297422576746566) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473613) (lf 1035927976698888216) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 8634112164368642523208) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 972878684514615316) (lf 114912724066449) (lf 114912724066449)) (lf 3260685)) (node (node (lf 13745439023113) (lf 810733703289798684) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 119853210615894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564360392) (lf 828753601236353050) (lf 14564360392) (lf 14564360392)) (lf 3342681)) (node (node (lf 12819095703) (lf 8412535051706494795828) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021443) (lf 1053968764695822438) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273482279) (lf 7969786166841337839658) (lf 57731273482279) (lf 57731273482279)) (lf 819754097556504628)))) (node (node (node (node (lf 548875) (lf 100064887046198) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 954862084565925940) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 8191047997842755108872) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108012517094375590) (lf 101166881767472) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42334217707533) (lf 125353386180708) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884532267569981440010) (lf 1053942376416755766) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 43985633099844) (lf 6272586616372495335436) (lf 43985633099844) (lf 43985633099844)) (lf 679987)) (node (node (lf 1543675923) (lf 116554675683352) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 8634058123372137234508) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 8781370837496880168982) (lf 46734814781461) (lf 46734814781461)) (lf 3211553)) (node (node (lf 120407060603027) (lf 8634103132980131954716) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 128650914381910) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 7674638256163890004000) (lf 69825364451415) (lf 69825364451415)) (lf 100064886702104))) (node (node (node (lf 1597579) (lf 1026930675532202056) (lf 1597579) (lf 1597579)) (node (lf 15369281699) (lf 1053941275965521972) (lf 15369281699) (lf 15369281699)) (node (lf 57729259986953) (lf 909801896486141960) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 108864000032838) (lf 1925227) (lf 1925227))) (node (node (lf 7527046280383705464964) (lf 8053981195) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 102262635364410) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 792710507210866700) (lf 6375989323) (lf 6375989323)) (lf 8523800631)) (node (node (lf 29139004497941) (lf 1026940568519524376) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 116554675699796) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 999900282413105174) (lf 52232641372183) (lf 52232641372183)) (lf 3178801)) (node (node (lf 17594132365324) (lf 819749698637578284) (lf 17594132365324) (lf 17594132365324)) (node (lf 12819292335) (lf 1035947769116541018) (lf 12819292335) (lf 12819292335)) (node (lf 1859683) (lf 999887085186564128) (lf 1859683) (lf 1859683)) (lf 128652189450264))) (node (node (node (lf 11074084997) (lf 119855827861590) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 900819989488533558) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362699792520) (lf 8781623031379431981064) (lf 114362699792520) (lf 114362699792520)) (node (lf 1957999) (lf 8781587032269226901566) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 94566053412888) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 109959619199048) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 828744804740546580) (lf 1712209) (lf 1712209)) (lf 3195139)) (node (node (lf 1237015) (lf 126451891093528) (lf 1237015) (lf 1237015)) (node (lf 531458844581576742) (lf 8634103163766457532500) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 53332287332377) (lf 8191327228716233981974) (lf 53332287332377) (lf 53332287332377)) (lf 3293511)) (node (node (lf 4228112411) (lf 981879284820557868) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 8053981280) (lf 1597507) (lf 1597507)) (node (lf 55531981545509) (lf 972878685588357156) (lf 55531981545509) (lf 55531981545509)) (lf 1053928084040663068))) (node (node (node (lf 9740205138888510980100) (lf 119854821228555) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 981884780768084022) (lf 12416589989) (lf 12416589989)) (node (lf 129206375243971) (lf 8191020978444014092300) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407344681134) (lf 999907975907491910) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 5435957257) (lf 102262634922008) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 1053952271484534856) (lf 12819226791) (lf 12819226791)) (node (lf 114912791199888) (lf 936830091722784788) (lf 114912791199888) (lf 114912791199888)) (lf 3211535)) (node (node (lf 48929945346057) (lf 900805695434719260) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651826838) (lf 119854284357718) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 828759098794573850) (lf 50033349713947) (lf 50033349713947)) (lf 3309929)) (node (node (lf 1318945) (lf 819754096281436212) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 128650914431082) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 936849888971980842) (lf 57731273252903) (lf 57731273252903)) (lf 98965375418420)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263641784378) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 98962489655348) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 6493992579054663139336) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755045) (lf 8191327243009885143088) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 80999653353768227677749252) (lf 125353654730852) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 100064014827574) (lf 129204227498147) (lf 129204227498147)) (node (lf 13960323274) (lf 7010483400919983849484) (lf 13960323274) (lf 13960323274)) (lf 2023603)) (node (node (lf 3025491222364862709779) (lf 116555749425176) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3959840803) (lf 112158239883340) (lf 3959840803) (lf 3959840803)) (node (lf 48384216432660) (lf 8781388851895389683734) (lf 48384216432660) (lf 48384216432660)) (lf 3195173)) (node (node (lf 6862900449933387776138) (lf 1053928082228723740) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155389082) (lf 8456699990) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610177917086) (lf 101165807730720) (lf 122610177917086) (lf 122610177917086)) (lf 112159514787864))) (node (node (node (lf 7158066364012550996100) (lf 1026932874555457612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 1035926878395613236) (lf 12148121765) (lf 12148121765)) (node (lf 48933166948361) (lf 1071931485487398920) (lf 48933166948361) (lf 48933166948361)) (node (lf 60480320978986) (lf 972891881070067792) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 647185) (lf 8456699915) (lf 647185) (lf 647185)) (node (lf 26391299309580) (lf 954873078608461896) (lf 26391299309580) (lf 26391299309580)) (node (lf 7449862223) (lf 1071957875780075532) (lf 7449862223) (lf 7449862223)) (lf 16577781943)) (node (node (lf 99516339626131) (lf 119855223881752) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140413874196) (lf 116555749441620) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332287348821) (lf 8191210135125922136086) (lf 53332287348821) (lf 53332287348821)) (lf 3326257)) (node (node (lf 88521223348365) (lf 954857684774584364) (lf 88521223348365) (lf 88521223348365)) (node (lf 860289795624386718) (lf 1053962168028708954) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181459523) (lf 7010528450110397169700) (lf 7181459523) (lf 7181459523)) (lf 9060679704))) (node (node (node (lf 738671712145571973) (lf 126450683002891) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 88859811120685952352403462) (lf 954863182332723254) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 5903624713299868942348) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 936857579513495620) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695879) (lf 98962489376792) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 109958679756872) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 6272586620770541846548) (lf 62128917192781) (lf 62128917192781)) (lf 3178761)) (node (node (lf 84023517546408279781031942) (lf 8053981208) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 1035944470581657684) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 6051252716781923729434) (lf 66526963769417) (lf 66526963769417)) (lf 3244363)) (node (node (lf 6375858207) (lf 94566456492076) (lf 6375858207) (lf 6375858207)) (node (lf 6644359235) (lf 1035953266674679908) (lf 6644359235) (lf 6644359235)) (node (lf 55531914428452) (lf 8191210142822503530532) (lf 55531914428452) (lf 55531914428452)) (lf 85771236081692))) (node (node (node (lf 13490069641) (lf 125353654517856) (lf 13490069641) (lf 13490069641)) (node (lf 828759099600830600) (lf 981884782781349942) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314800843) (lf 5903633720499123699724) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856913457) (lf 8191327260602071187536) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940489) (lf 109956934729752) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 109959619412040) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 8191327227616722354196) (lf 5839167571) (lf 5839167571)) (lf 3326223)) (node (node (lf 396334361072549908) (lf 954848890963263516) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 1515703) (lf 126450683084886) (lf 1515703) (lf 1515703)) (node (lf 50033282596890) (lf 7674737332057157451802) (lf 50033282596890) (lf 50033282596890)) (lf 3285391)) (node (node (lf 10625473221738958618640) (lf 900818887292551220) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 97926681115941660810297348) (lf 5460866824533992112136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 4353927054535982596166) (lf 1071957877793341482) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 98965375549492)))) (node (node (node (node (lf 1335429) (lf 1053944576715079738) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 98964100268084) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 7969759126551875895304) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 972881985465417790) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112710479126669) (lf 126452897874022) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167022243) (lf 102261024538682) (lf 129205167022243) (lf 129205167022243)) (node (lf 13758972044) (lf 7969732107153134878732) (lf 13758972044) (lf 13758972044)) (lf 135255098540210)) (node (node (lf 14161191059) (lf 6443155480) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 1026932873280389196) (lf 12148170915) (lf 12148170915)) (node (lf 118761551708308) (lf 8191120063133374562326) (lf 118761551708308) (lf 118761551708308)) (lf 3260711)) (node (node (lf 8043618172539877081226) (lf 85770363600924) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705583) (lf 119854284406874) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610177917086) (lf 101165808025632) (lf 122610177917086) (lf 122610177917086)) (lf 9328836632))) (node (node (node (lf 2483101701) (lf 116557561380948) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 98964100481076) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874249) (lf 891787499989942280) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962027) (lf 999917876880851032) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647215) (lf 1026906483658555416) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 954873080219074632) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 8191291194421656813580) (lf 16040730831) (lf 16040730831)) (lf 8121139288)) (node (node (lf 117108525670533) (lf 8053850136) (lf 117108525670533) (lf 117108525670533)) (node (lf 101167217918116) (lf 8634058127770183745620) (lf 101167217918116) (lf 101167217918116)) (node (lf 53332287348809) (lf 936831191234412566) (lf 53332287348809) (lf 53332287348809)) (lf 3350935)) (node (node (lf 86321998758028) (lf 954857687458938924) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819243169) (lf 1053967664244621408) (lf 12819243169) (lf 12819243169)) (node (lf 15369789603) (lf 765702103586127908) (lf 15369789603) (lf 15369789603)) (lf 810733704162213916))) (node (node (node (lf 581639) (lf 9060728918) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 954863184614424630) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 6493920523659648335884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 114356189265988) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7600842271574581133446) (lf 98963563118616) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 8634103157169387765832) (lf 7449600047) (lf 7449600047)) (node (lf 101553901283135817486237712) (lf 7010483405318030360596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293449)) (node (node (lf 100065692762246) (lf 774704905868115996) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015642742935) (lf 1053958869493825620) (lf 105015642742935) (lf 105015642742935)) (node (lf 103972048137830297584074776) (lf 8191075029336124031002) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3211601)) (node (node (lf 14966595743) (lf 94566053969964) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 1053967665586847844) (lf 15235342531) (lf 15235342531)) (node (lf 15369781412) (lf 8781587019075087368230) (lf 15369781412) (lf 15369781412)) (lf 1035922481624170540))) (node (node (node (lf 221195) (lf 8053850119) (lf 221195) (lf 221195)) (node (lf 101166882275464) (lf 100063611977782) (lf 101166882275464) (lf 101166882275464)) (node (lf 8634058124478226456714) (lf 828744804203675660) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129789796400) (lf 999917871512141912) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 10805715081) (lf 1053952271081603096) (lf 10805715081) (lf 10805715081)) (node (lf 1369155862660497424) (lf 8486457149184428113996) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 5839151123) (lf 828747003898052630) (lf 5839151123) (lf 5839151123)) (lf 3293463)) (node (node (lf 50031738707987) (lf 85770363387932) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 8456503382) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244826) (lf 8191327230915257237530) (lf 122060489244826) (lf 122060489244826)) (lf 3187075)) (node (node (lf 10805813393) (lf 918833288083767348) (lf 10805813393) (lf 10805813393)) (node (lf 98530627489893313900199942) (lf 630578719186059272) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127008828350631) (lf 8191264189316566958122) (lf 127008828350631) (lf 127008828350631)) (lf 98965375615028))))) (node (node (node (node (node (lf 548869) (lf 100061329932299) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 8412670159695316156468) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 828744803935240200) (lf 113812943986883) (lf 113812943986883)) (node (lf 1108016365720846534) (lf 1071950177185366058) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1400971) (lf 9060728928) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 1035927977370370102) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 8781325796003048243212) (lf 44535388921869) (lf 44535388921869)) (lf 974899)) (node (node (lf 14027202705) (lf 112158642372632) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 112157702930508) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 6493974572352735019030) (lf 14698569875) (lf 14698569875)) (lf 3277083)) (node (node (lf 102815008792731) (lf 981870489130188828) (lf 102815008792731) (lf 102815008792731)) (node (lf 32438948806682) (lf 126451354222678) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332690034775) (lf 828755800662294560) (lf 53332690034775) (lf 53332690034775)) (lf 98965106622488))) (node (node (node (lf 1597575) (lf 102263910498362) (lf 1597575) (lf 1597575)) (node (lf 10773348927598900822020) (lf 981883682867068980) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453641) (lf 101164197412872) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 12348883012) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552966797) (lf 128650914381835) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913991695749628042) (lf 1026922977675739194) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 8191120057635816423436) (lf 6376005711) (lf 6376005711)) (lf 8121147447)) (node (node (lf 14161240211) (lf 8053768216) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 112158240014412) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 101165136642070) (lf 52232775720983) (lf 52232775720983)) (lf 3244331)) (node (node (lf 18143888187405) (lf 8633895976193365557292) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325111) (lf 1026940570264436826) (lf 12819325111) (lf 12819325111)) (node (lf 53332622901280) (lf 8781587015776552484896) (lf 53332622901280) (lf 53332622901280)) (lf 125353654517784))) (node (node (node (lf 4630814725) (lf 116557293224020) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 8412616117599299239990) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311039013001) (lf 936823496263729160) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857655943338) (lf 130854232637544) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433745) (lf 94563771711512) (lf 1433745) (lf 1433745)) (node (lf 96768634421388) (lf 1053952271081717832) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714439) (lf 8781650055176219508748) (lf 16040714439) (lf 16040714439)) (lf 69826907979838)) (node (node (lf 954862087519248530) (lf 125352782102552) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499191) (lf 116555749523540) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 7674755344256643710998) (lf 66526426882073) (lf 66526426882073)) (lf 3211591)) (node (node (lf 4228128799) (lf 94566456410156) (lf 4228128799) (lf 4228128799)) (node (lf 1515681) (lf 128650377511008) (lf 1515681) (lf 1515681)) (node (lf 15772442787) (lf 792723701350400036) (lf 15772442787) (lf 15772442787)) (lf 981870490002604060))) (node (node (node (lf 1122313) (lf 1026940571136852058) (lf 1122313) (lf 1122313)) (node (lf 12416589991) (lf 1053942375477067830) (lf 12416589991) (lf 12416589991)) (node (lf 120410416455883) (lf 7453151215494289850380) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407344877774) (lf 936857581124190278) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 5435957261) (lf 100063074762776) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 1035937872975020104) (lf 11745452199) (lf 11745452199)) (node (lf 114912791199944) (lf 999900282278887444) (lf 114912791199944) (lf 114912791199944)) (lf 3293453)) (node (node (lf 48929945346069) (lf 819740902141902876) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 1026940568519524438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777864) (lf 6494019610548032061466) (lf 1777864) (lf 1777864)) (lf 3277151)) (node (node (lf 14966579351) (lf 8486322028001467220020) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 126451891175526) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 8191147095726255112234) (lf 61029942616135) (lf 61029942616135)) (lf 918833289358835764)))) (node (node (node (node (lf 286739) (lf 100063074762763) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 954862085102796852) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 828750301493461000) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1108016365720617126) (lf 1071957878195994672) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42333143932933) (lf 125353654616164) (lf 42333143932933) (lf 42333143932933)) (node (lf 102816082665643) (lf 1053942376819408950) (lf 102816082665643) (lf 102816082665643)) (node (lf 43985633099788) (lf 828747003226963980) (lf 43985633099788) (lf 43985633099788)) (lf 64877763379250)) (node (node (lf 1812111379) (lf 1026937269984591896) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 981896877006602316) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 6272631657866327261206) (lf 48933972254741) (lf 48933972254741)) (lf 3244321)) (node (node (lf 120409073885339) (lf 1026906485001322524) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 128651317035094) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424664121374) (lf 792721502327144480) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 102263641554968))) (node (node (node (lf 1335443) (lf 1035937874786959432) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 98964100350004) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729796874309) (lf 936823494653018120) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076801099) (lf 936859785516154954) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7527046286980775231620) (lf 9329115248) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 102263038083130) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 972878683977744396) (lf 7449731147) (lf 7449731147)) (lf 7986798679)) (node (node (lf 46731190542357) (lf 1035947767908483096) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140413874196) (lf 1026937269984608340) (lf 29140413874196) (lf 29140413874196)) (node (lf 4353854988144777773078) (lf 101165136936982) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3211569)) (node (node (lf 88521223397525) (lf 837764096744439852) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292319) (lf 1035947769519194202) (lf 12819292319) (lf 12819292319)) (node (lf 6913040483) (lf 1071944679627227168) (lf 6913040483) (lf 6913040483)) (lf 9060614168))) (node (node (node (lf 10000375941) (lf 119856096297046) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 918834385984782390) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118760746303624) (lf 999873891047030792) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129856929895) (lf 8191327250706466537534) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695883) (lf 954862082686615576) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 981894676372734024) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192783) (lf 7674521155976508391444) (lf 62128917192783) (lf 62128917192783)) (lf 3252619)) (node (node (lf 47832447000599) (lf 126452293746712) (lf 47832447000599) (lf 47832447000599)) (node (lf 531458844581576726) (lf 1026937271326900308) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 66526426865737) (lf 972859989864153110) (lf 66526426865737) (lf 66526426865737)) (lf 3342663)) (node (node (lf 6375596059) (lf 981879285223211052) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 8456634464) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 999900283352629284) (lf 57731139018789) (lf 57731139018789)) (lf 85771236016156))) (node (node (node (lf 9740205143286557491204) (lf 119856096542810) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879620745) (lf 8634058111277509328950) (lf 11879620745) (lf 11879620745)) (node (lf 129207314784459) (lf 666609717644263436) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407076245678) (lf 1071965570348154950) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288604689) (lf 102263037575192) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 1053952272021405768) (lf 16040452263) (lf 16040452263)) (node (lf 114912791167120) (lf 8191246162823429537812) (lf 114912791167120) (lf 114912791167120)) (lf 3244303)) (node (node (lf 18143619751945) (lf 918820093944234012) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 119854821228630) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51683154083914) (lf 972878684917268506) (lf 51683154083914) (lf 51683154083914)) (lf 3342697)) (node (node (lf 18143888220177) (lf 819754096684089396) (lf 18143888220177) (lf 18143888220177)) (node (lf 55531042021381) (lf 128651317084266) (lf 55531042021381) (lf 55531042021381)) (node (lf 56631493189671) (lf 972878685991010346) (lf 56631493189671) (lf 56631493189671)) (lf 1026919680415924276)))) (node (node (node (node (lf 1106053) (lf 981886982677020730) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 1026919677798563892) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 7674584199774221926408) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273498697) (lf 972874283515314224) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000833945388945089052676) (lf 1053968765970890854) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 900822188109135930) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362968260748) (lf 8191075021639542636556) (lf 114362968260748) (lf 114362968260748)) (lf 1859795)) (node (node (lf 10134659219) (lf 116556286296088) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 112158642536524) (lf 3959840787) (lf 3959840787)) (node (lf 119311307530389) (lf 6494019608349008805910) (lf 119311307530389) (lf 119311307530389)) (lf 3162407)) (node (node (lf 8043492070650799079562) (lf 1053928082765594652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 102816283967642) (lf 1026940568519573594) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967062686) (lf 891813892027105312) (lf 14967062686) (lf 14967062686)) (lf 116557292929048))) (node (node (node (lf 1089541) (lf 112158239719435) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 1035926878798266420) (lf 11611185285) (lf 11611185285)) (node (lf 57729259970569) (lf 7674737322161552801800) (lf 57729259970569) (lf 57729259970569)) (node (lf 60480320782378) (lf 999913478834339920) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 385035) (lf 9329164408) (lf 385035) (lf 385035)) (node (lf 24741830492172) (lf 8412670170690432434248) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027448523) (lf 7969849200743446724620) (lf 14027448523) (lf 14027448523)) (lf 16577773750)) (node (node (lf 117108525670547) (lf 125351037239320) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557064724) (lf 116556286312532) (lf 3557064724) (lf 3557064724)) (node (lf 48934106603593) (lf 855766399552307222) (lf 48934106603593) (lf 48934106603593)) (lf 3244351)) (node (node (lf 720662262378037388) (lf 954857685445673004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819308721) (lf 119854821408858) (lf 12819308721) (lf 12819308721)) (node (lf 15504023779) (lf 7674611236765148987428) (lf 15504023779) (lf 15504023779)) (lf 9329115160))) (node (node (node (lf 73735) (lf 9329049686) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 954863183003811894) (lf 12282290339) (lf 12282290339)) (node (lf 50033081294923) (lf 6051198665889813790732) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574767) (lf 972886377069330500) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433759) (lf 1026919677798285336) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 109959216627784) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 6493947549655459119124) (lf 62128917192777) (lf 62128917192777)) (lf 3211529)) (node (node (lf 100615985488019) (lf 8456634392) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 1035944470984310868) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 6272613645666841002010) (lf 53332287234073) (lf 53332287234073)) (lf 3260747)) (node (node (lf 10805829787) (lf 1035922480349102124) (lf 10805829787) (lf 10805829787)) (node (lf 5570650179) (lf 1035953267077333092) (lf 5570650179) (lf 5570650179)) (node (lf 57181383196708) (lf 972878685722574886) (lf 57181383196708) (lf 57181383196708)) (lf 85771236130844))) (node (node (node (lf 900799099506311300) (lf 126450683084811) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101166882275492) (lf 1035927976699232310) (lf 101166882275492) (lf 101166882275492)) (node (lf 129207314768067) (lf 6051207673089068548108) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856716849) (lf 972891875701358672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715085) (lf 109957605818392) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672337) (lf 109959619477576) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107603027) (lf 972858890352525332) (lf 6107603027) (lf 6107603027)) (lf 3162391)) (node (node (lf 1269787) (lf 954848891365916700) (lf 1269787) (lf 1269787)) (node (lf 1515701) (lf 128649974775894) (lf 1515701) (lf 1515701)) (node (lf 122610245066955) (lf 8191246166121964421146) (lf 122610245066955) (lf 122610245066955)) (lf 3309935)) (node (node (lf 10625756950164884652048) (lf 900818889574252596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926681115943860034904068) (lf 6051162634893771505672) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 4353927054535982596134) (lf 7969849217236121141290) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 98964099989511)))) (node (node (node (node (lf 1597573) (lf 102263910432826) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 98964502921268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 8781415865796572561416) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 999903583229689918) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552868493) (lf 126451891093515) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 1053944574500323386) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13960323212) (lf 8191093036038052151308) (lf 13960323212) (lf 13960323212)) (lf 2023543)) (node (node (lf 10403111059) (lf 125351037157400) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 1035940071998275660) (lf 12148170899) (lf 12148170899)) (node (lf 14295908500) (lf 8781415873493153955862) (lf 14295908500) (lf 14295908500)) (lf 3309863)) (node (node (lf 1286173) (lf 85770363666460) (lf 1286173) (lf 1286173)) (node (lf 69823216705567) (lf 119854821277786) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 8191210140623480274976) (lf 53332690018385) (lf 53332690018385)) (lf 119856096296984))) (node (node (node (lf 4630585349) (lf 981901273039798279) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 98964503134260) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745161) (lf 7674755336560062316552) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411765419) (lf 118759604682840) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 85769423388696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470564) (lf 981894675970048072) (lf 96768634470564) (lf 96768634470564)) (node (lf 13893198023) (lf 8191327223218675843084) (lf 13893198023) (lf 13893198023)) (lf 8121024600)) (node (node (lf 117110136348821) (lf 8456503320) (lf 117110136348821) (lf 117110136348821)) (node (lf 101167217918100) (lf 981901275053113428) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526963769431) (lf 999881586957123606) (lf 66526963769431) (lf 66526963769431)) (lf 3195205)) (node (node (lf 87971467526284) (lf 94564443144236) (lf 87971467526284) (lf 87971467526284)) (node (lf 1564849) (lf 125352379449440) (lf 1564849) (lf 1564849)) (node (lf 15772475619) (lf 7010555471708161441828) (lf 15772475619) (lf 15772475619)) (lf 819740903416971292))) (node (node (node (lf 1122439) (lf 8456421387) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 954863185017077814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 828743704692031500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332299202606) (lf 999917870841004100) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187857) (lf 98964099989528) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 1026930673720262728) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298454544) (lf 8191075026037589147668) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326217)) (node (node (lf 100066162565254) (lf 8412526031313100505116) (lf 100066162565254) (lf 100066162565254)) (node (lf 135802505322663) (lf 116556286525524) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564360392) (lf 6272631660065350516762) (lf 14564360392) (lf 14564360392)) (lf 3244369)) (node (node (lf 10671579287) (lf 94566456688684) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 125352379547748) (lf 14161633475) (lf 14161633475)) (node (lf 15369781412) (lf 8191327237512327004198) (lf 15369781412) (lf 15369781412)) (lf 94567329038380))) (node (node (node (lf 352267) (lf 9060679776) (lf 352267) (lf 352267)) (node (lf 101166882259080) (lf 100064014630966) (lf 101166882259080) (lf 101166882259080)) (node (lf 8634058123378647646346) (lf 675616914483101708) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129789599792) (lf 8781650096957661364312) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 11879456905) (lf 109958679560216) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 8634031101774372962380) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 7674539171474529533974) (lf 14698586323) (lf 14698586323)) (lf 3326231)) (node (node (lf 85231410240267290920763402) (lf 8412697168098940895260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 1053967664244621398) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489179290) (lf 972862188887408666) (lf 122060489179290) (lf 122060489179290)) (lf 3219847)) (node (node (lf 88521290514576) (lf 918833288486420532) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217785703672605851654) (lf 7453115184498247565320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 8191327239711350259754) (lf 135805726941383) (lf 135805726941383)) (lf 98964502642699))))))
set_option maxRecDepth 524288 in
private def p30450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da055c083015502a604180a882b701840ad4197810a065a0cac0850329066e042819a88270194209441580ca105275dc3d91d753a2e0318e8a9eff06d47bf4fd185e23d92391c72305153f3e358868e9efb3df40344fcd80fa043c0d0817e9f97171401a4f91822e0576030815c82bf01840af4f7f81ee07fa0acc06103b2056279cc2cf01de0be2392cf390e493dee0e6805b06963dea20bc065082d3c4622084ee8ef707742cd473b9d8e166a39bc7690e751c6e16c805b039a3e4438d8f108e3f3dfc38f471b8e361dec39b47598e7a1d62380c77d0e013f26188868e9f8f076406e4fc58d5a1a3a378c6ab0d8915b62b6868e849f016c12740bf8de202fa7e1c05b06963cc27e0c1071f7f12e406e4fbd89f23a7a7ddc1071f7312ec06e4f2d9e5a02627dbc30301b93ed633b84dc8e8b1d1436a4fb38e061d1a387c70f03f13e5e1e98f969f63162c5b54f319e6202fa7d7c2d31e213eb60838fac8ea71dfc3a94fad810e0b7c06e447d811211f2375c057017e1bac3be86d500da00147894f33820607fa3a4c0bf1e66054a377c0bf0dd61bbc3be877b0daa1d24035800707f93eae1ae83b4890302242404fa980c60b8406e4fa7839a01f47d34f1f86963c7a7d3c11106963d5a7d2c62f0d1d3e8e359868e9f3f128c02b83d31f3d3e8602b8f9f884e0ffa7cec75b09b93c6678c80be8deb1bd405f4f9b817e1bac3be86d500d93e6602b816902a53e5e31884629f2b10b4367c0570d9d3dce0b48f729f271bac05f452b8a561a3a789cf13049d3e3602b8f8c9f230df41d24f8f8db21cc2038c05700e13e3601e80689f1705a407482cd1e3d3e2602b8f289f0f015c01f843700d53c7e02b8f3d0ed21c7c126800f000a3c7a79ec0570dba1bf479e4f319e62094a39cc7750e713c8637c87048d9b005405f8f210d991cae3b4872a9f0b01840f3815a9f03073403e8f808e831dec3a04f83841e0b0a3a7c73d0e9d3e061d2817f0e763dfe3b487089e5b3cb405f46ed8dda02fa791c37d017e3c8c0bf4eaf817e137c75786ea9efb3d640fa4f7b82220542144c37d05113de627c85870ae13dde2c38bc09eeb01fc1444f7380ae03a40e281f502a21c3e37c870e8dcf1cac3b486e68de71bcc05f4ecb86220cca391c7231d960be27b8c6ab1edf162c3634f6d83c20ed27b5c31307360e0a7b4c31107053d9e27b868e9ecb12f406e471781ea1c5a784c0c501963c227b1c06103ca0d540ac4f6186220cc27afc28b017e3c843924f5d840e17c412a4f5b8ef61c6a7acc70f0db31dec36c4f5780b202fc79981549eab03641da4f5380963b12371c77f0dc53c3678682fa9e8b01fc02d82071e8a0a2c38c8f518efe1c92798cf310e353d3e02d8f449e5b1bac3be86e08e2f020c02480a88da7012402581bc8d971c5c38f86cb0da61b543a68f2c9e9b1bbc05f46cf817e1bac37786cb0d9e1b543a48f2d9e5a01b27a5c0bf07fe1bbc7a4c77b0e913d1e38f87690e993d16103824e9e870f4c29684049e830374014815a9e7f04447974f3d80d2000c0a84f3b812a0be43718f398efe1cba79bc0891e6b12dc06e4f2f9e5e02fa37cc77b0df13cce37c8f318ef61bba797c6f11d820542399c6d30e653cb600383fe8def1df437b4f2b80b200f407481691e5301a4785c0bf1e161b52383c7750e0d3c6e78d87169e4f072c0a84f258efa1c5a381c77f0e051d163be87449e471c0c790c77f0dd93c6678c86f2833302140cc46fb8df61dd438e4f1f82a201a478ec6f71e371df436a4f19849a3c5e369871e9e2b16c43194f138e3e02fc36986f2833b02140ce4f11840e09320cec11f03393c3e17c8f0d817e1cb4785c77d0dd53c2602780a89e0f031c1da4f058d421b12781c6a90d893c0626684949dff08f47694efd810a067210cc6a10d75085e10b82190d390cbe0958221065d3bee0f885a69df3027424f4ef782f206a277ac6a10d8d3bce18c833e9de3036c2cd4eef842600d2776c6ad0d8d3bae27c8570869f053c1a74ee9824e049434e4ee787260e5419382a09dcb00bc01885c89dc707f404e81ba9dc31acc2a08edf829e14ba76ec2e9053d3b6e17382a089e311bc24a44e789ce032427842118422083c1cb4ed987260e5c043820f05d20a8276bc3390236050a755c3d91d553b5604484bf07b21202769c37706792c6e58d8ed30c26187c5904ed3964e185458f4b1b963a2c6c30c8b189da33b44621842518713b4621c8c47085230da767c2fb1d9b1c5c765c77d0e593b2606280c90b293b1e06480d903fd10e621c84231879103e032840e9d8b017c07e80769d871d2c760c7750df53afe18d833c9d7b033c06a803484270844109869c9d77019425f840e9d73017c082844700ed3ade26480dc99df33d4668852919dd3ad62c485a89d67045c0a24eb1897613ba757c77d0eb53ab6172866e9d57022425f84788b2f08f42f045938b2e03642c94ea589723a92754c05f0972110c2084ea78972110c2074ea5888613ba119c247046600d2751c6a71d43156435e4e9f88b615ba74ec215053d3a6e22d86369d331a6c34981df03c20da274bc45b0ae93a563018e8a9d271a942a386bc968f3a4c5a3853916f13a4e29f854b16693a4635386bc9d1f140428180349d1b1af434383309d170854173825e9d13161c743c4f90add3a1626984d71629) (ReplayFast.packedGroup 6 0x32c0448087010a207c415859b202220642bf8647102e20742c486511c89441627b8512a20706840d18c609f0f3e1c880cf1d02a143fe14383808437086c10e869ca1fb0c9c87dc69d043a0e5a87cc59b018a13b287bc10709d943d604084ad0ee143ce16c81d51e9916462cf8590a1e3040c877c1db01b943b608190eb83ba0372711ce23086238d2874c4c70829439e16f82b921cb083c14f50e3809a01da870c6230c3e2b9a56fc6190c3a185456f50df89ee15c22ebc61f0bad43762d885d4a1b7433c06e8085072d4366243848518c5410e82183fca1af31ac0b68c50a1ab041407b8c688e8b1294213874508053dd61568f74a1a7014c0a44f75812a1b9c7ba50d18c06097a867c08705d20372866c6451da9432e0758068a19304340888c528e9301643a44f21839605fc7908152a18f0324063866ca18b0c2404f82c28e4b0b2c17c87251ee9430e25985e707fd430633b82fca17f077c08f8160a17b0e3476e50bb8c6a42e61cc8281072142de34186c2a16b03e40564df9850e19446fc50b3874e0c841c850b1814e06fa857c2e3076942b624285a4a15713d429a8512a15316bc2e950a7846a0cf20a5c1190329051e0a5801b028d227e32886c490ab215444f50a589fe1462851c0fb09d9428605382c6a13f1a642ef509d8b12169a84dc4ff0a35426618d8396a12f13fc28f5095831e06f2849c6a120e9424611e8344a11f154c35e48778d2e17621a0c3190681215642a8876a11b0a5c1cb508b8ca218da844c46f0af5228e0c7857c90ab215484288a2a10f16242b950858d421af2841c5130d0a1af2840c13d0a3d41fe2de85bb006941f629f86bc90ab14fc42a507b899a169283cc4ff0af541de35286bca0eb14cc35e5073827e0d0a838c133035541be29c86bca0db0a5c322506b8b72176a834c2970721419e1888386a0cb083c1505063810201ec82e506186ee3afa82fc69f0d79417626a848ea0b716c431c505989ee15d282bc2e9071a3db282ac05b0e9a3d2478b8f4d0016093a829c08301ee0372771cee301ba020c0dd470d83ea1c3404a46e38dc61d1a828c3d3085a413e1ff87458e8a01b2826c1dd020a3ee2825c0590a5a3d0c7618154874b0b3c1d25049807e03ac21b806ca08f16fc32150458de61cdc1d250438e8a01aa820c049015540fe17284bd0cd5056608f8158a07b077c08f8194a07703240638ff50b7e19b281cc6730bce197281bc1d10696054281ac11903ae06bc0ca409981ce010c2458098a06706540cc81270af53c6603e805b05b2073478c50318a4e0552817c1e502b53f2e2e38fcaa05b15a42ca502b8976166a814c0310236047420b90278bf217fc34e4727840e0b4c1be828d0e4e3d6c1a58faea04b0f741ed869c9e4701fc16a8f229e373c6c1274f7b86963dec37d824c8e731ce47e94f479e8e0942811c319067940862228076a03f0d1c0af501d8b72176280dc3050e2d3f1e0308fc6a03315a40c150178756037280ac2e303d23eea75bc1e91d6d404e0a2814b02360cf2808c66f0cda16fc324500f8b46136a806c3cf07f93f460f280611fa11c36371870ca01700e40d18f7ca01313247fa5007898a105a802c2cd0bd219d432e4eb785e23ada801c5b90c913d1e7a38402a00313142074fff8972103a7fec5810b393fee18883809ff30c4c1c14ecf859a17a433a8ecf049d3fde29681549f3b1dc47ce4ff585e219ba7f9c02f04913fc609a822b00693fbe0cf81429fdb07940af4feb8bc6105a109c21304913fa62f68f971e9d3f9e2f683cf07fd3f9625c84169fc70bc426380dc9fc300bc0ad4fdf805e048419f82489e77070c0d0803b1ef91c8e15682cb00fe3cec00287229fbb01fc15582050e453f6e08281fe9fb301a478e8f269faf0c3c1984fd5859a3f06072804105623cea7d3c11702b53e860b48f2686db10642b3436586ca1a541b64f9984a63e5e7a383fe8e470b2c3914f3b80f63cea796c07b1e593c4e02d8f129e63016c79846cb80ba1b2a795c1c51e550a2603f82889f270b3c17e4f8b81023e5a7aec2d91f4d3d1602e8f5c9e8712b47a1477f80ca3f023bec1c51f311de60e28f8a8eef12947d0477585a63d1221cc43b087101b602b806c80d3015c034406f80ae01ba035c05700d505fe03e817e849b016c126409980f60262145c07f0515060603e8180830701f40c1440180ba10021ffc05d07fd025603d809488bf020422f43fd80ba0ff2202c05d0809100e02e840284a3016c128425580b60952129c05b04a5055602c815482a701640a9415180b2054222ec08108b911860408460812f01ec04b448d89aa1232146c07f0519118e04084628ee31df47c9476f8efa1dc23a8c77d0ea11cf639e87788edb1cf43b7476b8e7a1daa3b2c73d0ec91d8e39e87628e871cf43a147698ed21dda3b3c7690ed91cfe3ba87668e231dd438847158efe1cfa368c77f0e29005636880149efb03a402b8f7c9fa70df40e682d507493ebe02d8fae9e4f044402c8f269f9b070c7e64edb810e3b6a76ec0871db93b5e0298ed69d4f01947534ea582023a9223cc08908f102be04180ae815b020c0564e9580c63a5223dc08908f511fe044847e84bf018c12f42a7810e0a9a14fc087053d0a8604382a08547021c1514e9d810e3a72152c08705491046032841082c301840b0407780be)) (q (ReplayFast.packedGroup 6 0x3eae03280631eeb16dc3064f41826242aa003c6db0e96109c1fe800700d53c6e31f86410c0d0e960e383a49bf30b3478946cb8d96093a6f5c2a71b970c841c94d6d83be056a20ec3cf083a0ff26b4c2031acb0b6c1274d638a3205226acc04901ea01da6abc01f004e00b40198e8f0a39104626384109aab198c2df86069a370bb47d547098192031c33846e586fa0ab4372817f0006003c68d46e58e121c1c39586e50512001404a4d3d8ad6060a68dc2cb1ee934160e5811102a933ee1dc839099f30f8434e4ce385a6095217bc5f1010218c41038f13049e1dd439082f70e7a197266ec0530bbd335e261863b07c211ea503c17708aa15fa4b8c28108aa192a4afc15b06dd243e22a863291af235c48788bd026225c2487c12d0266243a46bc8d712be04bc5034cd580c23d020d6c0930359334e35186b89997187c10c4ca3889e3f942294c998d160cd264ac3eb191f16c42e84c8b8c3e174c34186ba9913076c8674c7f902e1a2431948798d421ae2286c6890a1a1752439c1bb0372013c056484f88de1272421c5b70bb120ae3288f14902f16242b7480d8c9e16cc31947cd814e0b0a3c2c45701191e0e041808704860b1222bc083010e33721e1c23505810a1611a834485073c6c036408d8786023440b417d9be632cc1568e0c812304bc6b3408d8f060f0c04480870fc61e14889886f101620e404687cd115102363c183c30f0a202c41c911310de1f8c3c08089010601e400c8087005602148018893101a1f540de813f0ffa09241118d631932372c6d9817b02fa02440468283050a115a406c839010602140498179191d202e044808309391e163c187e30f0a0c4c425880b101a22a488790fe903b1ac42d9868e901b022404386490b5a16fc34786b11141202e044808509e613dc2c0886e90130c4c1cd90fe90070ac465147d9811202142bf47d78fae320c2428c7e8faf121c2448d3c8f7f070c80546cd87a61b323dec14f1a591e3626a85a48f0b204c3c1c783101a20ac1e187850f061e343df91130f7a21940418087010a05e41898d69191e33f415682af1ada358c1c1834b04c235923e2c61f0d751efe3c2878307861e343df87c5050e0c4c04180290032021c1c38ca3034a051467147c58f06033c0668089010e21e43e0c6470c9216fc33747bf8f821a9c83787c48f1b1e343df47cd850e116c6f547bf90861e8c2a98e9110191e360418085037a04ac09f8ecb0fd91e0e3ec878d0f7e1f3475187828f9b020c04281bd025604fc7518ecb0f111efe3c6881d22351ef606780cd0196022404387d7076a40443e7839b0c8e37e43e6478d8f7e1ef488388030f1a020c042880903da06ea404c5a70b0a02240418085037a15fc095910510151ef60418085037a04fc3de47d98fb2213c4019113101605e47bc8808909f1f644278e910a7e20f2427c313222621cc1c181791d2214fc4274873a22632240bc88729913444c439839b1ef22182639c5891ae11f662a58e910a961af4352880888b308f42ed43c38786116488887858f0a1f623edc13106651e163ed8ea30f09206604180870585200635386ba8fcb0c3c3d647c7861e0cca3c8c083010a06f222cc3c308b21e4440047ad825a0cca3c8c7911d46206222cc7ad08b11ef63f291171d951eb61e38c8c88b30f1c014801906ee050c4158089010e11643df87bd0f061eb43e382870f9a400c3e487e984463d823e3c783005200640a180870f8e322466547c78f06033c0658089010e1fa488987c718e63414644c14f0f8931ce0b18d1b0ad6165468e47ad8112021c04287ad20061f341438cfb19aa058c6ab47ad8f7a0aa400c802b010a09243e4822319a635540b18cf888b300a400c837702860aa441580890106021c015808519220a1c22c8cd71ab231cc64481630f5a1e2480182490f4e088c645445986ee00a400c814319220334065808306fa0ed464a445788ae11643664d59855a0abc0d38d5904da355266bc083010a314c15682af19ae09b4669510d8b62174a66cc2871923021c8868c910346069466c4c91a21a020c0438c5b0342324288ec54b2105446e3cc88031d46210a882c54d2209445e0418085222b04ac0de51138112021488b47e9a2261fa43c481330f311fa6097812d0fd1444e3c187bd02621f021a7c6b3069d359e27a853b0a250f0e41383c31ace1f540bc886f10260224042857f0b02216c2c284f309fe212c3db86b3029e14ec2974d6790260c4c041808506ee1ff40de8d6182560cca6afc4f70a9a04c42894c8d810602140dd43c38106021488987d506ee1ff488d91150fc632341e181ba991b02240418087010a357c1118893200622a41438c8d0562359a6afc083010e02146458d5f055a358288dc3770ffa44661108f60a22f13fc2c051158106021c1625113a22644540cf808300520064043808506ee1edc0a187fd025a314c66982af19a944560cf808300520064043808504da0ddc3db81430ffa04b46298cd7055a3352889c7e30106021c88987e30106021c13682c2a2270c1416051118106021c881510f90260e6c45b510d8106021c0428c8d1aae069c66a487390e60e6c405505189564142881c3050585337611a82c4992b440c66e81a51929442e277849aa21316242b851079006152c406482b8052032c0b0481d8a963a4240bc0cf019a) (ReplayFast.packedGroup 6 0x1a3a923c39103c2065a922c0a50585490e25b85190a0213fc24052418d6e1a7291fc4b709dd290e7658333061e290a5b5cb9b0a7e2daa91ece8f0a3148ee09b8034a47316342b752378d561634363523591c23a8c4f75233890212dc24f523183e216aa8ded1bd176148be2c58b66a45b187c3108aeea4570dd41b24a2b8a3e285e08c814293cb285c51589e5245314fc74852278286147a912c0db0901488e0bb9066a443152c35f521f8a72152c5b9521d8256144a847c6a1211d486e27280dca433029c8d5520b899a1a02013c0272415485e1cc86c6a3cb47648f24b2f8a7e2cba90ac6a51709484e3468330a42328f48f68a2ea41f05240de520d830e06ea905c0d5090148262ec920787c21202902c3e10bb1472610e91c8a407186410c5201861a47a28ffc53916ed47f630c8cd2a3f7194c78251f98442177a8fbc68d0a2547d608284eea3e7161c2d351f1898619b28decbb5237a2e8a8f7cbf123b22eca8f3d1e717dd47b65138c7f148147ae59e8e89166547a60bb8392a3cf47645d851e59d122e3a8f1c30d072546ae18291aaa3c309f415c827a932b26540998b5895cf194432c8ae69a63053c69851df8b12162c59548c3826604c4461443b9d122ce221cc43b087147762c68b74a3b72f242c48bb2a3b313dc40b4e239c46308a884c4f7221141f6352907ca3af194489351d58c9a1b0a8e9c8790d7247463528a1ea39f0c1416351cd8a9646f2572cae515d923f629b88fca39704cc85551c9841e176a8e3c53920ed299e85587c714cd471609987c6a3873dc45c151c1848a177a8dfca3b1ee228628dec61f10f146ee3298f02a373075c06e51b784420cda8dac653224d46ce29a8b8ca36304cc19b51af847217822ebc3eb0bad46b611c85daa35708e41634c958c4232528d4c21505ce0a9a8d3c4410c1515262a4854b0a6a2b2a484c53f1211469618382c6a347144c8d0c68d0665467e175866ca33b3a444f7519b8a96153446f513d83ae07fa17bc2cb05ed1b9616786e49fe308ec7f84f23839a3c8a7efc1171fbd10a63548428800f03b400350c181e64302879c05b21e543e625d90f88b23129c2c8474581da1d12825c1d3209540e625990389ef70b647bd5029898e40a2391c0e50e4544c6266913c887f10b4898442b885610fa63fc65118fd34f60e78d3ca063074c81850e18c2a4382878c2e321e13c860888f209e7705bc79d428985aa0a227c9c0ef1f253e2e2558f8a9e8b0b5c7a24f4380ba3d0a8aac1e322a91c360f1870ca33307640ad4d1b83ca346a6b6c11f1ad942a630990a8a1a30bbc868509186ee42428cbc31b07213a761738e9ca307460c8c880aca32b01441245193a12e11f28c8c01d003e463e15080db08f546362f886caa317063c2bf5189831e461e2be869b072d461603e807f20cd460e06380c9054200cc23d518189920bac06e517f84460ada8bec18f22b945ee1908366a2f304c46b351778c3e1afa8bac6ab0d851bbe3778001001a410a8b9c6990c1945c60b4912aa2df1a6c1b5516d9e3a01aa8b5c31b072545a61e78400a2cf0aac79c504f89860bac31f866a8d97413c3654ce3840e338a17fc2ff049138ce7198e470c6237ca3cec3ed21b91e663db87990a721e728b2c6af0d4a1aac5f549039286240c1f68914a2c716347de51618c42186c3128bd4a27b109c72b4ed195ca2bac3278af095cb194c3288ae4887710ec76844398876311c21c8c4a887744f421d4adf8c26188430f8ae895b72b8456f8adaa2bf080c16c824ca08303d4820515d89fe15f28adc1e3029545662e18034a2af0e5c1da4edb842a3b6a1f9c047085e173c1f951558982454e2bc85989ec7047c7b151518b8a11b432150cb8076432a334c20d04bd199e33380db0cd1453e14b82be9d5f0b3c07986791d5d210629d85410a8e2d2241dd14f108214fc41d514f8a9614e4428514d861e1a3a8a5c7a10a6a1e6a6b2c5f11ac9452627b85108e1b15e40cb41a7834e038c386514782ca1ed28a2c1d3228714b40a94e579cae10c421b8e66a27707147be51358d2e147a899c8770a3d44c62129130841710642b3820a9cb30d2c3bc4e57a26a395261fc3471e6117d6101824c8853194c2fa420b841610a221fcc3f1cae10fc72c4c3f886a44ca215c421085a10ac730442980ca017c89d8439085230fc61b4429885210ac623513ba28644ec61f514380ca017c7688c4aa283081c789513f84460cda89ec42b227710b42138e769e9f0b4c7a7513980723f6261fc06508751cbe368872e987330e4618841f1895300661f8489180144de0c78dca8f1f3b2c3c75135887a3962899c4371cd5183e34383328877183c21d843d1cd5183e732843f1ccd082e20c860e8413082c104868ea263107c617512f8b6e176a896c7530e3144ae16c8f1e8c1f035406184ee8c17183c348860aa253003420251278d421b0a892c46f0c85448e053849ea243080c6fc504f8026001482745d18b5e17427f2c06100be3f9288fc6ab0d8d14560988514a2370e641b7511780ca018402f8c49181614a461d510f8d52441e32986c2a023308c0b58c069fcb336c7f28c0300c2017c805c163180d3f960308cdb00be303a66dccdb02d205bc6664cdb99b60594684415584aa1bec0aa4c1182d2366a602c06100be302c60881631809090e121909f0679))) (q (q (ReplayFast.packedGroup 6 0x2f245a6d085259214cc34b85210bba04ac8db4b3d8ca6186433d4a718c1a18244e1c4c7081d265643b92c8876702241d984c122aa16644c6c0d703d23b9a1d9c32d0765205e21d8b4087670ecc4c6899522fa115440b89c31d122eec9148a74938745f4965847f07be147c09587c714d5205e22a918f0c72205c32892cb0c6611fc2d6868b07be147c09591f90669205e5388bab061e16dc4e146398b12421c40b81770d121a1431c86c7161b0a049564995a2fa2652537c44d13330994305498da2fa0ecc4ca898d17a229fc353830f0d7a0ccc2998991825614824c6c45513220c3c4cc898c94db358428f4999861e26644e1d2610bbd264653d899114d9266634b90fc932b481485949918ca2422c232863305020e64344839502ee15d24c6c33308fe04ac1ef851e931313e491c495b87220e4c76d81870316257a378c6510de1119632886330d061b121d9c3b3132211945378989131a270c4ad498d88ca26441d98a6f131226544c68223133204cc96b83350a9647da4ccc999239a265a4c6c98d0266496a4cacbd9132a088c19a868d0a26152c5f6498993a226248d88bbc94df2d645ae8b4d19962d6a533c30f139528ae04484bf24a2483c06e49cb866a0adc04591148bab07b40dc43b388ca2ec45cd83b323060f7c451899108ca11548f385d513962e8c1f68b0c93972f741f68b2487672ec42328b9b1396063c8c4925d08ce15f434d839325b20ba400e8025241e322486d81b9076604ac53349cb88aa11945d88b9b1456476495345d59322119422a89cb1daa11542ea8b77176917565d182231fae17548ec8a6f167a16b49334b9b96ba2e6c0c7857d24fa2cca8f2c3991ee12ec64c88bb11791472e34b86089397272c4ed518388fe460c8c449c3a396270a5d4c53516a7162c2d24aed89aa024c247499188ca2bb45d4899116a6265c099927896a72d645ae884316a64a348874991a3ca152c8f5899124b226624c8c879250618640998843132147ae4ca9282a3cb2d648f28b5c97532bb42328b4513122f2409991ff25052e6e22a91ea95db4a2c2328aed08aa210c8f38b9b167b2cf48ec8ba8967b2cf46458b52a3cf479c5ac51e58432421430c854b10862d4a5cdcb5d145747945da446588ca13fc28f812b14562e6c96bc9d9227e2f6a515c46509fe45f4515857ca51f162c77d4bc78b162e32515c4ff14552ec65e38bbd19962f2a5cdc46509fe4b225bbd2d70d1213e45bf89c304461752232c46517622bb45bb851f176604ac22a8b9aa37b161c5c74b9b93b22f6c5f8822325aa0cd25bbc455176613cc96b4aed88aa2e6c5768b76a3431aa4329928e991716248874bb19792322c5d88bb51f63210c5d4cba90d52194c7d886c2991721dc28f812b08aa3a245c784552342205a576c4f924722f2a56ecaed0c3e189456e4aed97b2188c5764b6b82ee49ba232cc8b08ca4b2422a84f325ae2dac8de52d79d12205c5c752cb90ee48262ec90fd8a3e1a642de83e125b2120408c80d9096e4b6c0cb4465a5ae482425b849f08ca032401380892596147c28c804f0a66417c0548137036643f401a52cb896e127c01380890d2e177c028822d1d1d322e5e392cb13a22ef41118c8aa5eb14cc35f52f38d4a1aea965cbcb0d424b2a978c04f01514bbe2c486c694f349d453c41a983e206a2976c5670a314bae11192c4a45f16249174a2b8bc24adc51552e984d2182a973d18f17a94b9635a85c30d394b8e02780f901514b862c6858916f54b7e76d8390a5bb028c24f52db893e06cc28f52d9872e0e4c17482a0a3a31af435091d0a5af11fc1ef92c8a5ab1a3440b52d38d421a945b852d18d1a4b12967c6a325954b3635186a517154b2e43b92caa44b3a3c9655205a40a489495852cba0ea1462964c5190a3e14cc095860ea58f1a641c852c5a57a0cd2961c5bd045a176a307c60f0d794b0675d860aa57f4214746822313a94af6095851ea5772f448c78bc2a57303bc89052b789fe4ad6029851ea56714fc5994b5196a24a5c4de52b1a3920a82598cb3116854abe7448b36a55b0e641ca490ba10a15644854b318a7e2cc2955c4f9166d2c4627a8b6e961b2c448ec8b0ca29b16c48a689a4a55311548ec52a7976649545cd52a58cb24a8e35486c2a54316345b9526d84ba49b2286c50d0d1d4a7e1118e8ca53b14e45be50838262420a94dc5871709272e4e591d913a12e8e5d191d917794a660bb8394a52f088c88652959d122e52470c12f11c14a4e34a86990c0d4a462968c6ca51f162c3614fcf861e3f3a946c58b16654a2e0c7857d0d2e1a6c944ced90bbd4a1e34c8ed8a50b1ad41b552838a261a3493283348a9f14e42a78ac0a5031a642ec52678d6a499a93fca7d24ea274a93ec69b24f71aac2c592170725483e04e920ea363088c8d85279a1562e3293bc051015d3f161878fc4a4eb088c7eb52738a1e43728c8c3df19f1463e2d986590c65460e8c791912306063c907527189860372937c321074e0e4a936c6b522f5463e0178031231d49ae02880aaa4d31f1c53e4cd38c2a334a933c25d0c19499611085e0a4c703ec055526184420cc292fc27f20820b1a92ec507032615f292dd0ab16fd49660999082a4af13d4288c3ed0a2149562a59084a4a7162c2d3525187b212fc23d524f8d360e4a926c239057d492e187924989f2) (ReplayFast.packedGroup 6 0x130423d4027804e0052022c5852315009e0c78b76802b00540138a27045a280c8e38a12804f08b400a8045141e009c4fe8a2f09ee28e450d8e9e808b0054116804506a24a041168027002a27fc4fc890714210d465059255147501161168a05238e285200ac027002a01141168b3f17762ecc21d8a7316220c3c40e835088770c845a6835190862eb2022c04506a210ec27b890b0a6a2c2422d91d91729242e58a8bd125c23a7a21dd1b317910d460228351087648940bb91bd0642474c22d91d9252910ee58a845b10864aea1a8d14917922fc459191ef0b1242b2022c22d16922d6c580845b255d005600a804508760d42442c60d0b6b0994227417f9d2205fa21dc54b0d7a1a1c932833086a308b4022890b168108262a99082808b08b459d91c716c90056013843b002a152c0228e91229208241a88a8f08b63a2453543518a96162485691d88413152c748908514a50116022832109ee46f40bb91091ef23a5c5c74045864246f40bb91091ef22c2a00ac5b51606293c27b8e9700fa067c1bc8b050aa614e47908045110a29fc18786a706a20cc400a8332808b3a5c03e819f06f21a84530830f06a20cc4199805b002b08240228014960b3a448428a7e949f293c57f8e9096070c842da84f724222c5c8428aff8a722c122dacbcb23fe421221dcaff0b6a08b421d8b0308b618e452f92091d212c0e52d92b31d2110ee57f85b5045a2c0c22d863908752c0e1908b5d0d4216243638399072605dc7bc8b3295ff16d41168aff16052be629f8af895ff2bfc2c492a510862bf22dac22d15f62d0c5a540159d3e1a3c74b81cf0b6a043c00a4b43845a2d1422d918f10862d0a8e9cb231652294431c86ad0b120c3c2b6862f0d8505fe8428a74802b05fc383801493ff474c884905913fe116c51d5233837206f407b80aca44b442482c8b2908b62fc2908d1d31d2d483e00f80a3174548262ac8918a3ef2e7c27b8b48a2173dc47768a68956b17c46fc4027804e4a2c0c7898d156a166a4c6c0cb13192ad625d84670929153e04180890182033c885454397de0e4214cc2990a92155448b8841166d0a662a1854f0531150e5968b490a862ad2431c40f0c1514de042802b25b10a6656b853716f5009e11680271086479c5d1808301460a6485985630d6e218c02f8ca290c72e8c8fb80830146218c7d84a8b8d421a9c3518a8aa40b49bc1d3818723fb056c1b24299a562034c14c8fb0a3ef1a5c34d85090bbe062c76c4027804e479e2dd85d8804f2e8c04180a3013a009c24a84ef01aa479a013cba30146020c01391e7a5863ec28e9c177237b4b648e4839696b3161c2d24b138b66193c31a4a6f8d4e1ae250dc587143908b64a9822c93f713042cd49958c1a181c12d866c8fe3135c2d243b3876628a42c38a1e8767162c2c48a12845b4a041d98995226604fc8de88d5027a04dc3f885190ace474c50d8b1307520e9c4fd8619045a16dc3f98b58845b1a742ee86b71db20214116803508120f8c23e91f1096e29ba589c13d026e0e4c0428b130bb1286e50d8a3f0d561af28e9c05f00ca030c06a91ec962716f42dd85b716b23af420b805f23ed1fc634b8b130fe123568e688d50a8e28524fdd1d323791fc6899869b0d2e1a4c27983b3027e26544fd91e7239a177476c80850fe147362ac853f11a11fc68f591fd239a3eac3f849fb944227ec74b8a2ca3ef030c8f6c4ed0899473611691cca3d7286c74988dca3d3076c0dc51e7947a28e451389fd08b647b28e6c23f1d1d46f651c8a2713fa116c908518387260e540438beea22b021404383948aab156429f855511e93ec65f7803511ef062c96c455b91ee151c2ad8ac091ef23dc2a1891c9d3727347bc89c497df0c9c1948034974748cc24e4b9b85be0a82592c23f0bb92c1e1f18034932b21dc28f9209174612721d9c3b312a713fc889917d031e1604260898d0b35241e22d863890c70c9c2de869c90c3116c63f43b3960e218c4ca83b317762c942998521027a254c29985190d2e13cc4838b0b10ba218474b8e8f02ee08442ee49078b0e150474f890692a72e3c2a08952964b2c945ca85871d1213e47bc845b02ee49bc5298ee1120d2c965f78b2509aa3ec21d9c995076612745cd8e9b21fb161c5ca4b9b8146020c4388b9aa17715644944fb1a37a169279fc0591e7d3c0e29f9084969b16cc32c90bb1e052c1e5838b4d10c62edc7d8865116de2ef62c59174960f2d3443183b30b123a6c87e8639254a116c58386510d861b243418685073218d42b88b1f85024a62583cb1f0b6e2c1c2ee8f79044205dc5de50fd97da43f426a8b22a1fb16244af857102ee16a42d281ed0a6606e428c812b0d360ccc1c98687242d3a6e24a849d099a169429985190a421a5c34d81b3251138c62ac891a9ac338c4712848919612f7635a825d0b6e18225ecd1e90ae129b6299852092bf13cc3468a6c90c7218c4af8bd0977b3b641868330974706cc5bb4b1382ee4a224afc843259e2f12431cb13173e218c5ce4865874e0c844af48638d42218c43282190c322e642db85dd047e08b49124b9b8bb22d6634b85bd0b7648ec28f4b1396b20ecc5cd8b130ca22e8c5828bb18b1a45d25d1c65108b63a6c232863305020e64344839502ee3a5a589cb1308b626245bc4b9b893a2ddc0d9913296ef176494385e096b3)) (q (ReplayFast.packedGroup 6 0x3b6c31c42b38ada47320bfc68911ee0acc4a9850d135a05fc859926f1db6061c43286b50d421ae430a861f1755143615989530d1226b42b686890566254c30889cf16e21a9435c92750c2a29d42868bae8c230ecc5148a2323ae2892159c689092e0acc4f7908485671a2424b856d11ee063c937839325b20e5c00e80250566184429f854b136a49d452a46118c22063c9378e9110f2187c4d446119db60a041d583a90732263434b86930c210ace0c78281056528ae29f919b140127be29f854b165526d629f854b13691846111818f0d423bfc363868b0b0a162c2e986c50afe185430f864d145618445c349dba0fa2dc2159c3991dea161415991be937b088c483d2bd066d1a264de8569008a15b447b8689216649bc76d8177030e219434989070b12276c74d857104464b424edcf791439241e7bc8b948d1326f42b689db0d1205dc1c989070732162488546898ad21a244f78223138a13e47d146898d1216c49128b8c93df15a47eb9228920f15b44de89db072e0a044f785b1120e088c4d58a61138927be4ec8a671519241e4ed89071fae26aa4edc9ed143a272e2c384f91dc2237a4dec0450ada23dc4a989cd17662dbc4de8a270446162c93d8187139629cc8598edb10ca1ad49528bac939716c490049bd808a254c5dd456d8f3a011424b92550ad926b629f8e308f3b04fc93c4751847608ac370ce8f0a3d196e115823b006918be35a825d0b821024306456d808a125c91c9084892f011424b856d0c5e42cc76d88f70c730dd4902462f8c72152c317865b252e29bc4f7465b8c5e187c51f9275152518e64ed8a8f24ea28ea317ce91135915b624b80451da648842a5856d09ee0ddc90e833e8adb187c5dc4497808a00544de8b5d092e28445a892750c2a297c5ab850d874e1ad41ba917a892f499c48c8a5f0ab21a9c35c861f16c1117622a856e87df46747488e8d13590ace74b857e808b00540228be3177e2d3c5ed82b30d360c341908a830d5a0fbc5d284f70c723e9458f43ef95062f6c451858507cb10ec5ef42b3808a00545f18bbf169e2f6c1598ba50c722c7c317856d17050ace0c783930732470a022c497008a274c51782b304460c847eb8a7c856723dc0228497145e2f242d88bd1056647dc7e28b4d14fa2f0c859926f0d6a3b6c0c388648567274c111818f24de0e4c8c38a7c808b125c909804513be26844ec85b105661a6c19089ab131a273427b8fc48567277c15989cd0b1227fc937839307ca26aa159c9df031e49bc4d5898d138a13cc2c591e2808b484c24b804506420c3434d82b3160628e44f685b10d5a26347b38a2685670c345818a40808b484c24b80451f620acc5d98589221205dc9378393151a0f961cc8eec85673ec40cf837907ca42cc14083ef0f3a0aca1f7d26f02ee442451343e58b623ec40cf83791396088c3ce82b3050246cc539830f0d5a143419a42b3844643741f783e507d616c482d863522fe0acc328865b01ca025c37086e90e021d443b1845d09ba162488485a91f9a0cda4e5c9ed144e162482c4045831e49bc1c9839707320a04483804514722a3411189ca808b063c1cb828107260e648308eff20b61a1c22a80450d8d41860c7839307323dc450e5059887628f2483ca4114ce2a523cec9070f3a088c5134fb194822eec6af8958992b1a6c4c64497a426486c8308bcd06363b640bb8ed3173e2f244e9887f17a214dc3288c9520b2496456b845508b6184c1bb822b04762c545e1833f1f6206cc2e08409092e0f8c27186931329499e18d88f724cd486e9098ed324e60c6c90d906113fe3b6290dd2131da60c6c93c89330256486a939cbbb063649cc93cc377067d49ce095910512b149762c48932a4272d244dd925d141e49d452e921324dd461e1cc89cb831e1ab418789cb0d8e0a042c29186a4bb2d245b1831b11ee3b4c59f925d14ba499e85983711db6481292ec58916b610ec5af513f8d5a4bba769c31b031e3b647694a639d2241dc5314e8d844644fc9398e8ca4b71a0c2e95259a21a19f41558b44a44b3e8c2d88f7917653e8e7d19224a427484c59b52579d22278a287c22321ba143c19b45d582ee17542d3521382ee063c909524b8aa614e448e52398ab22422914ca69244b3de4539521ba15644145b752139ef22cfa8bdc32125be45ea47bc02f11ed4846355924aa413028c0df51e38d5a3bb4347839923c548061878fa309e64b12533c22314cd3e8e1878fa2a3ff088c85451ef8b0a1b1a8e9c32925b146f629a92568adb1aac7b88f790ada0e6490051b38b120e441cb839902ee1b1c342c6850ae1452626a85aaa16f15042d24b1f8b1242dc58f50fb8a9a04c48d14b1f8b121b24884863507322c7a856c131066d2db62c4858b16d93c8635583509e0319445a24eff8446272a48dc5890b16246a74fd0fb25b13a5e22a905a931b063c4518581131a27ea5bbc46b17dd2d969098570968b16c431a4b43880e0f8a58bc4c10b292c46271921a9607088c1984a7f82621f1a530c30f09f23e8a529d025082d009e0dc81bb009e052200ac015004d293e4fd8580802b00540c7831b237913a606c84e89437048c0ae4a1381b213b2501c4551e01005600a831b1dfd27fe2c489f982ee437a4f0c4f90b0e3b82485c399237520764f09229140110ee32886ad0d850d4632886c2845b) (ReplayFast.packedGroup 6 0x4400190429dc30c2418080dc9dbf08e48974ed3809601da751c1051ec93a6e27b8e8d825e144a718c2e521d911662db8458964b1ad47d585b70c5e2c944f44de599ca308c0b28d2a9bc7026c8d24dc381ae03643364c399c1237346578fd51bad10ae2158c389b7339f4734842d189136ce3498695025129c635a825d14e1336e07a80ac8dcb03943724cc386ca09842ed8cab8d321a441b4421f84ae087a4c6c6a113193296300869c993b1ad43064c9589fe140c77e4bab823a06f25c3c1d71df92e060df81bb0232434a5bfc3251df9091e01a818b230508ce123823296bb06fc0dd813516b90d661ac869c96ef374465982af1be52dc666d8c0f2016300a5b3c3fb17292d86280851e96bb021401a4b51810a021c1cb48039bc6200c6d94b3b9bde38241568cae967307a41c94b2f965e379465582af1b852cce70c82ad19852cbe59782ab05623292597cc9d055a36e24dac18d13692cae16f82a2963f166c2bf4b0585be0a7a274c0c509d12c0e10782a4958f0c6c19f4ab983c23bf2547c28720cd29e617482a6943f287c4d04a6f87be11e2533c36b205e0d9a52dd2e116de162c5cf4a579ec22a8a49ac6c71dda24d24c6d1651319125e16a837d092d282e50589de94ab11ac24a4a3b8a0e063451d822d0b0128ee2bd857d08f6063475e4a2b9a56308c7048dd70ef23662119c23313de28aa516c6b513d21a72515c135067d156e552858b1541043e0878f228aab15542ad4a2586d6288e091869c943f27c41438a3894172fc41438aae940b04d401a49ef863a0c7c01a49eb95161af24f4c323064a00d2495d1df1255278e2c38b38910f47241534871910e21c42c3885c93a33a3c01a81370a35272e053849a93931a6c1b349358d522a22495cb2d0b1a2cea48dc91b1256163448e4929926a161c49446ef80ba1bba4e3c1890b01046e08d811d0d39143e350850e937f0c941b349b9813606ea4dac5070af926b635d8219259926a62dc91ac92470ea480b4913830e0e5247ec09b06120b0a29dc53b1225154634d85188a7714ec47e89228a77154429d8ac692272ccc48985451571269e8329196934b1acc344495b8d3642040c7895a93471a843538a929323063c2c0498d8d522e224adc69b22262ddc2c0495384fa438c13b46178c2e2f9a3cec6ab0f391a262c68688928f2a2c35c48f7a4b61ae2463c6b50c11207632d833c8f8b1af43a8c6a10d4a2e4a344c4f91dbd14361f6850c8c23063c01345d593ba088c51e450f8d561ab4534450d87d62aca0bfc4f7255501162a38b72802b05fc02280150a1a2efc5b98547126d14360bf8015008a2efc83b8b72808b05fc00a804517b6143429f8b7e8a1b01140bf801516fe00540bf804520ee2f6a1f2c53f0a1901161f28953008a05fc00a907d16ce2e142c491d7170114362ac891e87cb01140bf801507ca42141f7cb851d26251a1f2d21f165d011600a817f17c6011434d8321150626345d2858907c901160bf801517c601144a98ba50b121d445c142b38b0e17547bc417f87de05fc18d82b3145a27441908a78856705fc34d850f0a1a1a24308850f07de05fc190830d0d364bac159468982fe0c6c1f786110642495a308c3ef02fe0c6c517869b0a1e274c18692ea8a1f1f14308804507de05fc190881d0a1e26dc4d289c90d4e13dc8a6450f8a1e1a223e2c0450b620fbc0bf832106360c344f18a050d4e20747b38a208c2301141f7817f06422c121f7c17f0d361f141f7850d8a6614621f7c17f07de14344638321061a0cc41118610918f14341f789d90f8a05fc34d89bc8a1b0fbc0bf831b0a1a28e23e2c3ef02fe0c8418d80450f8a152c5058a5b24ea26e23e2c17f064201141f787c4903b32540bf47c59d224214547450d86423a444f44497821e3e021f7c7c507de125c0bf8321061a1a6c28647c582fe0c6c24b87c5239a4212286d2eb118e14323e2c49702fe0c8418d923487df0fbc24b817f06420c3458189b50a190fbe24b817f06420c6c515881d210a0fba31cc0ad0375125e0bf83210d36263424b89ab138a27342c384f91dc2233224bc17f061a0c6c19080450d36263497589ed143a272c51342b3937e256c4d2417f91ee05fc15989bf1d26232a159c8f705661f1424b86392109256e748854711951f1647b817f16fa1a943e28bce920f17048ac48f782fe125c4a98b9f056649fc159817f092e274c1118bd1120e4b845bd88f712b5241e349890691ef1aac90b475189f248dc1cc8bd88d1349d452b4497892e01140bf8688892f0114159817f257d0ace3a882b311aa125a3cec4f90b1a14bc363814d22351d463ce875090cb063c1c94751856605fc24b8689a4962cb42a3890c892f125c84282b28a6f151c49f4497892e0acc29b88d50a6615b609f85208a6f125c159817f253a2d2a24bc2b302fe41dc5be42b382fe28bc0bf8045027e0d0c43f85370ea105fe344856d056605fc24b858910ca231e2ac853f118d219635082230d8e0e641c9833102ee1a342b844978d1215b42ac853f0566125c46386398a66088c4c883368c233a444d3456d8d1242141598689253e41dc4e3450da0ee3a444d142b38d120acc344856d0a1a41dc50c450d82fe1a242b686110b12475c47b850d13d63a8c46e461182fe15b4308926f02ee3de450f46118ada48d4344450da166)))) (q (q (q (ReplayFast.packedGroup 6 0x4a6666a836aa1330c845a84fb387361b1a60dc089010e1922609c087010a4262452cf431f6634f23efc7df114a0a1c40f4bf997f2304c1588c1aa52f00cc018832aa22f00c42828581222e15ea94ad2950526150a94ac0350326460a4adc18f12b606ec1e08392a51b021c0449002a5170a5c8a782c501f202aa944c5bd0462177a943c46909294a0e1788644a4ff24f426a8904a4fb03f4871527b851e0e4293cc68b066149ce0c7926ea4cf03cc17c525b8aa6234292cc13313f9495e1cd8eec9577154c47f861f11f12ade55b861f1575250e30c8942a4ab237c1118944a49f152c2a98938a47325d40988962925325340988a349237246c494893e86df1ad41b752358d5a0e6c36252298b7e1912912cddb1a5e0d2c7104f3585ea3cd2910c11b0069486e1b3836b03ca28940ad515b8b02456c2bd521385260e5a902c04f006a04dc0574e31899238c2900c46f231547de26484c1208d2ce60f18b38a3cb00e442e51e38396070c0e78d0a9813015c02c805d1811449e019802b004a00742a14cdba24e3e32024c04919b50e061cd83130701477e32886349daf014c76b814303260e4a8ebc119023a15f28e6c08705d63a8a8e4d1bb12b1470e16c8252a37f11ac1f149c98d2627227ccc5ed05b23e626b5c07f00fa35aa8d9c63f05414636259918c81c3038403651ad85d60a9a8d2c4b90829467e1ba825d04ed46762c486850d85434e13490d2a30f224c3f182230ff945fe01e806aa2f70bc43365011a02205cc0b48d2aa2cb00bc0a151598236050a8a6c21b053d40ce0f0838d2065451e2b48196a2730ab416582f8a26b086c76e51279f1e0be2790caf31e422bda88dc0931199445e0f18194a217079c0af50d386ba0d5c1e54725840a0aac3924fdd98ba315c7ee8c5a8e4f31846288c5318b21c9c62d470f838a1c3a866c6310e4543060e290a30e1f1c3c0a850a382c6317a849c07f05960aac78746e98e861ba2830c04b0291417e0af815d018a006c03b5059897e0f6420b476d8bd235a4390876d0c4d410e82a83ff205f0034811c0131e25403e211900e8cc312d4330501788de1602805c4a309b926de18d869c91ef187c47b48cb8d2e15f42c083e1045923164db88cb0a9623127fbc9bb13a6153446649b78ab2154c4db443b8ca2449c21d8a7c9fdf03f40ff4fd584ba1ad42df86089f9b0ebc1e54fb9860a453a7dac23d1f3525e623b857a874307541d08f589177262c45d8e9312f13ec61b88ef29f370dc48114f5981e6129c7874f358b623ec42e94cef8926428a664c29b051e0052602c1d7010a041479a48b383ae0652435c0f31f69217602b8f9a87e712141f94851894a14a420e484d8202017c0f48fb890770f6476a90cd0b7e105a411c08705ce037240ac4ab07a60ff210ec2a3053e087432147f98396054a3f5c1d31fed1f0e31f919e8f7b03ec25b84930156007c23c47a19bae0d2c70e479d81d601b23c3c12b212d03560958eca81a7034c06a907d0f411a262df906c81ab1e1c069909310b9034e42c87f90f6a034c0a787870a660354068859b0f4222cc41d86891991034e3ce87b501aa03442cd80d30f42018442888110f7a1f0c1ba8d2c8f87017c0b2837518491ef63e1806300c21ef41dc87eb06dd1f0e0308c050f86337c0b48cd08f8705940b78d0a8f3b1e1c01180170f6a05240a1812b0a660354068859b01a61e8445987f90d1220443e1806322fa0c843ce886a8fd70c843e1cecb10451a263558f710736208c8be868910d51ef603087c30f7a20423e1c8b300c601848f283648f0f1f0c3c39085108e1e1e3d08787102a21623c3c7c30f0e0354068859b10b21e8403280610b16445c6a6914719dd1e1e3c387c390ba1f0c459907710b91f0e3d085410f711e6e0c7924e8f0f008c00b878702911e3e07091388f0f1e843c388590f3642123c3c787109a1e3c06a80d10b361e8403087c30f6a15046a6814f06ea20423e1c06500c234b471e85291c551e3e78187a08f0f1e8406a80d10b36008c00b84ff0afa3f343e191170f1e1fe429f814300c235340d787eb0f0d1e3e88b84ff0afa1e84030878f1faa1f447ac81af1a9a1ed43f5c1691b511e3e88b853f09fe15f40308d4d0256008c00b8143114606bc6d481690f1d1f0e27f812b0fd61f0c7eac023002e3fba7e6c0d501a2166c3d0812b0046005c2c587eb1fde13fc2c587c39d961f0a7acc7a1102b15043da47c38f86228c40a4c119a5a30446124eff8966080c77f4e5d88aa190a423c8470f4121c60bc8f7881a71e84069905f108f14fc3cdc5590f3507d607481f51eb201aa41dc7a110a20354068859b10b220ec4238023002e1ed40a48563026233d2210c4211cb921363d088710b1616244264cc98f6a1e8406880c300c2008c00b87d1028607fc0f8812d1991034e06983750f421a7c03280631166214435b91d50c15034e42c87a101aa034c06880611156166c45988511a5a1ed40a788110d6a227433786531c892146459858b10b11e863d088509f8b018c030887f8d321a441b547a190fe1a943d085470d7a21fa7d8cb4504420a0415f4faba26a177a7d2d06d052e4b1a41dc83b108e14d443f4fa385d6086c6f54f9785a243027b3c0a709393cbe08b91989e4701647974eff8be23e5c6b24011886200fc035400782d2001c2138ec10efa) (ReplayFast.packedGroup 6 0x8b443584c3112a17b462c82ef01ba07040ee81db18da31842cf8eaf1115225607e885700be129420185290a4a314463681d91ada33547188eb718a60bbc62e8c61039a31640798df8911f223c116cc71045a222a447c0fd10ae129443583ff07fa17b4294852518b2314463682ef03b2132466a486b803203f442b805f094a1d347a48f170ebe223c43d8c5d10d621d2447cf490ebe215c25284c918da167c43a888b98ba21ee1398c5e90eb03cc33c84de90d7167c63681dd01ba0b2417582ef18b6316410385ed049d219e1168c6e90af106c63142fb85560bea429c35718bd1d561e98f8b0eaa3d24861841f18c521360eb8c5490970d4c62f484580b61bd478987590026118a41ec07f228120d60098d64904f3b34129481f81e60b6c213918c903700646374813895612946338c6901122132151c6750bd20b343fa807f00fa002c62d8c531d9e093c1c682e905521c84151873d0c5a19723fac2cd00b63c4c3798f0d0402081c3b482a918b6197485e8edd0c5a0e2496c47898bd20a0c3c447f3897e01942f490cf18b6081c7a78ecf1e4a0aac36a8c5718c641245fa876184e2317a2bbc0bb18d208b463287610fe615dc63047f383aa0734636857918a51d861ec84bf0cea3aac24084830c5a137480287690ec115de634822d18ca0f6403285e90176070400c82cd0fe6314c0e581cf18a231b42bb905902b6057c00d8347145a094c2df872111961d8c241886a8fe715e463681d318a23d8c62f42838002002c14147ef83ba1dbe262859a8e6b314486b8f1e845b3e5c2f3842505a219dc07984a50e621cb439a8f490ede1d8c86184032072197c43584df079a0f4c2c5862d0906319c1168c6c8c57317416880f3084e463462c862b0fdb098c62f462b98ba31bc2f384270cee12940798c57007a01b43a286dd0dbe1d9c3b1862b20fa137a3f3c4b318e240ec75b47df8382057a3eecd6518c91f5600c86730cea31a462e82e30efd1f3e19e8ef300a60512334c66904fd1f2e6cc8c0f02da34223e4c7c9055e0aac63d47c998ee0ab468847bb918a3fda3d8c60f12311eae86c8cec8f4f1e9c678848918d11e9e245848518cd1e8e3d18db1059e36d23d1c2cb05aa36fa3cfc4a50b46108c26f4799821a3c8a3cac48520151e2616d86ea8f0706448b54781872e07841c8460f918623844b244578442453a197c599163e03720bdc1250329039e0808ed280f3109c20d8c328043097413e40198042006430780791826207c30c84591035006600c802182f61e7a00cc32f00320de4307928d00f21e0c3c0861908b2020c04281b70f96225c66c87dc803305ec1978021010600b400c802b08ae039c3fa8b5d0f9d039e22b860f02f60cbc03c8021010600b40148019005618640738795027e11643e544578c1e00a400c819f08ae050a307c0cf019a032c060860f0f121e141bb83190d6a097494c478982f601e43fa861f0fdd1e060418085036e1f3c3ef8c908c1f01e4307888f0c32222a307c7d500f105ee03c87810c3205ec3cc87890c1e1e8c09688430f551e8e42187ca8f3305ec03c87810c3e0cbc3d3860f01060214095812d036e1f220bdc0790f4605ec3cc47a3865a00a400c8789028629b23c4c32f19191e0603c87b10f120cbc3d18083010a04ac0db87808f47183c03c432f90160cba3cfc0790fea187c30c87ef0f2b210c3f947898a8e215a3c0c7b1025a1f3a197c1ed00f21e04197861f0f4e21d44098834865f1e0403c87b110f61564842832e8f031e0404191aa8f032c7c03c80cb018207fc3c081ed0f121e543d18e9310a51e563f387b10f3e1e5426a8eb50f751f9e00c80850ab2183c09592328f131fb43c487f50fce204e2ac91488f031e147d880cb018207fc09f845702560dc458f807900520f048fe825d0f021f5630a861f11351e063d3886710ea441442244579f6a1e121cec26123f90cbe03c88b10c3e22520bdc5470aa620f203cc079163e21ba073c14516ba052203cd111192e1f5403c85691106033c0658085191a039c88a83b9116e166463940e791061edc64b87d501ce1ff441383110f2204ac19a882711061edc64b87d500f2039c3fe87e3230e4a3454788a881cf304c0734079992e1f543db8883102601e422b80e7811a3ec4095813f220a212a03ccc970faa323440988271106033c0608089010e327c03c83050fc60a1c40588af107213b422d84d51bf501e664b87d51026209c3fe83110106021c03c82c1065e1e4203ccc9f019607b43fe8569019e166440988270fc60a1c188817b11061edc3c08089010601e404388b70b1243fc2d485a71bfa329c6f3839d01ce121c25186790aae3e7264fcc970196204c2b48883019e020c00c802b11524a3445b85990b12357440c8cdf230e092464f4d5d904e0064043802b077a0c148c382491b760df46ea4cdf91524a3400c8087005620648c382491b761c8c6e24813910600840168019010a42648c18813073244fc45b4c978ad21edc44180cf019603040418029003202140cf81f103fe22dc2cc8589192e35740d2817919be209c6098142963f033c0658089010a2c7a670c2af055a33823c2cc130f09395e2d9864f17f70a1c31a4bf9885a395a366c4ab0d992fde5fc92a517ee0aac5fd52a5855a0abc60a51738d2a45ca94fc2ab18b94a7662b85cf18c5)) (q (ReplayFast.packedGroup 6 0x76c62a80ff02d2189e1168bf482ab08b45fa815500fa314c0eb8c5502d2189a0aacbf518c20b740e0815502d2317c62a826704c6077462e8c6f18ae31b4075803d096a2174397c43718c505565fa8c6105ba189c62a81d703ba314c63684b50e5e00f462b826102aa03ac62e472f83ba31b425a82dd00b2070479480eb0e4f177462e4627874a31ba07fc22d03d231b425a81e118a607045fa80e901fe034463743a58bba0e9220fcfa118a50e963138c7117ea03a463081c101b2035c62e86ef068e3cf439b8733074a3ce41bc82a91d3a19bc3368c5b0c0618b41be8c651fba314c20f81e318d91bbe5fa8c61059e03a43f68c57007a336c15482ab18b6085474a8e8b054231942f1863f20a2319a313cbf501d231842ee8c5d0cea3e4c39887ed0db23e3462b45dd84ce317a20fc0e9038210b429684b10dde0b3c1308c5c85af099c62e820d8cea0bf20aac07d0382107c7c440d181b2031406b80d117ea02cc16b82dd05a2316c6308c5d042a32240f281e103d231546288c53219231b40b4826118ae00f40348fd90daa1b741a386f70ece097c3be91450bc6149c6328c6b0bfa318c2ee929d086e23e431384410ce631a207fc07d1f1200fc631402b80ca006406e90cf05920bb41718c5b18b231741038155049e03ac390873d200a18c43f98c66804b085462d820d18ae00ac01280ff0c0607244478c6481ff085462d820d18ae00cc01580250b3e31942968c6d09923adc0f480ff0ef6246408445f58c06167e2638416883f00f4646436d82063f1a17dc26910ce317212ac269079509460ac822d84d6317a0accc6f01fa316411682fb18d60564632844504aa3b148718c5b003e00dc62b929d040e0db20acc2fb18d623146368c63045a3164637801901fa017c2f6841f079e12c41ff874d1e923c5c3af8f4f18b60bac0ac8c5103b23f1c75184c318d2319c43d8c5d01e619e43ca415998b231bc2f682fb18d6318c20f83cf118a31b425883ff0e9a3c5c7a78c5b0e963b0411682510696317c630827104e6076c62b815918b90946128800f0fd50bee1168c5918de006407e805f18c610cc17d8c69097a17d463283cf0b3e316c64482eb18c241347e38c6d18a212c41a58f988b3f316463785f518ca17b411682fb18d2318c219801901fa017c2cf80d705e231843938c5102be35b41a3871b18a51c9e1a58faf0e421d3c29491688beb0bec63484430be9167e62c820705a60a0425e8ea3209a3f1c39342fb845a3164637801901fa017c2cf8c65098e095462d82d3040e0bec06e8fc703ba1c9e0ed81d718a231b46308c530e4e149c1a587450c5a178c33842fb845a316463782e518ba03cc33c8761040e0b4c6318c57253a011c15582fb0e5e08922facc59045a095462d820718de03f4871807718ae4a7400f803706db10442f18f4f0e321b4462f822504e64a7a116cc6f18b231c4631876d045a31ac21987610be908b6638876d18de3164116836d0be908b663780fd009a438c75c844518d208b4632476d98de19d444545f598ae4a743b64255898e03f402f808719120bac63080dd1f8e0b640ee81d718a231b41a590c904aa1bf478b85f518e509568188c6b088a3b1400f89c282b30bac04380fd00be4734634815901b9055600c85ed0bd231947f18c708017074402c834b00163d347ab8f5b001e0952005c00900160552435c07f040e37e23a2c2550df634120e4c07f0c06319402e8c6f01be032406280c701821d145fa810101fa30cc6348c5518ba129433c82cb055607247864745840a08843018c6518de037c01e842d00da1b5436b87450da23174155929d04491d160838c690e8a12942548c650c0631c23a2c10318aa041c63480df0192031401e85e300fe21ac632874519da0b5416b8c6118e217ec3008d1118a214b46aec59b18d934461ae8161144704845114ced80ae3cac3b88c510386071c6298c6106ba42fa435c10718d200f4637843d10d6178c11086d50dba3c943b38ced18b2180c6388c6f087a19cc94e862699db0814169824e81ff041c6348d1101be03fc5fa810318aa33b462c807f0192031c6d88c651aba097c79582d518c20d6c1af8a529b63040c62a80ff17ea05a40e2807f00ae041c63480df084e001c296917f18da1b5436c8771163e0b5c630900918e1357601980c9082d344625184a519e3319c82c8c6499db05a40e2912b19bf317c66cc3b718c133562168c6e994f106406f8c6921aa04042208c5517ea31ac0b98070993f12a46344c9783d2324631f8ffc991b317c1318c5698ef18b41534c738ec2315a619c05f01fe03725aec1c7059e1dc258fc07f05aa3d324b2c2cd05a631747d68c5a923312f42cd48e1a1aa1fbe25284a718ca1fbc63648cb87b23a9a462c05f01fa077463188c51196319463483cf094a106c6378019045a132406e82c905d60bbc62d8fe918b1232e2238eb0918b11142b341c9838207140e18c5118a6047c0ad415984060b3425280f30992130c6368c670102056462a81c9116237e20acc081094a017442b88c50e9a3d2478b8f4d049a074c0e7834718a2056462948c587a6230e1ff88b18bda31ba44dc0fd21aa2fd442b803d10d5225e01e9050912b12a4638488f9d6e4a42409c4b1102631b2435c0ed00d9167e00c80fd10ae017c252805d111e003400983d318ce) (ReplayFast.packedGroup 6 0x107a100c5e3000e31940e08c63007e2174068c08101a1001e0128c59000e31440f28c6105b201bc63481d918aa03c41008bf5084e129436585f118e2036406b85e30cdd08060128c5900b601bc634800718a2076462a80f1094a077c629807d0382079463082d91e9a3d6c1128201068e417a133c41b201908960378c69094a001c62881df18a601f40e0802518b2016c0ec8c5501e2079463082d91e9a3d241334047808e1d84638400780de31a4252802518b2016c0e0822518aa03c4003852d18da07a40f18c6118a6432416c834b00fa3d347918f491eb605a45fa820104cf10646378fe718c508060128c59018a438c100400780de31a41128c5501e212940128c5900b607041a48c6103c2314c03e8401000e3d347a488570805001e0128c59059a31740378c69044a315425280f1000e099a200c025116231621a4c06f18d2089462a84a501e2009462c82d91162002a112c06f18d212940128c5902b2075c0ee81db17ea314c6368c6101da14b47ae406f844a3174037826790f62fd2112cc6f00de2fd41288c55004a31640e082cd01de089420c8447088631ac6328c630bda0f3c821826709621c84636874f03ce10042948c50844b036406284e9004a31641668c6f00de2fd406b807721c64a742f0801d003e00dc62b82030692093c38c86d1044a0aa41558c5b0542127431f8c7110c619d45e943498bc617b47548c648403457c62b406f98de009462c834901d231540ec81d703b631446298c61069608042f58f7b1d82001436d806e8403009462c8201069203a462a81d918a2077463681db18c21c0463280d9018a3c443a64701869617b4216852d1f32004c7a343498402009462c81c1069231942f6842d20860b6463086290fda1b6678e80708c53076c0f28c5502d231421a4c3490bcb036406284ee86930d246338081004a31641ab8c6d040210642208c6b0e9a01c436a86d90dee43cc63081e503c23144629852721921fe21a4c02518b20d5c10081c11d761064220874d18c601c401f86d50dae1b7438087150ece189c638834905a60b3462d8c5d0c7e179481f43498e9a009462c805b03823ca403e8c5303be07841a4462785b61e222f2c5e318c61104635841924a23b5424188430bca083c94e8629243e0fda2f2c5690382035c15383790322314c2be81830d3604441c981e518a10e9610d82a684031cbc1d28c71016a0d5c63684b118ca080436a84ad18ce01c439e874c86af009462c81c103ce07a40ee8c5106ae31821d2c0b5017a009462c81c1096a1d2c63681e703d20d2639a8c6084cf02f40128c590bda12c41298c6d03ce07a4628834b18c1080679287010dee02f40128c5904ce178c7a7824f04a6316c100800f069231441a58c6103b607a462a8c6d0efa12b42938c671d76110463543498382036406b81df03ce314c63684ad18ce0f6431f82a709020de480c4267816a009462c81c1069231841338c6d03ce07746288357a2e231521a4c1e918da099e25680d1a0b2319a012c1c1004a0d5c62a825103b2075c0ee81db17ea435c6298c6d18c2034403e8c7118be099c1318c6f18ba315c07582cf007a179421e834886af189c01281c102d203443a680e918a231c462f81e503be079c131826718c2314c6368c6f18ae3174167807d007a0d5c1d285e598d21794632842d096221722f2c603088246921d2c057087a129c7574357804a05a46288c5f06ae098c62b81df18a601f41338c5d03ca31841678c6f03ce31b40688c7101d2070406c80c50b4231a41d2916718b63a2c74a84ef0bc6319420c84b10d9d0e9639886d90e2500963938025044f03bc07580ff98aa09445fa40258eda070406b8c5f04d6098c5fa8c6f18ae015c39682270dba31b4399802518c20b3c87a8c6701fe31440ec8c5522ce3ce41068c5b055231c410a91b281ff317c135802518c20b3c5fa872d0dba1ccc637822718da17941318c570eda1bdc07f83a518e231540eb90c905f245141558c651d2a316a012c76d0dee17940e081e503c21fb462890c918ca03fc0a98c71004a43423f6c1c103ca07840f48c512192450c636476d8daa1cb4313420d85a20832396cc6f0e4e1c4e8248c628bcb1fb42f2406f8e5e01ba2f2cc570bca1c9a2f5c1d903ae31447938c528bcb08b45fa803d068e03ac03486d50dee107c62f835718de31447ec83a5109a314a20fc1db03ca078462a841f18a10f5e4258c608693129c42e422783ce07a40ee8c51074a3152023cc6b0e9a2fd40e080d901ae094462a816b18a2317c0ef826b04e609c46298c5918de317462b807d00b60b6410180ef16ba3c4c78c90930dda1c4c39685e30bd617941a48c5b0ea63e4c33c8613066619ac827868f044e18b463383d7008e124422f476183b2315462f817317ea077c629807d03ce31b40e084b518de09ac139827118b2317462b85e925711d3663590d702e6076462a40d18e9a0344637474d896a1d2c63681e721ad03460e080d9018a034462c82db0bd21d3462890d702d231540eb81dd03b6314c8648c6d18c201f41a582531e621c740768ec118d21fac7888c648e9b0b6c0e081d918aa03a4397878881a3015c03381c101fe034462881df03b2314c62a807d01d20b5e3b88c5f0e5a0b5a3a5c4b3095212bc6328c6918ce1cf62208eba82ab14b420140ff82aa))) (q (q (ReplayFast.packedGroup 6 0x20f401880230052001c25084a9096611ec6348c6516223ffa1f9c07d0166042c3948f510e0e1bb40c184b3095e15a46328ed518cd0f5e1c982a6817b214c05e42d189660bec5fa84270d9e0b262f38c6e817b048c090802f04be02f463281c98bfa181434e40bd82460484017825f06b231c42f1811f18a602cc1fc80bd045a2fd416481c9039e31b426084bb18ce31a4200862a859312cc085802f01fe31a425b84bb18ce31b463783d30ad610b41ff87550e8e316c38187531a7a0ae6231837918ed07261ac822d17ea31c425985e300fa072205ec123024200bc12f835918e2008c014800701ba02f45fa82fb020231a205ec0290046001c06e80df02460484017825f06b231c425985e3023e314c03e80b3017a072666a86ce817b00a4011800701ba073c0e18c6d18aa4354876862a816700bc16482b905a231c41eb825f01663144090812306b102ce01482c90046001c0e482d118e200bc15c83d704be198c06e8c6f0bc60fcc63280bd021602cc20f846117ea10b426d814f02d2100c62f8c550e9e098c36f889b18ad136e00391451ab91186128826b04d2040403a8c5518ba31a48518679084a23fa20fc0070fd63572059c0290592008c00381c905a231c401782b907ae097c33180dd18de178c1f98c65017a02cc37f8ec10e9e1b6c20e842502aa357220ecc6921aa040462a8bf502d210b403843d78572177462e82cf07ad1006632825f04c2178c9748c5717ea225c63743f385720d741688c7086bb00c42fa42d185a20ae21a4c023005204047df41c98572072463882d185a21c9a0fccd3d18cd072615c82c9021600bc0e484bd098e13242618c6918ca31b4633834904be0d1c42b81f918a214b43f58ec3102907e601782b905920d2412f811f02460d8c1ae8c611f4607e21a4c1c9098e31942618c6707a6132463684bd18d20ae405e810b0062006c01180290bc631bc21283ff0e8e1c0c1a4837917de34f41ac812718a50d260e485e30986319c2648c6d098e319415c82c9021600bc00382a718b60b5463083b51a360d1c8258c5083930ae41648023005200bc00380dd06920a9c62d866b039232321a4c0290592008c15c803100362fbc1a4866b06b317ec652434980620de415c82c90216001c0918507024e31442408c5318ce19c42f1860318ca2294184c59d18d90ae61648c5905b631c41a4866d18b20b4c62d82d918c20c241c6834905b631c400382b918da0d5e64b85070b390ae662c82d318b60b6c638863f18ce18b416c8c6106120e34629837900460ae463480bd021615ac69e870b0eb24364230430998b20b3462e800700520b241a482d918c2008c06e82d318b600bc1848edc8693008c62c82b918d20b4c62d82cd18ba0b6463082db18e202cc164810b005e001c2648c6d06920ed41de82a7068e0c9462a83b70c7a16845128361218231421a4c2db18e2130c63384c718ca0f4c2648c6d00460ae463482d318b60b6463080bd02160de41c68c531a7a1c147a4885711850ae616d8c71000e12f44b2422585b614b42f88744840312a425984af18d2319463380890efd07e616a8c5a83b71d3c63180ff000e076c63284a50f3e214420e900f0cee3144292848318e231b466b815b2216317c192812306b1076e1ec84bf00ca10642d1853301fe13340038c6f08a619e443a84e10952120c63892510b3e199403a80dc82b303fc2668c670f4e128c26d40d1898e001c172881b186501be1668203049e1c6438a84c71d76103c6338c63079a0fcc637404785ca3d92012c0e902e601aa004cc6f20020f64631800918d212643d3842f11e10026800801f020201da003c02517ea002420c800703f23192012c00900de31a4005c43118c500260378c6901fe00242538c6d00160d5c5fa400b80de31a400484a318ce001c632800b18d6111475d400b804a31640378c690012129c63681e918c2079c628834b03ba31540f190c901fe168c0b5870e801301bc63480ff004a31640e080d102b231540048bf50016011c63081e503c207a462890c918da16840ed820118d6149c3a4815305b61bfc3b2876b0aba3c142c8420180122fd40038c65088a07e606c80c50401076e005806f18d203fc0038c65004a31640e080c502d6428c635844521c609cc62b912118b9011e0378c6901fe03440048bf50016056462a800718ca009462c805b0382036406282d9017e1c440ed8c5103ce31b42d081f9008e1114100c40f003e01da023c04718d5076e0128c5900de31a407f800b03820b647e140b782d631aa005c06f18d203fc0038c65004a316406c808100fa02dc6338c5307b2077c0f081e318a23184636800b0a4e103c2228c6a8013056462a806f18d203fc0128c5903b601f4000800918a6077c0f08c5118c205a48b6903683b7056462a806f18d203fc068802518b207041ab86eb18da0b642d08c610c5201c436d871103f105660378c6901fe03440128c59038205640eb81db17ea314c630807d05b21baa07fc0ed01e203fa068c5e3000e31940378c6904022fd41288c55044a11146378c6318d6168c068800718ca41640378c69004a316402d81c101ae319c3d383d109b61d7c3ae875b0e821d4c3b883f308be0b4c1668c570c5a316c62e824b841e0ae41504225800e319406c8414840308040128c5905b2092c63086290db2) (ReplayFast.packedGroup 6 0x1c6405e818118ba0b8462c82df18b6081c3ee80bd01b600c420b43d7823e314c05e818118ba0b8c63082df18b60df41708c59040e00ac06d80b3021600c47a88703051a060c316863106ff15a42408c6683030dfc632818118b202f406d803104b6105a1bfc37f17ea015c08f8c53044e00ac03e80b309661bcc3998227041a31ba1bfc11f18a602f40c08c5905da31841738c5b06fa089c392826518ad0d8611385f1224231ca0f7c62718dd06de0388419081d06060598007030212a425984af080231a46328c670bc6232c6318bf518de412436a8f25203e094a0c0c05b044e00ac08f8c5300fa02cc3798733030231840db8bf504a231547c9867518dd06de015811f18a601f405980bd01b600c400381b718ca17c480f8f30836f105c20785e308321baa0c0c22701630a8c637402b817a036c063811f18a602cc0118029016202ec0e781c3039a31b462a8c611d6e09441768c7117ea31640158c6519aa4632015c007005631ba05ec031004600a400380bd18b206dc06e80df03de31c41b08c6706fe31941eb8c55020a0db462e8181081e10642bb8c6e830300a40118007036e03741eb8c5521aa07bc638836d18ba19dc25480df0302318405e8c59023e314c03e83f90fe90f5e1bf8c6503de31c40148023000e00c41eb84b5095231b46348fff162243e21fcc37f18ca0d841fc8c6687af047c62981c306fe31941b08c6707ae0fe62f1905887af02f462c805b023e314c03e80b30052008c00381b701ba037c3798769017e1c1c1bf8c6506c2319c0f78c710302318408580311e620d1c1da8379030615a4240862d0cba1f54637437f83de31c40148023000e06dc06e80df0302318405e8c59023e314c05985f109660f5c62a81c306fd0f5e06f825121aa215c8c68bf486c30f5c63281ef18e212bc22a80290046001c0db80dd01be060463080bd18b2047c62981230166042c01884170bc60d847fe8c6c87af07bc63880bd18b217c41eb41ef836e19bc003811f0242048c0c08c6107f207bc63385e3204e0f5c63241ef8c7618fc0f7869c87f306dc33643d78052008c00381b701ba037c0c08c61017a316408f8c53016612ac1bf81c318aa094486a88570d962fd21bfc07d1e620d1c7f6436180b601f40e78f31017e0d1c38383b506f234f20f7c36122ad06de05e8c59036e0f5c62d82070942047c629807d016607bc63284c5098e31b463881cf084e3c4a0f7c1ef18d202f462c81b707ae316c10384a100b6047c629807d0166042c1fc8c710992130c6368c67039e215c05f8f4d1e261c1c7a485ef0be634f440a837f0a550fe610384a1023e314c059801b1aca17c4390883d0e9e073c1fc8c6d07a6130463341ef836e0f5c62d84a10192060463080bd18b2047c62980b3005212e47e884bb18ca31c463685f1039e20f20dbc18118c202f408f812301fe0fcc63484bb096e160c0db8bf501d603a462e83bd18a906de62980ff18d212dc63384bb18da15ac25c8c7104a206dc305825118aa316407f8c69097231942f8898103de24ba1ebc18118c20f5c62f83550fbd0f5e25080bd18b2016c08f8c5300fa02cc00d80bf0de63d3437a87071e2e3d243ac82b918e20f5c25f84b718ca31a42f8883507f3128406483ff0eee0fe21ebc11f18a601f405984a1017a316402d80bf0e0e1bd43ac82b918e23d347a480c90216006c0178c6707ae0a9c1bc8d3d18da131425d8c6518d217c41e98f9f07fe0fe65fa841900ed0f5e6338c71094201f4059805b0dea1d647a68f490de61da431683d70ad631b426284bb18ca31a42f883d30cba0ffc269845e87af128423183d118c50ae6250810b005e131c26484c318ca31b4633856b1a7a0f4c15c4181817a316402d811f18a601f409080b3021600bc1cc81cd03020fcc208870707ae128426384c909861bd46328c6d18ce1d642b58d3d07a60df41fc846287af1044383818107e6047c62981cd073202f462c807d02460484059802f000e128c2f1902718ca13a462d83d709c218b431f8c6d18ce12c42b5884489d30734059810b0062081c1be883d1e9e060c25587190ad2319c7a884810c5a0a32270cc9107ad128e337818088f715f424044618b3e3192208c18107e6047c62981cd017a316402d807d0246048405980bf082212942518c6518ce409c82c44118062048409181810db6047c62981cd00fa02cc05e8c5900b60fcc05f80290046001c25080dd0e3a0e64017841118ca12ac633866f0bc63d3c62d863f07ad10468138ca708210fce0118029000e037c07f80dd097a31a20c0c11f18a607341cc80bd18b20484059810b004600a4017800718e20fcc06f80ff01ba31a425c84bb096e31946368c670be21b042b581810ee61d5c3308f8b07f318b41eb8c5a830303fc63484bb18da12dc633856b016a1c1c39f81810b1e067c0f98ec718a90fce63883f907e5100e811840487e7047c629807d0166073405e8c5900b610043798769080631b41f984278bd231ba1f9c6c10166198431683f288071004018900718ca442c05e8c590be2047c629807d0166073461f4401896612bc67843f9800e0fe435a815e87e7047c62981cd073202f462c805b024202cc01783f287f3178c638811f18a607341cc80bd18b2016c0918121016600bc34e85bf07e70f5c62d820706fa0fcc146863118ce)) (q (ReplayFast.packedGroup 6 0x1bcc37a8f170e9e02c405a8c5d06c235945fa8013000a10140a78f28816b00ac628800918b2317c0008c650966072c059807d00b21bcc78b85f104da35a462b40b180023194259802b18a2072c059807d001231642f88f3080230004632802b18a2042c0118029000e037c07f80dd18d212ec25b8c6d2096319a004c00118ca00ac628810b004600a401780070012004406f80ff044e31a462e82e11f52011c7dd825f096e31c4636834718ce31bc2f3904a802305dc0048011005631440e5807d0002319405980b118e2317c1358c6f17ea179c7ca40b180fa00ac62881cb016601640bb8009002202fc760800118ca042c01782ef04be0d1c3f58c6d0992107a008c00118ca00ac0118029005e001c25084b3096231c463682ef04be037419281290a0e3b22004c1770056000400480b518d205dc00882ed016200ac628800118ca042c0118029000e12f47518c6f01ba315420e81010daa2fd437b816909b502d62ee8c5d02ee004417680b1005631440e5807d0002319402c80b3094a1bcc3998c6f0cf20bf2058c00100560fcc0044011802231ba037c02b18a201f40e580b300b24112033c02b18a201f40e580b300b21bcc39b8fd2802305dc0008c65005631440118029000e002417783f30022128425280dd18d2435420e81070202315436a8c5d17ea1bdc7d08169068e1bba008c02b000205dc00482ef07e6178c0158c51039601f40008c650166317c1358f9517e900266d992930c0e1a5c09440018056314402c80b3002200240008c590c0631c4637806718a601f40e582d70022000462c825b004600a400380df01fe037425c8c6880cf049409381c8800300040158c510696019c6308c5f038a0ee462a406780563144000834b18c2317c03383b718b9019e0338bf5001200442f180b30062089c03784c7081e106414186ea80df089c004802b18a200041a58c61016231c2035c2e305d2317462d82271079019e000802b18a202d40378007002200240158c5104a231540e28067069231a407f85e318be09cc1388c5d18ae31bc89082a300fa31c462985ff0bf23ba2033c5e305c6096c1748c5d18b2316c113886a8013019c5fa8001005631440358009016b31841a5806f845a3162004c06717ea128401880230052001c00480dd05e231c47538c9e801301d4080800918d2129c636406b80ce2fd41288c550022178c0158c51003601ac0b590a300ee31ac139826b04e204043a58c5d18b2315c634806f18e1019e2508001068e00ac6288023005200bc003806721ae05a43a58c5518e2434462c834b18c20bc447080dc80cf019c05a84a1006206da033c067094200040158c510daa3c9405d8c690fde054462c834b023e318462f83b7021102ee01884a1021602ec0158c510daa1bdc0a9840f000e110463585271ab9047e00885e3000200ac6288023000e0d2c7a78c61219e316a068c02b18a2008c014800701a100460188011082d034680a810718c23ea41a58c58816f02cc7458c5b00fe2172008c001068e00ac62880b3021600c401780db0942131425f84b9098e097c6368c6718d231c462c81d3010203fc00887490826314420c806b03de2fd2008c4b918d203fc0158c5100b212842628c6d03a602cc25f8c6701021dc436a80010062053c293841318d61114631801117e900060158c5100b202cc01880010942131425f84b9098e31b46338c6918e2074c04080ff0dea1d8c05b84130832318c63786730f2902de00084c518da00ac62884a103a612e463480ff021602cc25f8c6701023d5c02c86f50ec61bcc3b484c718e2032400d85e3081601dc5fa8c6f087a19cc26f858b0cbd0006018840f016e3b0436d80d117ea048462c800118ba047c631415189520602000c00700020b841008180824303445fa80b71d821b6c37e8f17083202cc0a8812118ba02d400040d1816e1bfc3b1841900520944221844518aa31a46318c6b0b4605640ed8c5d0002034444a4121883202cc090806c82a31e74090c005049902de0158c51016e074c63680070b3502de0908c61083200ac62880b3021600c4011802902a201ac20b8bf50bc6435c0b4844118aa317c6318c6918de43c401f80ff0fde317405b867918b221741a9880e824310640158c510166042c01881d102a2105c2f1806b17ea435c0b4844118aa318c6348c6f0fde00fc07f8001016e317462c867910ba097440740b785063cc2035c251088a02dc62a40018056314402c80b3021600c400082e505c20b8c16f8c7118b2318462d81d100fe04847a680ff18d2103c2208c6f0bd2338c78b84430dfa2fd486b903680171bec671400180563144059810b004600a400380dd0efe30cc06f810318d22fd462a8169038a05447918ec100021b6c005806a83030d7463841219eb63fac671411fa09231ba05ec7051eb6081c1a5824c805700c40c08c710242118405e818118e20bbc62c82eb18b6081c059802b1162093a015c0bd030231c41778c5900b6047c62982f118c20bac62d837d040e0b9462e82270056036c03e80b3021600c438c8f5b1ea21c0c7a6828d030612ac316837e824302f40c08c7105de31641758c5b040e0b9462e822705e2318406d811f18a6048c09080b30bc6409c63284e90e3e093a0c0c0bd0302317416f82e118b631641eb871907f2178c7a743f987ae) (q (ReplayFast.packedGroup 6 0x199c33784c30c91002e04180a3048d00262349046800f0c6c1a14005820e011a000c00118ca00146298007096212ac636915518cd001e0068c59001231b40008c65000e004407f8227001631a462e80db01a20b9416f859518e2316c2f88ce3225a004a008c00118ca00ac628800d18b2002463680230052019c0e281d118aa3184128801117ea31c4035904d18d2207c1de8c5c80d7036c3bd4067801a31640008c6500ce318403582e305d20bc462e8c5b18e201fc1038ab480d702d40068c5900ce31840008c651162003462c800518a600ac6288059016600bc41e8f1318b6080c1c690bd18ae439c1548f0f18b9019e0008c65005631440068c59069601ac05b8c7100ce22c4059800d1e62316205bc06b001a31640008c65016617c479880b5801231b40028c53004600a4003808118ce13042bc8ec901b901ae0048c6d000a314c00380db00d602048a98c6680d7003462c802b18a201640598f4d1eb601ac63882eb1f5e316a035c00118ca02cc2f88252801b0024636800d05ce316c1778c7100fe02cc1708c5d044e00ac628805905da31840e886f50eb2004c06d80070b29004e0028c53000231942b485791f16319a006c00918da001c006806f18e10036006801317ea000463285dd0c55004e00082fb18c90046264877a801b0024636800b000a314c0008c650056314402c80b3004600a40038c69209a12ec62a80dd038a16542bc8c6701021dc436a841d18dd002e0118029000e037c07f80dd097631a2004c00918b2002c1138726801700146298013001a0d1c017800918b20bb412f8127024a0d6482b8c5b00fe31c42f1802b18a2074c0008c650a5a0164059810b00461d2437a82d10e9e31a40aa8f430016319c8518c0518a900360048c5900260bb40158c5103a60004632852d000a314c09381250166042c01787eb0dfe1d3c0088f5700fe02040068c5b18ce10141c685e32352097c320835f0d3900460008c6507e60042009c00918b2000463280230052001c009806b01be03fc1138c6918ba011c170801198e20b24008406b98c20004632810b0056314400987eb0df2002462c81d30a5a01640598f57163e316c173806718e21b0442f4013801231640158c5103a60004632852d01660d1c2ee8c5d18be089c135826300162fd462b803d00da1b7c05b885d0e9e178c894400b84d631bc2168bf4801301ac62e800118ca02d463885f100120004632802b18a2042c16f82e318b631841a5800b0fd500260158c510012004c00840b580d631740158c5103a60004632852d0166042c17283f300ce3d5c05a834b18aa0ef46304067800a314c018802f00fe020462d806718cd02d60358c5d05ca0fcc0158c5103a60004632852d0166042c3a48169214609cc5fa40b18c7e46b2035c227001300ac62881d30002319429680b311620022033c4c30c7e0a9c0c98480801341548178404800b0004632802b18a20164059807d0396002462c800518ba02c411385e300ce31b429684b10dea1d3c201406780ce31840148005004602c4004802b02ee36cc0008c6500d61f9c306406b80ce3184014800518ba01ac0118007044e02ec06e802b18a2072c03e80590166042c3768703017a0d1c1da8379016a060a05ec07d001231640158c510396001462e82270162178c0598f3080cf001462e800918b200ac628834b00cd00160028c71001231640158c51039601f40008c650166042c0118029000e0b941f980bb01ba30cc081810717ea31546348169094a317c791834b19b102ee0028c71005631440e5807d0002319402c80b30942130c26484bd0dea319c6368c690e9e02ea058c00518e200ac62881cb00fa000463280590166317411380bd0dea1d3c05884c3099212f46338c6d18d202ee1e9852d10ae0ff2058cc5d005631440048c5901620d2c630834700d605dc018801b004600a400380bb005631440038177000a31c462e806b01620d1c0048c590696318405f8c6d0052008c06e8227039602cc03e8059017a1bb4381810b000e1c241da863f06f207e205fc02900460374018801b0e120ed45f78357072d02f60158c5100123164058834b18c20d1c62e806b000a31c40bb800118ca00c400d80230052001c25084ab01ba319c384863f01770ed45f7915681633174035800918b20004632802b18a2008c014800700ce318405884a1094a204c06e90d517ea1de462a40b198ba089c0028c71005631440e5807d00023194059810b000e3d5c2968c6d00df13242cd406780d6089c0028c71001231640158c51039601f40008c6500b202cc0118029005e001c05886ed1eba019c03787030ea614b462d837918da0ae415380dd0c5a18fc63383d308c602d62b48ec881630004632802b18a2008c01480070942129406e8c69020243545fa8e5918a901ae113800518e2002462c802b18a2072c0008c650166042c00380db05e20bac6308c5b06960df405e8067030612c42b48308800b002462c802b18a2072c0008c65016617c42598005016a317411380b1069601ac63040b5800a036c0008c65001231640158c510396042c00382df05c6316c630820706fa0d2c1128f4518da1c64381902d030500160008c65001231642f8802b18a20014113801118ba004e1a58cde800b000463284b3001231642f8802b18a2072c03e80590166) (ReplayFast.packedGroup 6 0xe922f5c6990d2a1a6c10d91a9235a18222f4c6a70d4229aa2f3c50f0d662a522eeca5b1775176e88a8ee687af1aa41eb4079884a01e22e4c46b222d168e07291388b4312fc41d4579805e15e20e6c1cd0dc9167608383f284cf129413340e1807203822cac4b719dd093e26187c283bf06bc127419d83be06722c8cef51269163e1928a248af3006c51d42f789660bda2bbc01b1fbd15ce35092cc8ae30c8c972456b957e2b4c2c58ace8abb19a413e452b80a63bba292d0a5028d13a602c81d10de51386175863f20c9137e349916e849b1a4434c824c89b704f409b89068823104451c44d38b4a280c2b7436f86de0e1a257c2f5241512ae8f385d90d2e16f428f90812475129e329867a89470e3c9228bee890f1ab435e44618b163eca22fc20f235910b6062859a884f077439d441f87363dc220ec1790ae1104650c86a50d7a151c46d440f899219b2202c25d2455100e27a8e8c88030c1492643ff9bea32d41568e0e87fb0ff45f3865917d90ff6328865317c90fe65f58bf30c9e2fc21f9c4bd09dd0f5e2d986590bed0ede0c7923286ff192432182eb0cdd0496329812486df01fc7af42a385461f2463c4361a52e40920bac14f02e90d76188833486af0bb412f43538342169a1a4c4d50d01025e02183f10dd2025a184d2790ba50bee22a907885cf188430f8af685c7014c13d42e1827a2c1a16fc16922750b5e0b885c91dca0b4600e8142859314f45ac40b58b7202ec835884f041e014415d80b4857330bc2438c2c85631f5c69d42a381161f2468782b11a2d0a36812840e85070074017814484e703bc1be872484db06ec02781b884d7014c02881bc84c7020436642558bb240742dd8ba2832f04640cb4251809e498a127c11903ae065a055c04f015505d60968174849b4094209422d94b62f42008c01122c208b4311861d17a508b68b08bdf0b96458430b422780660a7c15282eb22a1089614b82c4842b135433d40078276001a103c50114e1076e7cd80531f6106167108df306fa35ca003c241000d060634e836f0246056a0b8c031003e050a0b5c16b025e04c44b0416b92e604b4506416793ba274c26a89b281db210407685530ab22cb20acc08900c60bbc9384127a49e2cc207ec089098243aa009c013195a32841558ca881db21045bd88410a9a2cda000c36501da06040b8815504d200040c080ed02e20554044836500c605441e5851b03ae03f40ac81971dfa0da40d890b30d6a05ac17382151046413c82c8c0504ca0b1c00a8473048e01cc14c812680030c941b486b520b20604076817102aa00c400d802f01120d94031816b03b609540c2818b13a207f40d8826904b2099460280dd09860b1c74e820702ce000409387bb19c2200a0b3c167024d081e0938d190f921eea0b8c18102e1080e0a8851e83df161c26a8b0a8307161c5c94181830206bc076818322aa304408f836507960b8408c808908aa018c2b38563027a097412b830b20b200d422684cd096e13b4337915103de08041018baf101a2ed2101ca5b167a07e65b4858b173107be0f78a5b0b1a16240fc8b3d16e907be0f78587179e2f2c4068bc483df2e3c5c5880d172506060c1811901da05dc1b281970e1a066c0eb83210796047c60883690a661ad413090590ace0c146618f9b089a13340c088bb03de16247bc897c83df26144c1897f130e26043098218830306041008203139e2eec5d381ef1451080e52d8203167a2e62101d177245d08065ce8b6d177106060c081f91726161c5e741f98b1a16245bc418183f216342c4818116e907e691889d517a22f0451881ef844623da0c0cb3d14b503b6076811906ca05440f78197033603640eb832107960da448d86b504c20c146618f9b1e1206040a18147003e146423c8533093e13342d2893f123a24ec49c8653176107be076818303de04f400f915506ca097448d856319460a6471e41ef81da06bc1b283cb03060464044806302a2097412b8261006a3e6c1ec8d630a66159c48d844d099a169449f893d127646d449c418386ca076c0d7825481db03b40c181db86ca09540dbc1d71fdd060e076891b02ee11541b28cab1de609540eb81b102b20da435a826904ca0b1c2ed8573030103b60b880ec830324b449888d3125e47fc464417182a205b628f856281db054428e834702d6246c076816d0382075c0b8815382a624f448b8535124d05c66248d4d1cbe33d473e8da9021a03a47c340ed8942130c25b84bf089210e414c8793189235347278e7f19ea39d408681d105ba03b4791416d86ca018c0b690b305ce208c18583cb20a607f46028197093e00c423c416d82d632ac77e8031064a0da42ec86b520b2328c14c8e7d1b7200420b5c1e3162d05661908b7e82ab37940aa8ccd02e2301a0aac16d02ce300a0a9c153249624320a9c54b12110546349869b06d1049e6578e351b9a38a470e8e3d1c82382403d82b100ba0b740ea8f58824b184c33d412185a620f208fd0110f950426187926120d5040e22a8f6681ff151c84240d19146264459c89fa817f07a42cd40bd852e192205dc46f0c9102de1208141068502d605480c701f613c415040b3892a1274035c0fb0151019e52d86c2808f1a64348836680570bc4877402980964082009c0131bd20abc6e3401385620ab46de401195b6438456f8af2801b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e6a3d8cb731d2624da3d7c11902891b963728e348f530c6c1bb90a68f4b0e6c89f47a188ee190a3cec56b0b1216345604709814e06ea1a7c31307360d3a243c48705ce292c57b8a970f3a2b441cd8eed0b0a1c247fc479d952e0e6c565879b8b1a3bb2384c17722b90b9e38482e70f36187c47f80ff15911e6e38482e711f203fc5614709843229341738800890f121c57b8af314962a5c1c08281246a1934329865115d248a457744878f361e7417384870e111e7e328870a8f3b2aec55b47098e12291a173cae305ce2bd23cdc6bb04321a9c52647978cc6199406e47958bd21af23c9d1c711e91e2e3318d55097e411a2bac21b054905e622d84f902f215d20bac1f10a8205d2030ce2d1966390c71c8d2f00c2389a3c4c1870ec11dfe84d851b0a060252011c023180212142458bfe812b02540de44af895e448a3becad520fa2b22103c697040d1dee6ac81be8ed307848f4428385060d0a370c30b0ed1005e00b86e08717005c1c546cb802e1b2a375c0170dd51ba600b86e88a57005c29545f5802e17d231dc0170c75136e00b84da8957005c25544a3802e128a170c01705c103f600b80fc8ef3005c483400b802e002a3bbc0171e6d001600b80048057005c0154773802e4a523b8c01714591db600b895a8ed7005c83f432f802e0cba3b4c0171f6d1d9e00b92048ecb005c91e4543802e150a3b0c0171dc1091e00b82468467005c119475f802e248a3aec01713a11d6e00b89ee8eaf005c4f44755802e2c4232dc0170cb51d4e00b8bee8e9f005c8c1474d802e433a3a5c01721b51d2600b8ee28e8f005c8264745802e3fc206ec01701b900d600b80348e83005c747473fa38e27d239ecd6d06d11cde22d8f148e6b082c836472595e62acc1ef872515ad1c9e00b80a72162448c7b38c0503790a3618c828c8e4b135472d471385021912184c22306110b1605382c48e173cd433e47099492187c5254701852e4b1c05e46e78f362642314c69b1321189e313838d202d189e23780bb0c8e16fc804450da112480434b846f017640cc2bf43df957a143457042b9802e1ba44bc803485131a74105c0171f95081600b881c8137026c13340d38c52189a061c293014e030c1ef849c8187005c1238035071a2eaa04cc0172312228c14986e8812b2e1c0df4065836a018e0a18147023a1462020c041055e081404a86e705110186296809880bf005c09d8a048073288c0ad402385722ff200bc737077e034c00b8039004601940a4837700c6018402f922b0186158c08f4065841600e40698fe50f2e452c03240d387921cda032c7b51d22019201cc03904161c3c069420b86ee034a061c7b501861c243c540658f163f1403240398072034a032c06300c248ac1cc8065193a1cd201cc73700ca018c030837700723ec4848833f22e6082c3da88ab10b220444488fe5029e1c941de870b1a6d082e1bb8039068a018c032833f22e63ec438087270d7500e601c806300c248ac1df873681871ebc1bb806300be187c13d823d0f4900e60118017028a142c1bb80c30e6e0c14054806500c2017c10587130f6a1f843e888591022053c6948c0718fa00e407080930dae1c5469383f1879e0fc2389c8470e251cee1e78efe8a2713d42894727847a1cf439d87270e7b185430f88988e7708f4446473781a6018c02f837704f91cd63da87af0f7247ec3d44729827e1ca2397c2a302d22fda396c56908f11ca6839869b0a3d1c9e30c88888e4b187c309889c8e430e641b2471f8f4234aa389c7010d791c3e09f851f0d360cfa386c5331d211c2e1cc870980c6018491247078c9e19ea382c1fd13711c0e14e83968e031a94353880488432b5c3108bcc80f301e462384211ccd1bfe321864905d6453203cd13100f230f237ec03100463ec47f88f9a8df719cc33c8e188df32b745ed922d17d91b2e04291b887670ecc3658a208def0a6471f441b9cc239ac20d8e76884b39a473a84251cf9122665c8e6309123952379c07d1e7d1bb632186ec8bd31a942f44153879e12ca076c0ed02a5149e379852d0a4e3922379ce4b0a52393a377cbbf17c62f7c5ed8c7f174903963778d0701ca31d2377c0ef01c631ea259c05d09663d2a376d1a905851bae34e86e98a0e141401a46e59c8219dc70442b18fae0ac4640848b1a8d1b8e05e84c320d9115e17a845686bb28bc1ae8aa48db307c44b5442d819210b2368c1d31eb1099e14b82c28253141c094409984ce1b8c04c438b810e46020bdc1e1071605ea367cab115fa0fac58c46cd9b6e326c1568dc08d9728c42c68a148d834a845e041eb8b12161c566414d8b0e13e47bc91f30a5e05dc0f6814d03d519ae02f804b244119a64ee89df2376275a330c5c508ee192a32fc16b117e04cc46e465d9cf219d4709463f97d62fcc3098be28c77033c23a857f0b023adc34b864a8c571a5c3214069807603a40b78068820f041c27746298aaa2b5c2a0890087f30ff41fc46278aaa249c565855716f5188e34a86990c11087e14a85c7043d18760bb858122ba13048c9461788de411a307c54d1d3517f60bc8f6a8583020c16045fb8c1e1ec44bb812d142117e60088e3e8beb08a411b8034834b06940e6412f8bea48e4097812d141d17d648b88c10266237a2f9c3110fb517be2f78d8d0cea369a2f7c6790ce636422f6c6950d36) (ReplayFast.packedGroup 6 0xfce1bb829907e61bc64588aca87e7231414c85610de2233c1e58d991196194472083f305ca38d48f884951d09233e2b082991d8e47d471a84d7080724f44c58b4908062dea378c2990ac21bc41e08d988de30e6446586f11155232e4ac88c997a207c44cf48c592aa266c5c8809116bd230e5738af4916325b455e8403120122ae4938b7b03e225ea452c93d113b053c53e44d189a22c9a100cb79179e1634100418396da060c100489b81b63d5244cc1e9017e036c1da4105820a13b244bc33d067e014c75945e787f2179a44acaef17da1be430d845917c9224676391f4911f145c34e488d95ca2bc2445cfab10162d845d18051002e4a2405480c901f6120424a4485890a122c65d488986e6086243dcaf915f521de27c8fce8f9f0864477461188d61602170c2e10c211dae09e81370ed512be25790a08cbf04dc2fa416b8cbe05ac48a45e78cce39020afcd4f02be3e4482f81d919ee312c0b78daa81331f6404c45798d4a179a170c0310af1098e28b82e080bb017413147a986321f3a3b3c0830ecd154e16d918c8957202c2554543a22a150a119c23310690f0e7c8815d063e0cfa142c377050a05043d48305078646a42a945ed87c61a4c30643c3a14e08d413a8d5900ee0f0c06385ec90d746b43054553846a154c1e1481b965609da3e4c7b10cb60d123e2c0ed0ac638fa102c3770d36140c28082048ee70dcc35f41e583ca1bee1b985e98bd21aea32ec2390b2f0c1413f453f8df619721f2c7a900290dce3b9861906e603fc29f83e50f92296453b89e7103623921f2c59707c914fe3b9861901fe14fc3e487c48a7f21ac1f243738d4e1af43b983730a7d1f9e3288bbc8ab317042048505237d0dce1b985588e1b03143f343738e1a0dca43acbe10c2a2fa23b9c0ff0ee50af615e90b48ee721d447389a30ee521d635383408bd70ddc11a83050f52429c2f582be8ee73a8453d409f893e1254052809f08ce1d7c3b9486b8a660dca433c455211515660768e908a7f187c022c53f0ab2011229fc91f0a7e24da431c61f14c5217e93d80dc90b312f433648578bd241d2429d22f0d8121460c58034909b110c4cc484b823e2032423c191108e15fc34d8b38908f06442c0484588820f8a0fcc1f90b124772420c3770e1d20f60c991d283c305ec0f0814b067d20ee41a823b0456207a408c60b24a2204241ac33d068a04ec3ad434380be0d0a40fc05f0eb60cfa408c57b0d26472a402c0d705421fca141c31d05051fce1d591968f8b1af435286a714c91e4e1e081b88ea3201415f473f82ee06aa304c9a30d7910fe5fc843f185610bc61b45539ab209fa29cd29b174d14ae6e183b4898f035c1d589a68303031c12d8952824f046c0a240ff824e0f9407f901d03021fcc1b9c01904131784104851881ff131c1b986250c321f2456280ff15d5131e1b9861907ca131c80e81811242253c30c901d129219445de8938898f0dcc31286190f9223ea1b9c75106831f4435e428da266178409b852a841314042818608824f0f941048127051a41ac11e8341142203fc5004341824e154c1f2828d20d608f410491d0851b08241f2828d0c3218941a08fb5141206044f9434187ca3ed4146861904120d04093908f146d0d0614682090c4a0f940c0873e851b0f947da83e5108620442f041278f8a0a3409389150c322442093c28d07ca0824263861911b2049c4908373047a0d0427a921c898f0f941048fb511b90a3610483e50d6a09745ee81811eea131c1468539141a18944f9453987ca060429c83e517ba1ad412e8f75098e0a3446e82098f26082430c87c9103d208e1438a8f140e18da40fc127103d1f2642183e48f270f9480e879304121864488862507ca060447947938f261f1680e83e48f27082429c857320de1864490453987ca14e40c0c25d00322c940c045398c4a1e4a104c2090f9214e2104c2090a7324543e285391249207e841908516ad20761908b4c902308845a38810903704c488e4609a58608fc01a41818b6e1ad47ba86090816060240ac3ad06c9204635e90851021060635a8dc322f606021f9d0c707e514ae8f380190bb21a5c348852a8f1f047c48d878e8a97152c57f478f997e31246a6878f1af91fce29987f2902732fc6be81a31b51204634386a3066228da407c155101b246c71e4805a4d60b0a401cc2319ca05bc6cc47f990ee146217bcd7d1cd239c46ef8e151bfe39fc8f182f68feb3b9408d47f38ae61af2360c6c1172d1fbe8ae84c10fc11fb679783648fd70b5c8ac47e783f60624439421d843a191a3f0c4ff22b50d561aa836a8fbf13fc34e435586320d540ad8117067d1ec60a087b08fbb166c0f185808fb7027406e473d86421cf41c947d780be06fa295c52b0a3d151e3eb88cf0a8e28023ebc53924b514de29b90bb16f914de29f85368f7713fc3dd419b8232066a3ead05908991f2e34d90810ead0f963e583e50c3e1f4484247cb87ca187c3e547d18fa22de42a3893a8fa3156429f89248f972f3c83e8b928f933a4c59a47b1827200d220ec4f90b1a10720f2c25d0d6a0c641b9836706d607940ad81171de50f4e1e984b287cb0f943d84129831a04a237ec6b50632006437e837304ba299a1f2c3e50f9242145c247c987ca41da3e1c13700691eee95b82128f730e9c1ba926c85c70b8c0a147b58cb6)) (q (ReplayFast.packedGroup 6 0x33aa025c07706ee08cc025834524fa1dea03bc56706ee08cc0258135027e04ec7a980e71ab2013403b80c1018e0314064830b10760f2c01981bb085a090c11e81eb074e138477e8011082a0ae420d83f283d70ddc025823300ee030441d8033018e03141218235217a08f4216804d0ace0ed40f5818f07ca109410588be84873e6c75f83b48467159c1aa8fb506aa012c1bb8243011a479c1194355809615b414c842b06aa07ac1b884851c7d07ae14c848705ce10f42188af315962bdc56b91230b1600548ba84f10ce607aa215c04b0ada0a6421b842b099a10f41b886f7090b1bf4008443d85320b9c5658af716a62b5a21bc4e71d7612e424e809d09dd0fce00883f28863139c3924355887a0d54217843118950d5662184371ced0a0e5798ab309aa2b5a127ce711cfe18c46ff404b86ee012a0efc18104363a7c3f981968393077c8b5418186364b6440281968283277c4e689ab119a26944e2407987361e6a025c04b00f2155c060848481a7439432440798ac2034c025901d03023e6c19e8ebf068a09fc13d87850d360c74243814106060c2c093825f03923aec239846d09d601e20c0c0d30096088411d822b049e06041aa82830112121610292ec86ab09f42ae8357087d0a0e13e901d050600b404180c1019e104c24e84eb00f2131a141cfb102720814093820b07c617fc3214181849e09f4115823b01a640742b0804b004206043c28205024e072422a8ebb08da11dc273807905ce2b2c568898915ed07262df83e3039218142ff831b229a192a127c22b0476034c80e804b04c20c0c185828301123aec10281270b8a11cc23684eb01ba01e4127848501a60a0c025822b047602240938473203a3aec236830b09d601e4130830301ba093c01885c0849f13849608487049e1fca141c30304c208ac11d856101a6012c1aa8785040a049c2e283e30bae15541418b048baf17141f190470c9217c418d8b0486ab3ec41aa81390b83167487388948b3b49bc1d385979ada0d922b0c2350b2d155675d88bc8aa3013471f454597e2265c55585fd176514ae4aa88d31821138612e8354811b304c04644c7905a20c4854882e891727344d789d3138a21c44ae40d381a6159c02585510679121624382838d6e26da069c04b01a6159c11e801105050a1602685f881a7012c1428567009a231406980210f0a223a069c22b047608f4185830304c20a841aa8785040a049c71f85c10df215ac75d85f1081a230c06e84c7090e10dc21e404d809a034a22cc51910161d02142c285009510fe31183ca87e7034c3338e81087e2232141d0a503d6013446d41eb81a607ac2c98e7c824f1d6c3d8404d8aaa1512025c3770506013419e83450d2a1a640258126849b2c1444a410184d245ca026c28306ee0fcc026826f04ca08f411a871721c649f406380c5019204041e585650532127c1268ebb08b200443378de1198239dc7308e6b09163a0222cc5bf11624b048b983b509c20cfc3d78396849b0a0c8718101046a1c5c1f9823d093e0a642b280c9018e099422c824d002219bc6f08e771cc239ac74084850ac1116614190e306ee09bc93e842d053215941e58101018a031c1f98235047a013411587170b7e22c48238649076a42f4563857f028a40a421282e70a55109621281830836188431288d886331d7c76e864885070a0c1bb827f063208f41bb88ee849b3aec874824d0c850c66141837704fe0a641f985bf1162116418c82e70de10c662ce823504760a642b2845907e616fc1418377063210e475d80b304fa18142eb812702a9175e21c8603087a14fc481459d846a08ec11082990aca0fcc2df88b108b20a0c1bb83191122139c1e5811f0f3a23cc2eb8ac7024e05143498119202e02cc3de85930bc90a0e1bb83f3060a16747cd8283067a3afc1a2906b0d322c14809801f1026159414c842b090d204e75d89c30c9516761bb823d0aca0a642fc88f1047a0c0c185837707e6204c1de82990aca07fc2ce81d722d6388c243481387e623c4181830b06ee0c6411e8565023e23cc2ce881291e70b9c48048138aca0a6471145e59236204a2cec5e50b3a1ddc82348f184c208f41bb835511df159414c85f891cb32c46e782af1be123863cb825b208e11cc06e48bf9d76192245ed0e90c9517c62f890e89173003432245d7917e22f446085d7117122563678ead001a171475e46cf8c8a191c044820a887b398472d843d186117fe30190e88be3270c2ff90248917122c2b0c5f10d9d14ee70f8d2d069637621f9c37707e614ec2b08e3f06e62252458c37111610fce1f982990aca0dcc46ec3771c7d236e7308c4b085610c48d28e7683b73ec40ed87af24dd188e06386228f3b226c2f28f0709dd188e06b81fe8b83188c8b9840d0cd90c661e18319112d15ae2e0860b23e20f8a1aac3190d6a0d9c1d783190d6a0d52295c96d03d6204a178c2f10a5507ae3ce856b03d62b62461cc1d189a18c4620443f9da2230a03cc43f00f123665c18ba50b1a2f8a469cb91176e16345f94557a1c601dc0a083448a8b15142ab853d124d151649e854516f5233e71d8e2f0c6237b2462c88f0182033c277488f840a146229fc53f1d02385c33b8e768b8719443278b8a8403304c18d8ac70b86223a0c1c1830401170e34c85c10b861ec63d8833e91633ec43d486b50235) (ReplayFast.packedGroup 6 0x4ac11a823b0d6e08040ef87df07c21f842c0857b054206442c2902b0732125433485910359077e35b833903be06942c986b709161a741f085c50166199c1fc8b0324ee386c70282ad198d08060c0853313d5077e14481de830304e43c2802904560ddc3e4804b040a0f0c0a0812b047a08d411d877908120f8c22a888f07ca0b4c10082a10d3e0e640c084770ab20d141ff81ad13bd0ffe2018f6f07fe2efa201c46517190ffe4158bc8868b2e445f98f6f179906061cc8139005208ac1bb87c9009608d42c98181034a11cc3af8075078230441a242d387c604e419c812b0d3a1a7c16983f30796078444c915c87e740d4213915c85a711541f983ff0dde0b4c201905b0ca2282a1ffc48b034a11b41ff83cb242e06b21ffc1ed0c4610dc872864d0d9d0f963c28857111d0a861e591970392109c31182b9054107260e483ca87bb46ec4c9894d16aa3a6c5d641ad933e232c0d68b28849f46ec12743458d8e256218ec3f907fd05063c28029009609bc181830b02821d141a283ab01ba101c18e844e8757061c11943458f0a00a40a0874510820984137823d046a0ddc1e1834501da38fc1e4811f08360dc4857871f11d2239c30f88e286e314140c486110e190d160a0831d9082158a127cbad129a0dc45e1424b879206ea116c75508990506014830b04de1e14115823d046a08ec1bb81410cb6049c2bb811d023208b4125916b077a1d7c25f84c50b06093a18ccc271b3a05a4697424f8ac603b4425424b8052439c11687850282196c08c811d06ee08d411e8577045608ec093826106160c0c137804b0ac603b471f90290496093c82c90070b05093e08c811d081603742c091d706e603f40f4811f0e3e23a2125c0ed0ac6168412592291945092e2c9837305a606941274233875645aa116c02904de012c22780290f0a050411583770476049c2b141f9845a07e4309922f0a7107e60fc8baf0b0e2e2a116c22d0c261b02116c1f9178905664cd8b5f176e25543078bcc828300a41378785067208ec0258031028a08140a0822d089d05060258029047600c40a28785040a0984185830304de0ce4116844d02821adc0ac8cf90496082c1f14159805208ec018814500961e141028339045a0ddc1e18533046a05641df9196845b10241ee924082b300c40a2826106160c0c137812b089a13340a086b719f20f8c2e288590fc205640f6822d06e60fe421b415984de02cc0ac422d8b26251c0f7c3f9034a3a0a0acc59305ea05641b983f90cfe14aa0acc59305ea07ba0a0c0310ef2182c2b585ed097a040623684ec805304041bb8345067a1a5434c831d1f361e14119866b009601cc03a831f1d7e00a413b8141108242848e782bf036a46a474583cb11c21e2c0f484ed0572158c07681591c7d069652d822d21fa17720acce351c7a382433c818282830ddc13b8345067a1a5434c831d1f361e14119866b00961a6c0d285eb08120afc78d83e2805304041bb8345067a1a5434c831d1f361e14119866b009601d434d8ebf005209dc0a0815904be0d5c06b80db0796166c81a857c82b31a6c12d84092526156438680dd02b213242bd42ef809206cc308414186ee3afc08082771d3a012c0148841067a03b42b18f9b046601cc940831d063e050412f83e505de1b3a0a0c3771d7e09dc74e8345067a1a5434c831d1f361e14335804b00ea0c7c20492930632370c17881e507963dfc5978140863323846aa81fb07962ae418c81bb08da0122014c04b06ee0cf434a8101068a1a6418e8f9b0f0a08cc335807300ea1a6c0958ebf03d61c5c80983c30a3214cc01483e304ee3a740d28995252611dc326879509160a8c21b81ed1156232c1e58579114a0e647b7443785b6267c5578ef717750b6e28780668203012c16d884106ee0cf411983450d2a1a6418e8f9b0f0a19ac08084370ac603b471f83730bcd10966b38a5c87cb03b42b186670b26109407685630cce0f9221bc04b06ee0cf411983450d2a1a6418e8f9b0f0a19ac0808ebf06060c14218c29f117110ae276844885b70ddc025823300e60cf41a290130d360b6c28c442586e60fe431f8a5b1cfd0f96740894707f10b6e0258377067a1a547cd878504660f0c1a283050d320c7433581011d7e0c0c14f807525021a6c01483e308aa22e433382db06e60fe431f83e51e2a4b9a201c2d31e2a1bba16dc04b06ee0cf411983450d2a1a6418e8f9b0f0a19ac0808ebf06060c1414f85331172199c4a382da87e7266c5c88aad179a21c45db410188120402119c37704fe012c1bb8f9b0f0a0c0c1f98841106a100c119441b8b26203220ac9dd17da2ab4548880917e5100e2048563089d0fce1bb83031f3608cc025841503da0fcc2b180ed08a613340f285ab080510561bb8f9b060608cc75f83c307e6158c08f81e5124e23b44ac88e9127a15e423043f386ee3e6c1818233067a0c7418f86990d361e1402587c90812113494983e310b212f423690f683df251c295868124fe304411685dd14b607ba1f2cb8d151a34c44a84241906a08bc120881e86e31624608436788da400a1aac96914ea23ac74d8a5e85b70fe472342d38a8a2a32121c36704c20f2a119c33d04f60c7412f41eb9d8e226c1e541a586ae10fc12f413b85b60b4c703404183460102073ce171afe38047288cf7034a330203bc7a70f56))) (q (q (ReplayFast.packedGroup 6 0x34c7fa889907320c7c34d823d0d9e15f4073851b01da38fc1b9863f07ba1052073c0170ac5034e44d86990d2a1024949899522e619940ef8265076a03148f6404986ee00347d883c300960cfc34a831f005208d4046823b0eb61a6434d8ac7047a08ac073870f0ac603b402480d307b2101c37f82a50cce04041e581fb03fa03742cd82f30af60994407410186060c2c13780dd02aa0dc420d40d38ac605b41e581fb03fa034c1528667020216d417941018cce03b42b1825f01ba050438f80ad012a11c42bd902b0a7e2a1c5408cd31521034e069847708da02b404a40498d321a542048049252645cc4ca84bd04ca1142073c377001a3ec41e1804b067e0c7c0148235011a08ec3ad86990d362b1c1158101053e04d409c825f02b2039c137816d02aa101c229851d21ee03b42e4841a81cf0f2c45984270a3615f4076871f08360d540aa8717020a039a0b6c26f089d056608088b882731a6434a8409009245cc4ca826103d504d61bb800d067e1a6c0b6410586e60fe416d4101860610fa024c60d1aaa09841328e9d0796077c082844c801b01240148377001a04d408083a7226e0eac1ce81c88203003409f8135009200a411d823504560ddc270856301da056400c80ff0f6a04041cc83af1dba19a40e686e9027208cc33383f90366380c1df8b32839b03b42b181ad8b260b4a080c37709c204d419c8235045606b408085e6835b035c12c91fc82030a7c0804159801a0ddc09f87c482831d542249059080e1f6c24c41398cc2402415c411f8fda0f2a080c1010d2222e2068c5c50d9e3af4337400d8052012408f83770672225c3d48119023a00341d7839901da158c270823d0466034446e400d81da158c1bb84e103b600a411a8cab06ca098474e82590796109c45c800d0afa38fc07f8140823f047c02483a7182604e4014823b046a08ac1bb859d04c20a8208fc3770092138401483390096047c28c888f0d261a5c28080cf2436105c2da4141834a0fe473f411f82720ddc02484e1005208ec11e8235045614cc28b811f02b21a4434f81ad0282006407f863f0f6a069411381cd03bf11b432441418b2605041cc83ad1dba22e433386b907f2069470286c7141506b688985c90f6905062c986b9034a06b41b28e9d04b2003445c8140835b3cbc0ad83cb01ae036487388950cde05020acc377009213840148339047608d40258101075e0eb40f0815b04660dac132815900321ed405983d9045905662c98377028a069472141458ae61ae208fc5170a6604e41bb804909c204ac014823b047a08d4057811f0d3e05141cc83af03c208cc0ac80ff0c7e0694363415987321ae40d286690d8e06b20a2c69f0d2205641b282611d3a09641e588b9001a0fcc213814501fe18fc0d281cd87f21b0a0acc69f0d223cbc0ad8d6d1f0a0f2c06b80d922ba439c45c800d08fa051407f8b1b034a35820a2c6b903dd05061fc8e82823f00a411a823b015e0ddc02484e1067208f40808399075e07840ad823306d6164c13283c1023e03fc31f824f0a55047e2c98319123633146278dad0f7e3602080c2431e5e0da2068c0ff02b20f7431f4049805208d40468339047608ac0a2804902021ba40684101805208d4046822b028a017c02483ab02020ce41bb81410476012c0e483a9002a171435b9191023e06063aa8494823f00541e0864906fe0e340648638809300a411a808d0456051402f810102820ce411d837700920dc43748233206a0f2c44c86b7232215ea024c3770786051409f8135005208d4046822b00be067c0808141067208f42c9818101da1adc0f28049044e047c1ab889b15723fd48129191039a06d41008e151ce232fc73f90cd1bfd07362c982f703f238fa08fd19103bd01261bb8029045608f419c81450282040411a808d00be04fc1e1818103ca1adc07681352322073455c841b0782047c02481ba839b1adc09f80ed0b260f0c046805f033e0ce41e581af036a40940698667054a073469985271c2237dc65b8e530b861c8a0e6c0ed0b260734100c1a503f2251a0e6cdff1c2a35f40e68cbe81a7171406941e581da164c10041df879606d424e4181828a04fc2b140d38c86192417580d282031e1401481450e8a04d4025884102820ce411a823b06ee1de42048563020200541d5818103be0ea41024101805208ec1158785028a04d43a2804b0812050411a8377020214141b8855903ca08cc0d783cb11320bc41da82ed102108ce527857c83cb077c44c82b88203012c0a2884106ee00a411d83390f0a04d43a280ed0ac60f0c3bc8141025608d42c9810103ca10540d28e151cfa060433a86931cfe0d64178871f083610945344101881206040ef889b0d26102415683e3089201d408041df879607ec0fe879711c2182a0c0c409110905160a0878500520ce4115823d04760ddc0c08145023a046411986b703be1bac1a28ee5072e19042c04233805208ec0c08145023205043c28339046a0ddc025856303be0d148b582331db204641cb82e90b7e081408d434583d6475c21380bf0795077e0c0837701da158c2c981df05a7069471e4205855a01d4102874b08161122156c27d0c0a113a102c0750f2e2132100c1831c79077e0c08029047a0ddc07685631c7e218c30441818f0a081428c818102721e14014822b06ee1f2410281410672) (ReplayFast.packedGroup 6 0x2ef4550420589fe0814840844301a1081610283e1060a1c32102c3e50b820d9465585eb031a0812301c25d118e17fe34b887f0bfb35b411945f7a2f61324261857b136a056c26f444384ba1ad42028443139235b42be40d181a20e2a2f8c1f908da0f8a2f6c0110ace01342ef855d0b8e1a4c1c58593034a39f2102c257006a0ae43b782048a7322e429c82748bd704f484b45e98022159c02684e703d639da068d017031a03422f2c6970d36486a1f2cd6d07ca17022efc43d0eba04f42904207840e14622eec25d0d6a006c0398a6704f61a6c95a45a1864a045c2d045d79e422bba2afca3d0c2628d2114c4e70abe08a22e4c32120d11346517919b141d08a60f782991cb607ae0f58bcd09a22bca10fc229043d0e2e84491250176405c21681e30715170e1b58bea8b8313fc11945b5954a3da4517413982722fc22d5d08908de0ba211dc23b089d168612e9284870b0a0474e87210709152e2a5887a80a7014c1244539a56e14e21bbc3772509167e3cb864480571b3c32484c30055165e16082bf058e02846ac87410eca147c2228137036a06cc01a83cb24de158453c459184ae08a413b457784ba1ad41e58405137e46622b9c82705f115b606b80d90ce115ae0ef846d057612722b0c3050416473c6f182bf07c606d42398fcd0e9a0f2a160c08705810156050823700e604f402a455d805e0c8c12b8a668aaf4b74242855588da12522a8c7d50929151614a82c48a7f062c1cb4539841e0922174c2e90c8512ce236803480df12cc34b806e8a57202c7b3846d04810ae64da82b88a4f139477c44c7814e0c148e787cd0522131c7b3872708da197a263c0a7239e131c5c0451b9932174a25ec469097a125228bc13d2411143677e8755250e1d220e5c769039513ae3a0828889c3191434b8699039f420414481370a3d072e0dc8c950a3d00a60e5802919f9072e0e581cf1a5912662338498898f07f40fd83050f9a0a4406e84691ecd10262048266800b370c00291f1139512e68a88645053a00d21e1c797078512ce2378990878719143218cc9078501be23791252402211c03744a3822e009a24dc8fd0ebd121e3ba8380890b12141234161a17e05841948392890b0a742a143418bd2187c4d185e90c3e0d0223ecc1308fa304c18d804b09c613943af878310bd11f652a809e88cb1934344442b88de02f438086970855118614b90690dc643143af44538702193438944519fe6050a227c5bf0ee111262d7844e87df178422483ef210a178402284498892114430f87d088a3086429b8448889f088c2e944498d7e03fc30f908508922a4c4ce87e512ad11260068a3e88870dd412e8405137e3e1221fc0ff043105ae46b917702d5077e2e281de887b140428c443780b21b42131c13704c5084e00682128187021c0614065809e019215cc7d9057110ae313850c884b072c379441b819218ea20ac0850945102e0eb915c840308641004083a29e08946f18083014210243af86e30d32082c0c5908c86ab0a5c94583550036007c84b840b0d32491c846440b817a1b8c23c4409852e1c041ca8fa509861e22201c29720da1e043cb88b887ff4a5c8c843f38c9a39721f5c4ff212e40d411943e9a3520a9c01791fc867f0c841d390b31db60cfa1f3c3a714f10f960f3915c87c307ec7e643df8bbe1dac7d5421b843644d458283ca87bb150494743d59602024c4dd417d818a284a030c17d00c10f0e23480dc871b41642cf8646857b0f54259405180a20af219ec4e71c6908be58a838d1601049e1408455200502de05b833d045e049a1dac3b514d21abc54443b58d621acc5c4439da12e222a1c6c53516110dde08b8a6686e31ba423585810af6271c0d9902b09350dae5b38af686d3159c2a8424f849e25520f7c1ef07bd0d6612b825908610d5e5c18b4f21562efa1aad28b009e0892035cba3009e01ac05484950192481a1a2c0ff0f890cfe2cb839286730c6448d42058dd2081218fc5930f1d089e105822700690c76367808704161e8401a42f781fe1aea179c0ff13590bae2d785f685d313241bf42b185022c4a0b2c5b30c6901de8d4886a804701dc011816505610b6e5ca8959029e2a52169c95112aa19444ac40d18b8e0342156c1db0a3d0a9691f849c81a3082c06880870d9d0a868128ebd14a50a0e3ec86e90af9093e4a6865312b1090e0c7850508ee160211ec6130e1507e620481f884771714113c22703bd08d606380c90cdd0346333820b0c7a0334068422d9672166a115c8171695081623b83e283f30f64203837e83df07bc0fc8b4e8403200454241f987ce0fac58e41ef87d20fac58041eb9d0a0a0a0f2c95523922532080c1010c7d0786309895483b71a5c60d8740839b053c5c841c98a661ae20bdc5c5086105b630989d682b3249c49e8917128a46f4482414197363b6c13e4139978e2f2209ac98d00cd04161fc8e44820321d430c861f17ad039e7bb8ba681a707e40c1408d81fe1ae2024c31d0cd100a60e98d70801b012c1bb800d067e0c7c01482351f62023411d875b0d362b1c11583c300923b7444d889901a60d5c7fa80e70d9e1c3c2b180ed020209f403a810508860f6429f857b082a060c1b98e7c820b04142bd846b0855041655c879281cf0ddc006833f009205ec5638fb11136012c0148235011a08ec3ad822b1dba)) (q (ReplayFast.packedGroup 6 0x80c06c83e103ae07740a6866f24de147c0b8841704fe086c15d88b908f6061407f80d3020906167168e431a5e0614719852d153d086e09080d906ea0f841e5825902a20aa40eb814d24de147c0b88417181219bc0ee81c11956095c16186ed1bd611e40ab848301fe389c7108e0d184e38b47218cb3008603ac16784b11e59081e8bb818282af0dd40ab83b0840701a40e28375024232ac0a8825904ae0f2c13f82370406081c0fe8137035e06d406e8ebd24de0b0c15c83e8840f3b1c0b88fdb082e1132101c3750242080a0e2c3750242054412b82d104fd04861ba83cb083235b479781d902b6048c1198593024203b42b18e3d1c3a38246118d6f19ca075448d83b301d60b3c03e803b0262217449584ad045504861ba83cb03b2056c0918f2f0a3d038e1b1821a80d30dd42b3804d00d2067c07183af074e17e42f186b504ba157412981211ab208949428325037e081c830412186ea36640e18dd7184609d40748305160a1b846f784a10241070e0e281c31a5635b46b74275868e0ad4515425386ea375c1d383ad068e0ef470482cd04a63d6c39882751ab249f461c42759bae38241668c2304ea03ac17c82a921ca465459d40e386ea0c7a034c04d0ace0dd41a380691ab232bc22783ad075e0e9c7f78d9901c60a142f186b504ba15746eb829f05520c1470482cd0ae50a7e1ba8347053e37bc6718f5b0e62168c704826f1b9a38fc15780ff03950a162b38284889f0dd40268567063f10142fc4069809a159c1ba85f906ea1ad412e87b90aba10140348def23c23b72034c405075e0dd412e8dd70f72308c1a38faf1eb63c9439886d5089e36640348ce50b423e9c0a581430a4a013c18f444f9e6607fc07b8e090b4632ba202c37504ba375c35a855d0f72178c1a38e1d080a15dc8e18d6d060a2c1438e8d6f0e7237ba183cc251c4a366c60883068887164c5b8891b184a366c6b88f3b19cd10c62f78da51b5e19dc6c743238d860c8a206cbbf17aa2f8c5c191a117bd0ec62018be2808b01141d842b59ada0ad216fd27f12a9000e7b9800305bd102e0b88d5688072efc5c1898f07ba25121d8c879242a1ae21c1d059234a125217dca2f13a624f480e8bc9067e2a941438bd1179a19445bd86ab0d8645e431b8585034a0bec5a443778d6a2c9412e85b724350d761ac8815086104d680e833f10860fe4191898d177a1b0c09a89c5171a2a842c2882286472fc4505816517d50c7627b84d2816b01bc05a4307807e3df2168d2b504910ad67d381b8854b1ad41bb424d9d32325211dd2a91395040e0818632844f0a9427342259f4e06fa04dc32120d242341d8821f08060c1c04d421f8b8a062c10585f50142089210ec95d025a23320b6c16d13b9086e01c8ee502b508160b88b60839f0b0c163820f07cd055e0e783af01b2035c2e5866f034a164c8a88417040a055c1828fcd03da07640a885190a66084e2d38bd1179a443c5e14157839e0ebc006815706b21a5c655851f0256084c28c81d921a614cc83d844c842728bc4e9822306b9055e06b804713920d94218851f02ae0b42102c01103b7159c0268e7c839f0ebc06c800d0d6a09744e489bf244e15dc28f804f0bba041c24f41cb93a623340f8895c831b06940c6417b875e036406b800d0cde05ec1828fcd03b20544655864308f205c428f417b81b2035c337821d08f200cc0bd418d831a2f444cf8959172a150477d418d931a1b1a0a6c427081503461d383ad075e0f0406885ed039604dc28640d18a2e1ad412e85bf0b1e486c77e869b06461d5c3a481b9044e15ac206856080ab03440a683a7075e06341d683990b9617a40d283bf00aa095c1af835b039e069464a8741027a09b429081ed0a66169c5e88b7b246e2e7a02ac20500aa086c0ed821284370c8c10f42138a3e04dc13e820b006a01d415c80dc840b00342e5821b09be067434f86c713be29045f991ff17d50676840821304ed063635a825d0b7e486c0ce8593034a06320cec62f0f95063627381eb009a159c73a414d81a2063410281fb0a2e035c06c83e1060a08ec3379151090a1d5c0a68e9d06b21a44270414d8b260f8417a80d706ca011c4e4921b033a22e428c869f04960a04299808b056a274c4e2814d139908ee12e87b9139208ea102c18d040a00342e585ed098e086c0a88365195642042f8848506b1081635a85bf007210120c6c0d1031a081406b80d907c20c14126818724dd0936337821d14de11e4840803300620932102c0d1031a172c2f481a507060f2c0f6820500aa086c1b282570eca14cc2d38bd1179a2f0c4c6831c840b0634102926f1ada06bc10143838dc20e0c9378d6d02a232ac84082b909090e0e182818d040b081410d8cab06b10c763298066857311cc5a1421b82b63e9c281851e840b0d944e48fa70a3d063635a825d0f7210144df819d02b603140fd83e1037609b418280ac81a313fc0c6908101a2113c2b8837116c1063610285cb07060ebc1d6927307ca17a42e085eb02ee0634105821b070a22e414a82b920120c721c2c5eb075e17040c6820b075a0ba423a847701ba00d412b838485d30ba483c4385801a01d429c421b875e0e6427f8305077a1b8423a90790b0a4024325821b070a1a7c3638aae87070ebc1cc92730d6a09742df921b061a00342e0860302ee19342da8383155e) (ReplayFast.packedGroup 6 0x1a4001856301da3394000807300520084182826f1b9a38fc07f803d081900a61ba80ed0ac600e435a862f04ba10142ae8757075e17fc375402186ea01a4001856301da33940008021008a00a407683750ac60ebc01c8075075a03742fe8d2b0bfe00ec07f8e3e80770dd407685630072179c2d5847502b215ec0b18585042500e62c98e3d12360ecc098892b1682278c5a54029808a0f2c1b280471ada07641198039035a1a7c046402186ea01a4001856301da3394000807304ae099471f80ff025e00841d3835b06be346c0d686e902520a242f34021833e03b41ba85631b9a382470e83cb059e07b47e08caf0362084c2c282830349000e034800100e60dd4010862f04ba1d5c1528002804301a4000837500060084134804500520efc1b2402984de10647d383e5022e3e1406c8ead0a3214cc2228029034a034c0a240299bb2373c7228e2b0e763892010c37500d2000403a8003005204dc010804504ee047c1d78fa710fe0eb406e859d00e600ec15485910bea1d9415c8407088e0f9c3338263098211c455c810501fe376c7218e0d1a5e35ac71c813b086d00ee014802106ea01a4000804504ee000c08f83af075a0e642ce819d21ca1a7c01d85c1070a17dc0d982f3009100ee17b8375020a034402a840c805300841ba80690002000c08f83af1f4e21fc1cc859d00e6050c0a5811b0b821a7c17b818c80430dd4034800100ea000c039825704b209943a08021075e0e9c1ad835f01ba1a7401481370eca00d414482a1088e46448d48597033e0dd433384cb0b260bbc01d82f307f100ee7078df5196a374c1658fc080530ebc1d3837502960b5c2e08029057e497c320818080531c5c89a81228043099412b807306ea0f2c7978cab00420f843b28597035e06d4223844524de17041ae8e9d0b26041407f806080430dd41e58f2f00e6095c3a0826504b205c42138ec71fde06dc2be926f0042473c33780e300ca03fc2238e431c8e383471c867703050086937825904ae3a74937841706ea32ac1ae866f021a038a001c073002e095c022851e800301a420c837500021ad412e80210aba0c1413d80530492177401d400180d210641ba834700520c14000804101da158c611803b028e067c03883af077a3e9c6cc80031a5501c60a383651ada3cbc251403b81da158c611859d19ca00ec03883bd1b32200c0e181f5033e05ac09740719bae0d1c1b28e1d1ada35bc38d8f3b1bde366458281d91fc101061ba8001005201a4022851f077e0dd4185830505ea10641b28d6d1e5e3e9c1f2811701b2079c7568041027a06ec05685190aa2133422080710306034c3404071984a366c6ec8e451c5603a42a9404186ea0b8a000c029060a0dd413080710256000407685631c7e373407f8357007b05b4111855e800301c4014825700d20dd401e926f074e1cf46b686910002061c090400186ea0c1419f83a724de010406c819100020dfa020c6e1032e11d4174403d80e200a41308257060a01a474e8041077e04f409b8035060a10641ba812101b207040fd8ead0d9e00f41b8870c807b164c08280ff1c4236746138df31ba2390c72382d501d201fc01e84b510b9048609e8765026e00d4181830b06ea1b847d384071956098c3bb844c80830c2c182837525e201041d7815080830c2c18292f10242055402082f309fe0dd40ab8101080605b44de855e82af36745bb81ca80830dd4071819b01fe38846ce8c271be637446598d7301d201020aac30b060a4bc41ba81518dc2052c3f7812387de164c0d288e5091504860b883751e6640d476384271e5e053475684171956038c322810d81fe12040c2407180520984181830506ea0d1c03880ed0ac638fc6e68ce501fe04bc0cf80b9100605541de81fb1ada0d8c0ad8e1d1ade048c24b926f229a37ba05cd255119901c61ba8071074e1cf4349851e80e300a41ba8071075e0ef468d81c5212e0662038c02906ea01c41e481c480e300a41828e9d04c201c405c909706ea164c07180ff1b3a309c7218ce902de246a071c375020a055c0bd40b9805209841828e9d00e20dd405c83e509fe2dc41f788cd128a26f446f40b984ae0dd40cc815b01c6006c156407186060dd47998ec706da05347568cab0c8a0fbc082402986ea00a413e40458d261792014c121074e01a420c8375068e346c01480ed0ac6308c6958045028e067c1e080031b3101166118e0901d634ac08681550172074c0388e3d0dba02fc25d84c90e661b9417e402982420e9c68d835f06b6095c1d7806906ea054402281d1033e04f409b8741006a0a84144919104fe1134029902b039e41e40d98105005203fc19c830683a30dd40a88045024201a41d38d1b06be095c1d783ad073205c40a585c104fe014c2fa811b1dca074415d81d701fe36746138d7306321efc65941d78b26069460881e483a30b0c1c6844d0eaa0942022c12106ea05441d38d1b06be0d6c1d78399008a07160dc824d0a3d01161ba8b7103321f7c2d6827f0442079407f85d3008906660cc844282a30f0409041058cce164c0d2810482430dd413e8375079601a420c82590242054407685631c3a38246118d2b01d60b3c0e8810d028e07f40d78d6f07c20374032807d09424794657410d9a56308c1a3815519ca432c086910082a30dd403481211956054412c83cb038a)))) (q (q (q (ReplayFast.packedGroup 6 0x35d2085cd4707a6350a055c5291e4635d4085819480b3120c0f181e7015633fc02c87991e4606ac007811301260dba055c19f0342068c2128ccf0156320a118c2311e06162c35586c307ba0b4a118c23123423c0c062858b0d5608d41ee841d126508d68ea861684633c0c1ee8904831b063c0c6422b91da0dcc3e788ec80c7018c29042259fae070210dc5890d9106665a88198835b1a8c0d6421395160ed2104d1eb14790026331800883f317140fc41fd83fa04d2101cb5110a24b620fec065021a012457781f595ee19440fa8ad680930dcc421804883eb2ef4028413595c207d409a8a4683eb0d1c1738ae0826b10fc57140db826a036a0d8ca2f111228c207bc30524de0e9c1ba83cb239e03dc0d8913c83d307a437d8aa483d32a9407f92f3153907961d0867c83c32a84476814f1489077e11082230bc22e920ecc7ad1309075e51389850fca29ca0e9c89d16f500a601489aa83a304b44c541cf839e249c49e81d10b1625620e8c1cf124e07444ac82d322e907460e881cf127a14cc2d284cd09e20b7a0e8c1cf1266073c49e892709f2161c299856f0b4a1154266849505bd073e2998772838b13fc2be9097256e285a0e0c1c111bd070e42784ff212e05b480b41c186e6234435288d50d7106de1ea809324b106b635486af17290676482911b1181066e017883c83331d7c1c8402980522a0a0cbc2c7057e02941498034831b18a41cb4185851e0562081c6510205060e7c88a1b0a3d06062a0925282f71e5c34440f18d56162c27a853524a6144c5a986c30d8e071c07884a905ba1e64297416f851e0ea41ca416d809e04640d9814280bf3d9c236852b0676151402f4151814e0544162416381420b0a0adcb4911122d2a02bd0bf2216058a012c0571e160092074c057086a03a4785815a82d71f742c940a98ad2120200dc01b065242340544163943615f20adc03f0049055e2a384d082ab05544a1894482ab18540f040e18e861b7c070412189520482081c5b1020505460de82812445051e0378014800b051c1728004828f428422f87cc82830a04433413b85260a7400a40c5801a28d40628150826b41a414b8fa50e02077c1ca84c31d5a105206dc2971f4a1c0426182351d5a1d42062cbe7028e04ec062830117860504554828f0f9a2c8426a8395031e2eb406d80c709da0e4434d80d7001a2fac2cc8589058606cc28f8cf312522d52062c14717ce0504554813b02ae199c0aa80c501b2061c0fd8bc30e122c8427684d5026905663aa9122826b04ec0a08aa9028e061c1ca8297026a3a2c5e183930d362a245f583f91bba39341a58d4b03ce228c73d8589175905560a38141155204ec0aa8be502af41a414b8699117105560aa8beb028e2f9c0a08aa9178631fc5d68865031e1a6c1194155828e2f9c0a08aa9027604d454484550e021b9c5f28bad17862fac356858906a1051e0a08aa9075204ec4508155052e22e434c8397043e04d4544800d146a051c4c9415597d604d454486ad07320552030c1f100c105065f58bc3026a0504544415587fa1b1209dc00d146a04ec0a8c993026a2a240a3c7e5129904ee09d8b55001a28d409a8a8914fe25320a2c58923b20fcc361413b93ae003451a81351512051c09d800d146a04d40848a888277275c0068a3502762c845e1813515122f9400a8aa9050e419c0bb87c7025614840dc8be70a6607b48a4413b828a04ea0a3d27517a905165e1813515122fac0a08aa900de2eb44a689e11711050620f8b888277275c5f28015155204d4544831321fe0e6c5f54135801a228400141299f1e4122091c00d0821007600e9164824319cc26e411f95220d04540411b8ad2164a086d28d01c504165908b27221e2ca2073c32116a2038e006800281a707f406e40d1827a1d02046d25d12b101d61408f0080e307a43a640698b72470414b83670ea61182032c77d15e501862a6909c80ab04b40f88ef680a301445628acd1592480c56540538b7247e47b0405190862b345648ac319962b2a024c6bb04321a8c5754047848a08c401a404189b6147a010c02110a62e1201ec26b041e0034124403ba11a1a6405e40398c9e08f2014c223001a27b2010c85301cd000e1ba800100060114014803906ea1f1407f856301da0ddc010403988320dd42ce85cb068e142c42191af203a199c01c803d01fe17846ed8e271c8e37cc7d787191eb63c9438a87310daa00ec1378e0d1f2e14642238e38807709f4613803f01c20fdc659848300a100e6581881a805300a407f837506d100a61ba8003000201142b3804d06ea210c01481ad0bce16e41c540038002000c13285e0800700041ba8003007219740208147068a03b42b1803a80830dd432e841904ba095c2e5850b203a0cfc0a0803d01fe17846138df31c4e098401f8e0d01d601b436b86dd0e2a1ccc1fb83f50b46120c1e68767196500f61ba82fb0cce0fe409a8a1f1be900e6001800106ea00e42b28299028e46bc1a2803b86ea09740d685e724e616e41ac40398002159c104402983d60cf2001c25d00020dd4001834506ea03b42b18021a03a179a001c00104ae000c07f85e1047e1d0497a851c8007425c80e825d06ea0412000c3750002000c0768563004241840a3811d022e046401c8365075e00a201cc37504d20f84014ce3f01fe08cc0d6402186ea) (ReplayFast.packedGroup 6 0x48320cec75f090905ee3268653038105e68358bb281e303c437d414182f2051435082f7028105e60068a2702f22a8c18881a082f305140bc8141074e17245d98bb706420e4414086510c6a1a0c0334179976e05144e6800d144e05040bc8ba5021a2ecc42180c51cae20745514179844642a47b080c50f722a8a0a8c00d144e0c244e641418df600340bd40bb8b8e00bc14e832704a202ec923412982060052012c613004903ae0758129041904d65578aad0ca22aaa084c54d01010356053846b093902062c481f280cb194c35486c50cf61b0c0ea82eb0cfa0b640f240518d52227a024c051009203c417340498092014602589f7026a25b40a089b100a22af404085cb02661f1c0fe8a4a80a305044d8804b13ee019454b8253009627dc084804b13ee019454b813512da2bbc06a8ab302a22b440bc805082a32bbc02589f700ca2a5c1888141136213fc1998a8f0256187206ac0d50739019602589f7026a25b403281fd04ae292a032c04b13ee01940a089b1061249d456f87b91495050656b8af702822bbc09a896d00ca014410c86ab001e2a5c8d0819d0d8505061308064826b01940a88a97028204d457b81ef15de00540818151152e07bc00a8aef02822bdc56b806515662184568824f22fa08a20f7c141026a054454b8065009627dc41980e7149607bc93a89b083df0a5c04188fd0442016485480c48283012c4fb814102122bba0a0c151152e18b400a921903de054454b862d002a019412791892316050457b41ef95ae2acc0328ad110c22bda0a8c065009627dc0a889b103de07d457782319ec2088472b823083eb012c4fb815103de04260868109149507be12989b082a3012c4fb831110660c141998f6103ea04ac1108aef02a2473c15f8ab303d6022c050829520d6124400b81ee83eb07d4032426195ee1f9c02842599dbe100415880c4839b073419b42578fca000a129c7e90269093e0288253064e1a6434a869b106616140328ad704ae063c4c8816f0e0a03f4136824f15ee1f9c577425380a2161412b818f211a094a12bc04b13ee25b456b8257025604cc55e909b0a6616940f5842b0bad095e02589f70f8e039c525425395de019457b86510b0a45d40284251864e1c0a127c2430ea61baa126c175000509267b08aaa847b161c86f83530a2508be2a5822e84772e444e291ff170507460e881b0846b290c4f2422b987635140b48da2843301442c58af681ff3f5c51340f181fe086429b86be80df01bc078422580de21720f2c06f1eb1075e0378f0e839b04b400141c1a45203120cec465018905ee0eb8002828b05145dd412786e6049a0a2c9db1741049e96986ba816b073408f408d801a000202ec99b132e19444cf400380062564169893d177a249a001c003128a00340e0805d00a608aa02ec93d00ba23040018945016a24144aa89a920d623340ce822115da049c15b405d816a0b7c49e80e711d225643568003128a16e400681c1135241ac110823f066e04ac1db8933011a051402e8916816b000c4a2893d016a25544ac8003128a023488780b990860312001c00312b1016614b85bf02f601f44894003801a1edc02c800311d1016603789550b9600340e087b3017216fc0628059049e443c8dd84a70892079205cc0b90456114c91a40b9801a172c11282211f7202e2112c00d044908c689780c4843b477c85c889e83e741ec11d41e7839e14820e2c6230e8d01ae2f085d9203a12ac8f381c500d5077609b87530e0600d20d5c469097a190a037c06f03ba06ac35d41dd80de1a840ee800d0ffd077603786a50d4e201c8c2806f0d4621543dc806f0d4220a20d5c37300dd02068d8813480ff06ec8ae81dd0b8101f6371807b852e126a037c88100de21b403e8081210e22d2037c06f114e22b445a808100fe422a037c07b0fa622040d5806f106e418c45641ab801a1fec8c2882480f701ec00687fa80f701f403d907110921e1c0d541e3892a127c0518152810f021c04480cd019e1f020ecd2690361069e3b081a39f060b1a0d0c1d9126506565418bbf174a2f8c3d28aa682ab00d43a9921282a702242594115843a2682089c50f0af22e52085c9c506822702074c75f072502ae60c8c170cee3052049c00d0361023e6a08c3502d2368202eca6d0b4901660aa894b1282009630f80c4801f162c3558f03046213541a88bbd0ca6195432b878d083a1b1c20f85a90a8214f41cf81f320c60164007817706f6068c212811320ba13cc27d845508c6160c3ac88690de9003e2c5823109aa1aac1a88bbd0caa195c3c686c7083e16a42a0839f03e6418c329853d00b202ac29a8533083a067c1bc800f20ba12440d5845501d2054c1e8812b0f3214c408a846309e640f43ac851d0b0620fc37a400f8b1608c426a86ab06a22ef432a86570f1a1b1c20f85a90a820e7c0f990630ca614f402c80ab033e0de40478093034e0094007810b00ba044c2918115207a30347528d76822b35147528c0a822714c415e868e80bb162c3c6853d0cae194c355868d062a14c40a9805d0919042e27e8317022902ae0cf83790156024c0d18d7b207a3524007c4e91e461cac007811305160e1a055c483092232f4074904118890166241819f06f243e421680590b36130426280ab0346124407481530912410461b40ab8156042c81e8d7907a6)) (q (ReplayFast.packedGroup 6 0x6c200eca3315062efc5c18175131d004e04b807f1086070c84b90a5039e14cc07f84ff003a004c3f084550df6010c014800d137a0512009d09700fe210c04b801d00264adc0068450806f2ef41ee805c8053042c0e589d324a6277a009d0a50a661dcc84b80970386007407f90a5039e01fc421819b001a050c027813500ee01cc13c825b0cda3b6c13f80370256015c88984830832023c0a6842719f607fc1dc8755061a037c04f8013054602c44e9858b13bd004e05a814f005226ac04d8012813f0ccc50e409b8f4602ac03686dd0dbe1ccc3b1809b1b8204846e4409b85f219e4366408f813e010c04d808f1a0636146c186750169027e39781ca811f17542e7808f0cea34846c581691841026e009810b0396274c0c089de80ef007404b81c3212e444c971813506161b84181875f0322176a021cbbf1706263c1ee8be2803b025c03f8559212e444c00e847d013e139427181c10ebe3b5c8e7401d81fe01fc421801d0682425c095800d0469007685280970086073c07f801d1156232404d8077069e29f204dc6d903d101de0f8841f12cd010e0a683ea803b42940e1807f003a0f14021849f03460b0c2208076808703fc0e1801d078a01fc4219097038200340b685c11b8610c404d8aac803b425c04b87e108ce01fc2ac81c3214a03fc02b91131a120784021804f003a1d6c05b401d803a05b48ae85c11ab602fc06b8d93054e0df46c34097816601fc42180ff012e03961b983410401025e0938177028e425c09f812b01fe025c072855b1ed6047a072c103155d025e0e19097027e4294093816d028e01fc07f80971eda0bc417691a7093d02c66058d531aa234fc0758d22812f42940938189212e04fc0b681350b3606bc0a3819f038604ac0e780ff00ae142c2418419093e02c40bc8441045605040c380e5190a34fc1e78096830f078416d839b023d050669a8d9f02d230a209ac4e30931049e8529097027e01fc42181c3025614cc07f877309fe160422a8147024e2aac55381351e29049e8ae85850206495c08fcecb13d9040e7658a4081372fcc08f8bcd083e2e4203fc1c3212e42940e7853301fe015c27f800d0d6e026c255807f02da029c0da915d0b0217040a387bb098202fc2b6857504261af406283f90206077c0f283c51a61040e06283f903be07940a78d0d1a72347c6808d1504e6349203fc09b095603fc35b800d02061eec24f9097026e17ac85284ff2226138c223807f031240ac370907904f211ac10b80348207026c059c1872245026e07f86b70386003484b9113040a07bc04d91af0fea17d48e7409b838603fc35b800d212e00740a084ff01361fd43f582d700e61a7419580b30322040c0ff84e50899040e07f86b709fe425c0e1800d01360b5c34e87f5003a0cac059838f0fd601cc3dd90a503de199c0e782130a66015c35e80c507f2077c0f28103029e34346438d15055e072a059c1c3001a03fc35b909701361fd400e84ff05ae1a74195915d0b02170426080bf01ae176a04dc1c3214a03fc35b81ef001a425c10281cf025614cc02b91130bc2127c0358221047e02cc05884e3038a40ac8aa80bf0136035c3a78887024d07be0069097009e05b43f585c1235e3c220f2c029152242a454141df847628720eac7c70051070e00681c2838313fc84b84930b0200340b641a7834a169203fc4ff00fe124c2c04187814e202c271909701aa17ac03f81370312069c01a4179878a0f241258d6d182105460d282070041015650e897b00aa2a820a2c4111466287c82d414189fe416483c84c502d5049e33383f902060cdc50f4103983e36240b48d1e81c306942b740439b2a142c2418419093e324c22384410086303c6cb80e107e103fe40580e28163127c24e84472485026e1b98843128d020e027816d0e9d019e328841080bf186c0244005824e2edc04d814501622e940068a270442040c1548141060a00140128613233e29cc356805f1546020c5d9865100ce051202fc6ad061e0e6c1a6889f090d001604d8145001a289c0028b0f01622e9402f85cd07da2cfc5b786ab01fe2a8c188895f0d1d03fe0a2810302822dbc110808317661f9c5cf405f81622e9411081030282017c5518083191e2eca02fc14501622e9464785d11766017c062409b813629cc00680fe813700345138f611546040c437814101362edc0068a2701622e947b08aa3221a1ee40124103828a05040818015176e003451380b1174a273411190a9018a0cc493a868714e63f5432680668207003451380b1174a27341118a568137026c5d940b1816208e40bc8bb704b202c60068a27139a02c45518bb70462014c5d940b18282407400a4005976e05140588bb30ca205040028ba5241e48644e681030b5a1a642dd85bd04062fec5514103800a17645d240b1800a40745d2400b89c64a1a002c00d144e00144e681df0016295a02fcb9f16de2ef420f864d1faa29ca005c00500be18840248025028221bc00a85bf0012149c3af83c3030e068412880e900161a6c2f840058282029c881805f004a0514140800515460a5c7808bb2800b21bc0a08379016200148d4860b1daa3d9a058c37902820a5408180b11ecd040e0a28fd516de29cc20f8b9e80bf0514437814102a2040c257912317660884266867b02f60a44393812b00be146c51341a183f6) (ReplayFast.packedGroup 6 0x2c5209cc0f112dd04d6078899a826303c44f8412d81e227b2093c0f1141d048e0788a5c824303c44dd411f81e2277208ac0f113a5043e07889de821703c43f1410981e22f32083c0f114f9040e0788bf281fb03c459440ef81e22aba075c0f1172903960788bd081c303c454a40df81e22d8a06ac0f11531031e07889ae818703c455640bf81e2291205cc0f1153502de0788a40816703c44d540b181e22a42055c0f112d5028e078899e814303c44e2409b81e2258a04cc0f112f5025e078897480c303c45af400781e2028c07880611646001c5e48bf123b6000c5f684d5216e2e32030c0f10136025c0538007000a2f245f88305239e1f34001823700c2042406192ed16b5025e078800d0822265c12b80f1151a49bc0bb8bc901e2001c04b800480c303c4003800501362fc40058bc916b604240308996800f048c078809b0156001c0508003132e04b43e38098814303c40038997001a104411081cc813303dc546400781e202ac04d8bc90132001c0508411212a04f40018b5b1e822e3204cc0f10156026c4548099031a264414986e8813303c404d80ab031e05bc04c840f0b0a1c145f68bf11152130407e80e90e1249448879293018902ae07880a381462d6c55580030be6048a051c0f117da2f245c6813901462c8c3c685410005028e078813917922fb4005804d0fe2012204dc0f1001a10444ec80a3003a088c04d8248814703c45c68bc917e22fb48d080b8813703c404d8bc8813f03c412b409b81ce03c45468015132e2e34006824d0821025e7bc8b8c80cf03c45208067041102564da8004811f13fc002403d807a0d0a041c5bf1836031c06b829b0b3d01ce2b1801280db425c002404180821a72035c49d093e12dc08340179016005a031c57b0009015e8ae8004809f2a44546886114a100765df804f003a015c002401d803a263c5f18b830b1a039c54186ab0d8e0e64775817722d628cc3f28944803b25145c1801d11b2018c5f18893177e42dc88f84cd07322f7c2ab84d51639018e5c18bdb00ae23645f186ab0d8619445ef4057801a00745df898f1466000c09687c715062dac0d4404f81062a9a00ec06d003a003402b401d9126029c00e806b01aa018c1e281a30fad00760278aa7146600747654063809e2a9c44983c707921f34140806302ee01ac8338a3280d7035412040638792029c0d190a103f6224c13586e90465013e5f180a7177e1db4027894480af28cc001805709fe2d3c8bc8b8280af000c519889300c62d3c098806b031e228c4c8805702de1c1407e82e080c72efc0398063154d01b65df8003112601b427f808f154e051c0c78015210248cc12181dc811f020c5df401d814e25140958131169e002c00e408381062f8c541841f1705020e44980e280ff162434292ee80ef087c05e407389fe147c095813f1d9628ca036cb4f001a43ec519406b9d962a9a031cbdf17c6224c02b8bdb0fce2e0a02bc18f052e0e5447e841b0ebd013e449804f00ab029c00281a1031e05bc382870901ba0f0423386e6809f2d3c0308109131d008605381a1030a0e4200ec5670efd004e21c844b0091002e07f800b001a007442183730026084c0e4401d81fe0394005c00d009e002c009c01d0a321484031869719b9002e07f8013000a002c00e8003004201544c587e514f901562998013000a002c00e800300aa161c744845520f6125201fc03f0005013e00980050016007400180ff009e14cc0a8805700aa3bec4f08966809f007400985190a42018c279804f093a11540708004807f00ac08a812d24ea259a015c1d5066d00860d8896313e221c450e401d8956008428f850309e6148429981e701fe060c0cf800b002600142c9801d0f220254051801700561ca4107803f00ae01b403582b314d101b60898b9505b614ba035c06b0f4a2a82035c14f083e3de48ba911f216e334468e8821155a12a426c810e80af07a453e8b7b00f22f42015c0130016008428f850301fe007404a80a70a4214cc015803f8682298a015c005032a00ac0f48a7d24ae2f42015c2b3143a2a843f489c4804312ac07f80e501fe004c00e813f0256060c00580050832008400185931a5a34fc1e283bb078e348c69a8d0b007e302c0158194807f071c16780ef033e00fc0b9806d044a1b6c36e87110e6607dc7c984cf034d00ae1388d130b9e3542010c00303c2074c76589ed13c2287200ec1a506820082005c013003a002c09f80568017149c405851f16c21a5c281806b002e00ac053800b002900ae40581bf1746121414e802a80d7147c34d8b610a4e4b74051920909c62e8c0de86cb0536066202bc01d1016004c09b813d00ae177c068803500d6029c00a846d0aaa082c422406b803a202c0098057027a04dc24e815304aa005403581a102b101ae66482c505fe0b0a02bc13d0a4e202c01980571746002e005819c80af029c0d98251002900a65e8843b17910076006801300ae0694002801d0a32148403184f3009e117424e401d81fe01ac02b8013034a000c00e8205000a14cc03983c5077601dc28f80831746127c13384cd005216944de81b080ef13cc34d8bd880e714cc00180ff0306004c0d285931a5a0b6c05a81d300e6111c24f8e371c86406c33c8e0a80e7001460881ed213901ae0098593001a46bc035913280af03fc37d4043a3fe))) (q (q (ReplayFast.packedGroup 6 0x1b4c8408072804f05fc2b74013800a016400a8055009e06ec13680270b2a01c407a8035013a1cb40dd859507b2004c226856680e3094405680e90652078a013c0350236001400a805500b2013c0dc826d0376094401a807101f603e407a8027077601d4068811d03ee0f6c0394075800a005402a87c1071209b40dc803500b201d408b8003017e304203ac28904160dfc321860104f9009e0028059002a015402781b904da09448b58393090a1a6419480270eca159c0fc826280e3001402c801500aa037405680e907561a6c194875303a207740a44059810e005201ac0350112030406580cd019e0cbc0f94035800a005402a803503d607cc0f884c90c5501566648397072a1a649414035800a00540218251009e09b41238753006a0e5c04a842d00e1013e0fd80d2808707940f381f0807704240218114807305dc7bc818e804305145308140800b00840c78005014e092c40c8054800b00840c7803924de143c0278399000a47bc0f940058042063c0b7803b000e00e422a808924a247c48c780c5000a1a4c34b8606809f00ec0038021031e00e488a83930d3607c40028455231e031201dc021031e0a5c01d8395011207ac03d4021807200840278059052e42341ca8699073241b4084864d043501660038059009e00e4084813f08b646bc00e85b125aa01fa02cc04f004205cc0d0404f8042013c053824b10320682027c039235e007402780070ca2016439b813c80b3001c430814110c20412027c021052e423404383950d3201f2010c03902ee0084084804f027a0164003829702f62ec40a7404f80420c1401c8109235e00740c287cd00ea001a010d1af003a00e4010800d001e01dc00385b1009e029c0408293224e0efc0d14081a35e007401c8177004200340078077000e16c40278085010204a42c490df00c1020600581d2809f001c027830f00fe21843288bb1028101fe0ef815880ef00e40bb8155007205dc1cc807e804300840bb80850072421c02c845500ee001a010c0850042020408281408103002c859813b03a500861908177010a00e48d7801d0382061400383a70042020409480608103152404041c18b12437c0a341558e021154843405988b6421c4c4814e8073071411381c1007205b4002869b03ca07841c9815504d609b436983b9077a09fa002c16f0e0a01640f8800524a247c42609293045908a607581132491089e0c781c5838203f410f800301ca02fc85b80ea838305b40d0817700aa03947bc80ea8343029c0d0816f0e0a448c3aa822682c73a5c0f840398072001c8d7818501fa03940b68103043e040414b81c10cf60d2432682f502c61cd20c2c297014e1f341df8184807303148d7801d0072040a0d2c0c500160e0c0d281c4844b001c062819902c9087e08184d501c907ce0c781f2831b16fc0848159031a1154321864d177a040a10cc153014203ac4048150842f006c199418d82123a240ac40bf831a03942c380ea80cf019c05f4213816e082432680670ca603140f690468093108c024420d885e0122103c4d70091080e219804884030fec02441ff8a7a01220fec621009107de2b4850883eb15a423f40058afa00120f9c57f000907c62c0800483df119c00241ed88de00120f5c475000906460c8800483cf11dc0024193832600120c7c18f00090796282800483c3141c00241df8d5649220eec50125d906be15481ae83a317142f841cb983612e20c2d1150811003e10480b7001e019c0ee400f801e02dc0e88131039619340bd828107023f54096400f816e003c00e82a9030a03140128064839706c40e580b683a302dc0e881dd829a2ef40d841d18c9a1a24033400f801e050c05b81b1041213540a681cd800615045a940699352001a007c209016e06c400781cd000d003e90c809b016e061c10480690262003c0d841a78362069c2c5814c834f08240d8910f018a16fc0d3800509fe0e2a0d3c00b034e01220e7c1cf000a16248cd831c839f073c06291a10299073e0e78616834f135c164814c817f069c00380bf03a1076689780c4817f001c0d38843017d075626a814283a7159c2ef41d18c5a019c0b280c4801f003c0a641cf8c9a072a0e6c7e70299036e062890b01b5072e5de814c8393002c024828d0c420072082c13f01fa162c5de87e7020a19343448006838f066433381c5802239ba0e1d0470189046606f8123073602e205fcb45003902ee090800322f2028200dc311061e02fa00bc0bb0112029401a80170232006a0e0c3290a7d065e2fa8761032d03c68528004809f03c4027401d81e2007201fc0f1007d00ae078802a837f03c40e9402981e200a20bdc0f102f500de0788036837b03c412c41b781e2074202ec0f100b9000e0788002816b03c405a411381e2044a0dac0f103b106ce0788322835f03c40db40c581e20312082c0f1020906a607885c2834f03c450f41a581e20daa0cec0f103d5066e0788420825f03c4097419981e20fe20b3c0f102cd06560788a0a82ff03c40bf418d81e24b820c4c0f11071061e07887fc830b03c43fb418381e221f20c0c0f1110505e6078885a82e703c4457416d81e222da0b4c0f1166d05660788b9082a703c4534415181e22a820a7c0f116f505360788a1c828f03c4580414581e229420a1c0f113f905060788b08827f03c4593413d81e2) (ReplayFast.packedGroup 6 0x6c4096841f026100160008005003e104c2a780030ace013407187f90022057c05a81bf040e004400e80c5004210b47588e6703520804016c12502b1008600880c50002008405f8e6d035208048878158804307b401e4005803e104c0628567009a139c0ce8e65035208040028158803f016400f8031005a00cc006800101c6008435b84eb252e008e009840a804300c4000815d00061714280801f018a159c005901d003a0f8c35b85af088211141b08013017a05c4057806d004600840a14059800200b4062800d03ce06b405f800301c61adc1ff919100260c342058533203a00742d7868f09f2053c77d809880ab087c07e403d811e018a01cc00703ea02fc08d8e730d86116c07e40359fae054a004c0d71de10006004800d000202dc0a686ab024e06c40ab80130b162ea404d86c3004e08f4109400980020034093814d09ea00240988035003a00f40a181570a2100d6004800d000204c40308067016e043401c812c801301c4000c0010012017c0f4803500fe02e2004c0e7000200240ad88bb238a041a028d261006d002602c800700aa039c03081130012014402987e70ca205a436181330b120cd4110803680b3000402a80e700c20a5c089800902f62ef436181690132162409991b7006d015605d805504460074110800100c241ac003807d00b222ec3f380a280b301f403d80550442088c00e806920d604cc85580e5225e016203ec0550442088c00e800100d20264099807c80d301840ad816901be46840ec405580f60004030806902b6025c0b480df23421f9c5de80c5000e19343dc85bf02460c3c19a8055208e115474481ec80ab00041968061035e015482e8971056d01ee02f81e901720004040405f80020cb40978eca80130004196807a800b194c02f400180c20024002800103d203bc0418edf018a194c5de81508107000c00e8009000a000405c808301aa0fb40f4854d0a29020e0048005000202e418290a1044201a6856800280034464004830505820014034832d057e0a047fd80030be6000408c406980c206f4034406f81ca00e40834009801249940098082801300240378083800642b47b080b880df002400e8223018e043c09081150be601bc0504061810a004c09a806101060562042c0610206030c084800d041217cc037815881070244001406f883e01ba040c03500ff42ac0a8407d81da468a02ac147045e0154289407782ee11540f8404b80961e3202fc19d00be19ea02ec64f16260aac33f405b8ba6115c3404051800a017402d80a2802b00540c44037860a00dc8a78007213e007415f869b05020e3c0b14037801a01dc7dc80510212056400280370005014603b8fb9000e0144897801d0b6219445a28281043a42cc089405b91762ef404c4051800e0aa402885e10039014606285b30ca2009402883d7221a1c1c33e842900b60b3493380f3094a1cc40eb8f5b0746457a03bc00f01ee01da03dc0eb01be17ec8554077800a01d6051809f01c1005e236801680e300340074059800e03141128077055e1cfa02ac147026604e2029c68b061a1a1c187821d01c100be01783270422083c3c09146809f43740034043809e04d4021811f003a014c06180e700f9014e08f87e90039013e029804f0039014e00980c30fd2047a027c01300a6030a021c10d013e02c201ec37900ce02dc10481b10086073c0934039870248d4140817a806b02ac09980b8804f013c0d84015803205cc10a8180802700d400a8027002605dc03a401580120054110800500b20f7a00ac00d002605dc01a80bf16ca06c401c814c8013001400a8009006a004c05f817721be009c005803d03920634008403d801200d405f801302ee437c013800b0236076a004c03d01ce00240a28153016213540e680e080971504001403d81ce041c004c01d001249d4049807b009601c401e80030b0e003485b804f83aa082201ec005002a013c01e81868097001400a80550087002c02581a7016d00f6609831b031e010c128803d072d01f693a80b080f700340a640778cb21aa40b28b0d0d8900260028115006a043c2c48009024227e4009404f811e420403d4009800a00540048003022a059c085810f00ee013c03dc18f008609443e1923280ef01dc047908080ef00140878009000604540b3804f8b1242dc0504009800a047c00a80e70166045408580350026043c2c4818b0d5a322c36180c50c9a16fc04180090396013c28b402780ee009c062407780c2037c3548076804f001400a85bf01be00d40ad8589000a005401384550c86193436186c9233a1ab41cc81771b96048a013c03501be056c2c4802680ef056c01a80df0b12441a02ac01302ee00d402a807502b501560bb803500aa037c03ac0bf21bd0156038803500aa01846af800280ab00d42c48005002a039c0bb805502461ab4361908700e719343298455038501c60068035016e049c0d889ff002500d60c7803480ab05dc884818e8027001400a80350026032402a81b904da21cc03883930776001400a8059023602fc03981370ac603b471e4073841606aa038c69903550156002805900e20364937801500aa094401a819f06f20f041e483c70726058434c86430cc6132412f80bf1a5a382c70f8d710a7604441678f8080e30324002801508d211cc25b84bf10e60f041c984850d36)) (q (ReplayFast.packedGroup 5 0x23c95a4017801616fc14b86e3017a431400b84ef093d005600a8003000a16fc05e84550d121934043800100260d540048113004203ac011800d0006003c0048001022600540098355010e00142df80bd0d12193401080e1061e0142010c0010d861b1405f8399011e079c83492b50ea50056003800d0006003c0048021002a0564058830f004a458c09f4025801a0144007401580420004089865100a600543618585017e00f402b8193006e11541108f15066a00740958b61008d0086075810301fa014c02880bf1f79000e0068025002600240108003005a009c0d8402d807e0072013c14d07ba026a010c009001a0082004c0e7001100660ff85a4801300141ba800904ba0112004c00d01fe00240138025003a00044de8167060a2064071400986ea03fc00286b500020064047802d006200f4004816b23ee132400383a5119d00c604480e2805b023c35a84e721f205f428f803d00ae022425b814b206a146487b84db07961104020835b193900661ba80bf0236038c00c8e42804b210c0024023817e3a1a010c075016d007e07e8141027a051420f80d48023007c0a64005800a001c062800d004200440118533004a00c401681790282056405080e309aa017401a4031800a003401081990006031400385b3030204540718bfb03d2004c0db81b4805b003400280110042008c2998199000608940168bbd00a900b69188bbd032a004c0514025829a02dc0d8802716a5008e3338199000203140d68025017e00e401181b2804b03c400040118002002c2b38010804300140cc8007018a00842d98001017e1614487803c8043003400780050332199c0018001004a05b407580e50206038c2a080210f1a03f490c81a4804b00140cc92a30189008607580e5014605d407040118332199c0628001001610f43fc8413003a00440e38e81040206a4024802c800b03140008005203a00742d7800d001600c4010802501ce00cc084820901622ef47b8830f10ee19341cc808f1f4a4bac08f4033804a004c00080050016407400e800d004200c406280db234200ea012c001000a002c80e801d001a031401280430066009c8ff81668087010c104402580020014005901d003a00840188087004a0424061841f011a02c2012c2a9006203140d686530d8603140188001000a407400e8025001600842c5818300c900ce80e801d004a00c425380c4806300340028001203a002c018830501fa087c081810101d602dc062801d0b5e06b4854822100b6473c15f80ef01160a047e4848f20ce13cc27c80768063040405b801d0612043a010c0c50282053c0ac80eb09aa0094253401f816e) (q (ReplayFast.packedGroup 4 0x440018001029e03ac3d281528003000400880bf000e03940028102800f002400180010022001c03c8106800f02fc00c82070f4a02c2001c001002202fc00180c303d20544002c207003100060028007002202fc0018009031a003400080eb24ae054a000c0090002002c00280070022000c05f801f031a0034025806e801b02fc0f4815101de2ef40398e86800f0004005801100060024002800d000e004c0078843003a16c400d8007017e007c012845b005231fc1144013800e02fc00f845b1d0e0862008c00300120034000808f0026004403392bd042d004600a812b001a40740098003001200ac008401580da0002009c001011e4af4001800d0012085c00740038012001400680010026000c00780150016005c0108023007a10b475884948047001c000800b0226008c897801d0b62009402981fd0f3e1a3c27c80ea804b040c0ac92110161008e00080bf000e002c0098221005e008c00e804f221a080c0cd820d0b49008e000800b048a159c22c40218002004c006820508aa0004002801300060054005854f002e001c006800f0042008c0f780bf004a44bc00e905b0502150c1df82be804b00040098221005e1d0400092d10add008e000800b0a9e00843a980a9045a015c0c88193032d008600580a5093e01ac25b82c70152) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30450 : (runProg 6 (evenMask 217) (s30450,get4 s30450 0) p30450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h96 h98 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30450 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4316,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z5373 u107 107),Z811,Z811⟩,⟨Z1789,Z6726,Z1789,Z1789⟩,⟨Z2657,(R Z7683 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4667 u112 112) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z5496 u120 120),Z1023,Z1023⟩,⟨Z1923,Z6911,Z1923,Z1923⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7851 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4847 u76 76) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1210 96),(R Z5715 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2117 121),Z7187,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3441⟩,⟨⟨Z621,Z5031,Z621,Z621⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5804 u107 107) u120 120),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7395 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z3966 u124 124)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4413 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,(R Z5390 u112 112),Z864,Z864⟩,⟨Z1822,(R Z6831 u98 98),Z1822,Z1822⟩,⟨Z2678,(R (R Z7739 u28 28) u116 116),Z2678,Z2678⟩⟩,⟨⟨Z290,(R Z4704 u124 124),Z290,Z290⟩,⟨Z1072,(R (R Z5557 u107 107) u124 124),Z1072,Z1072⟩,⟨Z1977,(R Z6957 u116 116),Z1977,Z1977⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4871 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R Z5745 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z7240 u98 98),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3506⟩,⟨⟨Z653,(R Z5206 u124 124),Z653,Z653⟩,⟨Z1571,(R (R Z5822 u112 112) u127 127),Z1571,Z1571⟩,⟨Z2463,(R Z7467 u98 98),Z2463,Z2463⟩,(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4562 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R (R Z5417 u124 124) u127 127),Z907,Z907⟩,⟨Z1849,Z6870,Z1849,Z1849⟩,⟨Z2764,(R Z7765 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4749 u76 76) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),(R (R Z5673 u107 107) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),(R Z7032 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3231⟩,⟨⟨Z486,(R Z4889 u76 76),Z486,Z486⟩,⟨(R Z1338 u122 122),(R Z5767 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2249,(R Z7271 u98 98),Z2249,Z2249⟩,Z3635⟩,⟨⟨Z705,(R Z5279 u107 107),Z705,Z705⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5842 u112 112) u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 Z2547 121),Z7517,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4620 u107 107) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z5474 u107 107) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1895,Z6892,Z1895,Z1895⟩,⟨Z2851,(R (R Z7813 u98 98) u116 116),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4798 u76 76) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z5696 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2056,Z7084,Z2056,Z2056⟩,Z3372⟩,⟨⟨(R Z545 u107 107),(R Z4949 u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1386,(R (R Z5787 u120 120) u127 127),Z1386,Z1386⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7309,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3694⟩,⟨⟨(R u71 Z745 71),Z5317,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R (R Z5861 u120 120) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R Z7628 u116 116),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4336 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),Z5377,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1794,Z6757,Z1794,Z1794⟩,⟨(R Z2661 u116 116),(R Z7693 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4674,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5501 u124 124),Z1044,Z1044⟩,⟨Z1931,Z6917,Z1931,Z1931⟩,(R u57 Z2945 57)⟩,⟨⟨Z386,(R (R Z4859 u76 76) u107 107),Z386,Z386⟩,⟨(R u96 Z1222 96),(R (R Z5723 u107 107) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2131 u107 107),(R Z7192 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3447⟩,⟨⟨Z629,(R Z5038 u112 112),Z629,Z629⟩,⟨Z1484,(R (R Z5809 u107 107) u124 124),Z1484,Z1484⟩,⟨Z2404,Z7433,Z2404,Z2404⟩,(R Z3988 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4419 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),(R Z5396 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1826,Z6853,Z1826,Z1826⟩,⟨(R Z2690 u20 20),(R Z7750 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z294,(R Z4716 u124 124),Z294,Z294⟩,⟨Z1076,(R Z5579 u124 124),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R Z6980 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3029 57)⟩,⟨⟨Z436,(R (R (R Z4875 u76 76) u107 107) u127 127),Z436,Z436⟩,⟨(R u121 Z1280 121),(R (R Z5752 u124 124) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z7250 u28 28),Z2198,Z2198⟩,Z3522⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5219 u120 120),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u96 Z1581 96),Z5828,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7483,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4583 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,(R Z5451 u120 120),Z915,Z915⟩,⟨(R (R Z1865 u98 98) u116 116),Z6878,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7778,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4776 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R (R Z5677 u107 107) u120 120),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z7038,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z490 u76 76),(R Z4894 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1352,(R (R Z5772 u112 112) u124 124),Z1352,Z1352⟩,⟨Z2253,Z7284,Z2253,Z2253⟩,Z3645⟩,⟨⟨(R u7 Z714 7),(R Z5285 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5848 u112 112) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2556,Z7521,Z2556,Z2556⟩,Z4100⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4641 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),(R (R Z5479 u107 107) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1900,Z6896,Z1900,Z1900⟩,⟨(R (R Z2873 u120 120) u127 127),Z7827,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4811 u76 76) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R Z5700 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u112 112),(R (R Z7135 u28 28) u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3380⟩,⟨⟨Z551,(R Z4965 u127 127),Z551,Z551⟩,⟨Z1390,(R Z5791 u107 107),Z1390,Z1390⟩,⟨Z2295,(R Z7333 u28 28),Z2295,Z2295⟩,Z3756⟩,⟨⟨(R u71 Z751 71),Z5323,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R (R Z5867 u120 120) u127 127),Z1724,Z1724⟩,⟨Z2620,(R Z7641 u116 116),Z2620,Z2620⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4362 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z5381 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z6790,Z1814,Z1814⟩,⟨Z2665,Z7701,Z2665,Z2665⟩⟩,⟨⟨Z266,(R Z4686 u124 124),Z266,Z266⟩,⟨Z1053,(R (R Z5506 u120 120) u124 124),Z1053,Z1053⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6934,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z398 1),(R Z4863 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z5734 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7204,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3472⟩,⟨⟨Z641,Z5047,Z641,Z641⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5814 u107 107) u120 120) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2426,Z7443,Z2426,Z2426⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4504 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R (R Z5402 u112 112) u127 127),Z897,Z897⟩,⟨Z1831,(R Z6859 u98 98),Z1831,Z1831⟩,⟨Z2735,(R Z7756 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4728 u120 120) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,Z5658,Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z6998 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z456,(R (R Z4880 u76 76) u120 120),Z456,Z456⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5756 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2215 u171 171),(R Z7256 u28 28),(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3547⟩,⟨⟨Z680,(R Z5256 u124 124),Z680,Z680⟩,⟨Z1590,(R Z5832 u120 120),Z1590,Z1590⟩,⟨(R u57 Z2512 57),Z7501,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4040 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4594 u107 107) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R Z5462 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1869 u116 116),Z6884,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2827,(R Z7792 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4790 u76 76) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5685 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z7050,Z2041,Z2041⟩,Z3323⟩,⟨⟨Z514,(R (R Z4899 u76 76) u124 124),Z514,Z514⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5778 u127 127),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2257,(R Z7290 u116 116),Z2257,Z2257⟩,Z3661⟩,⟨⟨(R u7 Z722 7),(R Z5294 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5852 u112 112) u124 124) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7529 u28 28) u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4646 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1010 84),(R Z5485 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1908,Z6900,Z1908,Z1908⟩,⟨(R Z2877 u127 127),Z7837,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4838 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R Z5704 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2082 u112 112) u120 120),Z7158,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3386⟩,⟨⟨Z561,Z5015,Z561,Z561⟩,⟨(R u96 Z1421 96),(R (R Z5795 u107 107) u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7359 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3818⟩,⟨⟨Z771,(R Z5338 u124 124),Z771,Z771⟩,⟨Z1734,(R (R Z5871 u124 124) u127 127),Z1734,Z1734⟩,⟨Z2632,(R Z7649 u28 28),Z2632,Z2632⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4396 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z5386 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z6805,Z1818,Z1818⟩,⟨Z2671,Z7729,Z2671,Z2671⟩⟩,⟨⟨Z270,(R Z4698 u120 120),Z270,Z270⟩,⟨Z1060,(R Z5540 u124 124),Z1060,Z1060⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6949 u28 28),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4867 u76 76) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5738,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z7228 u28 28),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3500⟩,⟨⟨Z649,(R Z5053 u127 127),Z649,Z649⟩,⟨Z1553,(R Z5818 u112 112),Z1553,Z1553⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7449 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4548 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R Z5413 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1835,Z6865,Z1835,Z1835⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7761 u28 28) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4741 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,Z5668,Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z7017,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z476,(R (R Z4884 u76 76) u112 112),Z476,Z476⟩,⟨Z1322,(R (R Z5760 u107 107) u127 127),Z1322,Z1322⟩,⟨Z2245,Z7264,Z2245,Z2245⟩,Z3610⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5273,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u96 Z1638 96),(R (R Z5836 u120 120) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2538 121),Z7508,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4614 u107 107) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),Z5468,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1876,Z6888,Z1876,Z1876⟩,⟨Z2836,(R (R Z7801 u98 98) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z331 71),(R Z4794 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R Z5692 u112 112) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2050,Z7070,Z2050,Z2050⟩,Z3353⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4903 u76 76) u124 124) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1377,(R Z5783 u120 120),Z1377,Z1377⟩,⟨Z2261,Z7296,Z2261,Z2261⟩,Z3670⟩,⟨⟨(R u71 Z736 71),(R Z5308 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z5857 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R Z7594 u28 28),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,Z4196⟩⟩,⟨⟨⟨Z194,(R Z4660 u112 112),Z194,Z194⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5490 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1919,Z6905,Z1919,Z1919⟩,⟨Z2897,Z7845,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z363 71),(R Z4843 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5708 u107 107),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u57 Z2095 57),Z7174,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3425⟩,⟨⟨Z609,(R (R Z5022 u107 107) u112 112),Z609,Z609⟩,⟨Z1447,(R (R (R Z5799 u107 107) u112 112) u120 120),Z1447,Z1447⟩,⟨Z2336,Z7383,Z2336,Z2336⟩,Z3825⟩,⟨⟨(R Z783 u32 32),Z5363,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,Z6719,Z1765,Z1765⟩,⟨Z2651,Z7659,Z2651,Z2651⟩,(R Z4306 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4332,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z5374,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R Z6738 u28 28),Z1790,Z1790⟩,⟨Z2658,Z7684,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4668 u112 112) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,(R Z5497 u124 124),Z1025,Z1025⟩,⟨Z1924,Z6912,Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z7852 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4856 u76 76) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5716 u127 127),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u121 Z2119 121),Z7188,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443⟩,⟨⟨Z625,(R Z5033 u120 120),Z625,Z625⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5805 u107 107) u124 124),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2347 u125 125),Z7400,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4414 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z5393,Z882,Z882⟩,⟨Z1823,(R Z6844 u28 28),Z1823,Z1823⟩,⟨Z2680,(R (R Z7744 u28 28) u98 98),Z2680,Z2680⟩⟩,⟨⟨Z291,(R Z4707 u127 127),Z291,Z291⟩,⟨Z1073,(R Z5564 u124 124),Z1073,Z1073⟩,⟨(R u7 Z1981 7),(R Z6972 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4872 u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R Z5748 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2191,Z7245,Z2191,Z2191⟩,Z3517⟩,⟨⟨Z654,(R Z5213 u107 107),Z654,Z654⟩,⟨Z1572,Z5824,Z1572,Z1572⟩,⟨Z2472,Z7471,Z2472,Z2472⟩,(R (R Z4024 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4564 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z5425,Z908,Z908⟩,⟨Z1851,Z6874,Z1851,Z1851⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7766 u28 28) u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4750 u76 76) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5674 u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z7033,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z487 u76 76),(R (R Z4891 u76 76) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5769 u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2250,Z7273,Z2250,Z2250⟩,Z3641⟩,⟨⟨(R u7 Z707 7),(R Z5281 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1649 96),(R (R Z5845 u112 112) u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2548 121),Z7518,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4622 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),(R Z5475 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1897,(R Z6893 u98 98),Z1897,Z1897⟩,⟨Z2863,Z7818,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z336 7),(R Z4807 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z5697 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,(R Z7108 u28 28),Z2057,Z2057⟩,Z3373⟩,⟨⟨Z547,(R Z4950 u124 124),Z547,Z547⟩,⟨Z1387,(R (R Z5788 u124 124) u127 127),Z1387,Z1387⟩,⟨(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),(R Z7310 u28 28),(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124)⟩,Z3696⟩,⟨⟨(R u71 Z746 71),(R Z5320 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1706 u98 98),(R (R Z5862 u124 124) u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2613,(R Z7633 u28 28),Z2613,Z2613⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4340,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),Z5378,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1797,Z6761,Z1797,Z1797⟩,⟨(R Z2662 u116 116),(R Z7694 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z247,Z4676,Z247,Z247⟩,⟨Z1046,(R Z5502 u127 127),Z1046,Z1046⟩,⟨Z1937,Z6918,Z1937,Z1937⟩,(R u57 Z2946 57)⟩,⟨⟨Z387,(R Z4860 u76 76),Z387,Z387⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z5724 u107 107) u127 127),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2136,Z7199,Z2136,Z2136⟩,Z3449⟩,⟨⟨Z631,(R (R Z5040 u112 112) u124 124),Z631,Z631⟩,⟨Z1485,(R (R Z5810 u107 107) u127 127),Z1485,Z1485⟩,⟨Z2407,(R Z7436 u98 98),Z2407,Z2407⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4420 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z892 84),(R Z5397 u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1827,(R Z6856 u98 98),Z1827,Z1827⟩,⟨(R Z2691 u20 20),(R Z7751 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z295,(R (R Z4722 u120 120) u124 124),Z295,Z295⟩,⟨Z1077,(R Z5582 u124 124),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z6988,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3030 57)⟩,⟨⟨Z440,(R (R Z4876 u76 76) u112 112),Z440,Z440⟩,⟨Z1282,(R Z5753 u107 107),Z1282,Z1282⟩,⟨Z2200,(R Z7253 u28 28),Z2200,Z2200⟩,Z3524⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5220 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u96 Z1582 96),(R Z5829 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7484 u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4584 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R Z5452 u124 124),Z935,Z935⟩,⟨(R Z1866 u98 98),(R Z6879 u116 116),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2771 u125 125),Z7779,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4777 u76 76) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R (R Z5678 u107 107) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2024,Z7041,Z2024,Z2024⟩,Z3318⟩,⟨⟨(R Z492 u76 76),(R (R Z4895 u76 76) u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1358,(R (R Z5773 u112 112) u127 127),Z1358,Z1358⟩,⟨Z2254,Z7286,Z2254,Z2254⟩,Z3647⟩,⟨⟨(R u7 Z716 7),Z5288,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5849 u112 112) u127 127),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2560,(R Z7525 u28 28),Z2560,Z2560⟩,Z4104⟩⟩,⟨⟨⟨Z163,(R Z4642 u124 124),Z163,Z163⟩,⟨(R u84 Z1004 84),(R (R Z5480 u107 107) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1902,Z6897,Z1902,Z1902⟩,⟨(R Z2874 u120 120),(R Z7828 u116 116),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4812 u76 76) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5701 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u120 120),(R Z7146 u98 98),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3382⟩,⟨⟨Z553,(R Z4977 u124 124),Z553,Z553⟩,⟨Z1391,(R Z5792 u107 107),Z1391,Z1391⟩,⟨Z2310,(R Z7341 u116 116),Z2310,Z2310⟩,Z3757⟩,⟨⟨Z754,(R Z5324 u120 120),Z754,Z754⟩,⟨Z1726,(R (R Z5868 u124 124) u127 127),Z1726,Z1726⟩,⟨Z2622,(R Z7646 u28 28),Z2622,Z2622⟩,(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4364 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5382 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),Z6794,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2667,Z7723,Z2667,Z2667⟩⟩,⟨⟨Z267,(R Z4688 u124 124),Z267,Z267⟩,⟨Z1054,(R (R Z5507 u120 120) u127 127),Z1054,Z1054⟩,⟨Z1954,(R Z6936 u28 28),Z1954,Z1954⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z401 1),(R Z4864 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1248 57),(R (R Z5735 u112 112) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7212,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3488⟩,⟨⟨Z644,(R Z5049 u124 124),Z644,Z644⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5815 u107 107) u120 120) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7444 u28 28),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,(R Z4003 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4508 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R Z5406 u124 124),Z899,Z899⟩,⟨Z1832,(R (R Z6861 u98 98) u116 116),Z1832,Z1832⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7757 u28 28) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4730 u124 124) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5661 u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),(R (R Z6999 u28 28) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z459,(R (R Z4881 u76 76) u124 124),Z459,Z459⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5757 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2242,Z7261,Z2242,Z2242⟩,Z3550⟩,⟨⟨Z683,(R Z5266 u124 124),Z683,Z683⟩,⟨Z1591,(R Z5833 u124 124),Z1591,Z1591⟩,⟨(R u57 Z2518 57),(R Z7502 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4041 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4596 u107 107) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),(R Z5463 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1870 u98 98) u116 116),Z6885,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2830,Z7793,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z328 71),(R Z4791 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5686 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,Z7054,Z2042,Z2042⟩,Z3326⟩,⟨⟨Z515,(R (R Z4900 u76 76) u127 127),Z515,Z515⟩,⟨Z1372,Z5779,Z1372,Z1372⟩,⟨Z2258,Z7291,Z2258,Z2258⟩,Z3663⟩,⟨⟨(R u7 Z723 7),(R (R Z5296 u112 112) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5854 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7530 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4648 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1013 84),(R Z5486 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1909,Z6901,Z1909,Z1909⟩,⟨Z2884,Z7841,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z344 7),(R Z4839 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,(R (R Z5705 u120 120) u124 124),Z1177,Z1177⟩,⟨Z2083,Z7164,Z2083,Z2083⟩,Z3388⟩,⟨⟨Z564,(R Z5018 u120 120),Z564,Z564⟩,⟨(R u84 Z1422 84),(R (R Z5796 u107 107) u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7360 u28 28) u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3822⟩,⟨⟨Z773,Z5353,Z773,Z773⟩,⟨Z1735,(R (R (R Z5872 u120 120) u124 124) u127 127),Z1735,Z1735⟩,⟨Z2633,(R (R Z7650 u28 28) u116 116),Z2633,Z2633⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4404,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z5387 u107 107) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z6818,Z1819,Z1819⟩,⟨Z2672,Z7731,Z2672,Z2672⟩⟩,⟨⟨Z287,(R Z4700 u120 120),Z287,Z287⟩,⟨Z1064,(R Z5549 u124 124),Z1064,Z1064⟩,⟨(R (R Z1974 u110 110) u118 118),Z6954,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4868 u76 76) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R Z5740 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7232,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3501⟩,⟨⟨Z650,(R (R Z5054 u120 120) u124 124),Z650,Z650⟩,⟨Z1566,(R Z5819 u112 112),Z1566,Z1566⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7450 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4554 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R Z5414 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1836,Z6866,Z1836,Z1836⟩,⟨Z2757,(R Z7762 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4744 u76 76) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R Z5669 u120 120),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z7023,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z483,(R (R (R Z4886 u76 76) u112 112) u120 120),Z483,Z483⟩,⟨Z1328,(R Z5761 u112 112),Z1328,Z1328⟩,⟨Z2246,(R Z7266 u98 98),Z2246,Z2246⟩,Z3611⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5275 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5837 u124 124) u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 Z2541 121),Z7509,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4048 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4616 u107 107) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),Z5469,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1879,Z6889,Z1879,Z1879⟩,⟨Z2839,(R Z7808 u98 98),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z332 71),(R Z4795 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z5693,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z7072 u28 28),Z2052,Z2052⟩,Z3355⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4933,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1378,(R Z5784 u124 124),Z1378,Z1378⟩,⟨Z2262,(R Z7297 u28 28),Z2262,Z2262⟩,Z3689⟩,⟨⟨(R u71 Z739 71),(R Z5309 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z5858 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7595 u28 28) u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4664 u112 112) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5491 u112 112) u120 120),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1920,Z6906,Z1920,Z1920⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7847,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4844 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),(R Z5710 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2097 57),Z7176,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3427⟩,⟨⟨Z615,(R (R Z5027 u107 107) u124 124),Z615,Z615⟩,⟨Z1459,(R (R (R Z5800 u107 107) u112 112) u124 124),Z1459,Z1459⟩,⟨(R (R Z2342 u110 110) u125 125),Z7389,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3854⟩,⟨⟨(R u96 Z787 96),(R Z5366 u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1773,Z6720,Z1773,Z1773⟩,⟨Z2652,Z7673,Z2652,Z2652⟩,(R Z4307 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4334 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z5375 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z6745,Z1791,Z1791⟩,⟨Z2659,Z7686,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4669 u112 112) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1028,(R Z5498 u127 127),Z1028,Z1028⟩,⟨Z1925,Z6914,Z1925,Z1925⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z4857 u76 76) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z5718 u107 107) u112 112),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u121 Z2126 121),Z7190,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3445⟩,⟨⟨Z626,(R Z5034 u124 124),Z626,Z626⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5806 u107 107) u127 127),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2401,Z7410,Z2401,Z2401⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4415 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),(R Z5394 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1824,(R Z6845 u28 28),Z1824,Z1824⟩,⟨Z2683,(R (R Z7745 u28 28) u98 98),Z2683,Z2683⟩⟩,⟨⟨Z292,(R Z4712 u120 120),Z292,Z292⟩,⟨Z1074,(R (R Z5570 u112 112) u124 124),Z1074,Z1074⟩,⟨(R u7 Z1984 7),Z6978,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4873 u76 76) u107 107) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5749 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z7247,Z2194,Z2194⟩,Z3519⟩,⟨⟨Z657,(R Z5215 u112 112),Z657,Z657⟩,⟨(R Z1574 u32 32),(R Z5826 u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7481 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,(R Z5429 u124 124),Z909,Z909⟩,⟨Z1853,Z6875,Z1853,Z1853⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7767 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4774 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5675 u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2021 71),(R Z7034 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z488 u76 76),(R (R Z4892 u76 76) u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5770 u112 112),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2251,Z7275,Z2251,Z2251⟩,Z3642⟩,⟨⟨(R u7 Z710 7),(R (R Z5283 u107 107) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5846 u112 112) u127 127),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 Z2550 121),Z7519,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4624 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),(R Z5476 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1898,Z6894,Z1898,Z1898⟩,⟨Z2864,Z7823,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z337 7),(R Z4808 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5698,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,(R Z7133 u28 28),Z2069,Z2069⟩,Z3376⟩,⟨⟨Z548,(R Z4951 u127 127),Z548,Z548⟩,⟨Z1388,(R (R Z5789 u107 107) u112 112),Z1388,Z1388⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R Z7322 u28 28),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,Z3732⟩,⟨⟨(R u71 Z748 71),Z5321,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1720,(R Z5864 u124 124),Z1720,Z1720⟩,⟨Z2617,Z7639,Z2617,Z2617⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4344 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z5379 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z6776,Z1803,Z1803⟩,⟨(R Z2663 u116 116),(R (R Z7695 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z263,(R Z4682 u120 120),Z263,Z263⟩,⟨Z1049,(R Z5504 u124 124),Z1049,Z1049⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6920,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4861 u76 76) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z5728,Z1235,Z1235⟩,⟨Z2145,Z7201,Z2145,Z2145⟩,Z3470⟩,⟨⟨Z632,Z5043,Z632,Z632⟩,⟨Z1487,(R (R Z5812 u107 107) u124 124),Z1487,Z1487⟩,⟨Z2413,Z7439,Z2413,Z2413⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4492,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z894 84),(R Z5399 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1828,(R Z6857 u98 98),Z1828,Z1828⟩,⟨Z2719,(R (R Z7752 u28 28) u116 116),Z2719,Z2719⟩⟩,⟨⟨Z296,(R (R Z4723 u120 120) u124 124),Z296,Z296⟩,⟨Z1079,(R (R Z5584 u120 120) u124 124),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z6990 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3031 57)⟩,⟨⟨Z452,(R Z4877 u76 76),Z452,Z452⟩,⟨Z1288,(R (R Z5754 u107 107) u112 112),Z1288,Z1288⟩,⟨Z2207,(R Z7254 u28 28),Z2207,Z2207⟩,Z3545⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5221 u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u96 Z1584 96),(R Z5830 u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2507,(R Z7486 u116 116),Z2507,Z2507⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4590 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R Z5453 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1867 u98 98) u116 116),Z6880,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2825,Z7790,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4782 u76 76) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R Z5679 u107 107) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z7043 u28 28),Z2030,Z2030⟩,Z3319⟩,⟨⟨Z493,(R (R Z4896 u76 76) u124 124),Z493,Z493⟩,⟨(R (R Z1363 u28 28) u155 155),Z5775,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2255,Z7287,Z2255,Z2255⟩,Z3649⟩,⟨⟨(R u7 Z719 7),(R Z5290 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1659,Z1659⟩,⟨Z2570,(R Z7527 u28 28),Z2570,Z2570⟩,Z4108⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4643 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1007 84),(R Z5481 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1903,Z6898,Z1903,Z1903⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7830 u116 116),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4824 u76 76) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R Z5702 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7147 u98 98),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3384⟩,⟨⟨Z555,(R Z5000 u124 124),Z555,Z555⟩,⟨Z1392,(R (R Z5793 u107 107) u120 120),Z1392,Z1392⟩,⟨Z2313,(R Z7343 u28 28),Z2313,Z2313⟩,Z3799⟩,⟨⟨Z758,(R Z5325 u124 124),Z758,Z758⟩,⟨Z1729,(R (R Z5869 u120 120) u124 124),Z1729,Z1729⟩,⟨Z2623,(R Z7647 u28 28),Z2623,Z2623⟩,(R Z4288 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4386 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z5383 u107 107) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),Z6795,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2668,Z7727,Z2668,Z2668⟩⟩,⟨⟨Z268,(R Z4692 u127 127),Z268,Z268⟩,⟨Z1056,(R (R Z5508 u124 124) u127 127),Z1056,Z1056⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z6937,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z410 u137 137),(R (R Z4865 u76 76) u120 120),(R Z410 u137 137),(R Z410 u137 137)⟩,⟨(R u57 Z1253 57),(R (R Z5736 u112 112) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7214,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3489⟩,⟨⟨Z646,(R Z5051 u120 120),Z646,Z646⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5816 u107 107) u124 124) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z7445 u28 28) u98 98),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4532,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R Z5410 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1833,(R Z6862 u98 98),Z1833,Z1833⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7759 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4731 u124 124) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5665 u112 112),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),(R Z7000 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z472,(R (R Z4882 u76 76) u127 127),Z472,Z472⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5758 u107 107) u120 120),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2243,Z7262,Z2243,Z2243⟩,Z3551⟩,⟨⟨Z689,(R Z5268 u107 107),Z689,Z689⟩,⟨(R Z1605 u127 127),(R Z5834 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2524 57),Z7503,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4603 u107 107),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z943,(R Z5464 u107 107),Z943,Z943⟩,⟨Z1871,Z6886,Z1871,Z1871⟩,⟨Z2833,(R Z7798 u98 98),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4792 u76 76) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R Z5690 u112 112) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,Z7056,Z2044,Z2044⟩,Z3351⟩,⟨⟨Z519,(R (R (R Z4901 u76 76) u120 120) u124 124),Z519,Z519⟩,⟨Z1373,(R Z5781 u124 124),Z1373,Z1373⟩,⟨Z2259,Z7293,Z2259,Z2259⟩,Z3665⟩,⟨⟨(R u7 Z725 7),(R (R Z5297 u112 112) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),(R Z5855 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7536,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4652 u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1017 84),(R Z5487 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1911,Z6902,Z1911,Z1911⟩,⟨Z2885,Z7843,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4840 u76 76) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R (R Z5706 u120 120) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z7167,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3390⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5019 u124 124),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z5797 u107 107) u112 112),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7378,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3823⟩,⟨⟨(R Z779 u32 32),(R Z5354 u107 107),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1736,Z6713,Z1736,Z1736⟩,⟨(R Z2634 u179 179),(R Z7651 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R Z4304 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4408,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z5388 u107 107) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z6825,Z1820,Z1820⟩,⟨Z2674,(R Z7737 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z288,(R Z4702 u124 124),Z288,Z288⟩,⟨Z1067,(R (R Z5552 u107 107) u112 112),Z1067,Z1067⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z6955,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4869 u76 76) u107 107) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z5741 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2186 u98 98) u122 122),Z7235,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3503⟩,⟨⟨Z651,(R (R Z5055 u120 120) u127 127),Z651,Z651⟩,⟨Z1568,(R (R Z5820 u112 112) u120 120),Z1568,Z1568⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7451 u28 28) u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4556 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),(R (R Z5415 u120 120) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1837,(R Z6867 u116 116),Z1837,Z1837⟩,⟨Z2758,(R Z7763 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z316 7),(R Z4745 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5670 u124 124),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z7028,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z484,(R (R (R Z4887 u76 76) u112 112) u124 124),Z484,Z484⟩,⟨(R (R Z1336 u94 94) u122 122),Z5764,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2247,(R Z7267 u98 98),Z2247,Z2247⟩,Z3613⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5276 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u96 Z1640 96),(R Z5839 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2542 121),(R Z7510 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4060⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4618 u107 107) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),(R Z5471 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1893,Z6890,Z1893,Z1893⟩,⟨Z2848,(R (R Z7810 u98 98) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4796 u76 76) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),Z5694,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2053,Z7073,Z2053,Z2053⟩,Z3357⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4935 u124 124),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1384,(R Z5785 u127 127),Z1384,Z1384⟩,⟨Z2267,Z7304,Z2267,Z2267⟩,Z3690⟩,⟨⟨(R u71 Z740 71),(R (R Z5310 u120 120) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R Z5859 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),Z7626,(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,Z4236⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4665 u112 112) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5492 u112 112) u124 124),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1921,(R Z6907 u28 28),Z1921,Z1921⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7849 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4845 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5712,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u57 Z2099 57),(R Z7178 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3428⟩,⟨⟨Z618,(R (R Z5028 u107 107) u127 127),Z618,Z618⟩,⟨Z1461,(R (R (R Z5801 u107 107) u112 112) u127 127),Z1461,Z1461⟩,⟨(R (R Z2344 u110 110) u125 125),Z7392,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3866⟩,⟨⟨(R u96 Z798 96),(R Z5371 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1787,(R Z6723 u98 98),Z1787,Z1787⟩,⟨Z2655,Z7675,Z2655,Z2655⟩,(R Z4308 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4335 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z5376,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,(R Z6754 u28 28),Z1792,Z1792⟩,⟨(R Z2660 u116 116),(R Z7687 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4670 u112 112) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R Z5500 u120 120),Z1032,Z1032⟩,⟨Z1928,Z6916,Z1928,Z1928⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z4858 u76 76) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1220 84),(R (R Z5722 u107 107) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),Z7191,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3446⟩,⟨⟨Z628,(R Z5035 u127 127),Z628,Z628⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5808 u107 107) u120 120),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2402,(R Z7424 u28 28),Z2402,Z2402⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4416 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z888 u20 20),(R Z5395 u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1825,(R (R Z6846 u28 28) u116 116),Z1825,Z1825⟩,⟨(R Z2689 u20 20),(R (R (R Z7746 u28 28) u98 98) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z293,(R Z4715 u124 124),Z293,Z293⟩,⟨Z1075,(R Z5575 u124 124),Z1075,Z1075⟩,⟨(R u7 Z1986 7),Z6979,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R Z5750 u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R (R Z7249 u28 28) u98 98),Z2196,Z2196⟩,Z3521⟩,⟨⟨Z663,Z5218,Z663,Z663⟩,⟨(R u96 Z1580 96),(R Z5827 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7482,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4582 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,Z5448,Z910,Z910⟩,⟨Z1862,(R Z6876 u116 116),Z1862,Z1862⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7768 u28 28) u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4775 u76 76) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5676 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z7035,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z489 u76 76),(R (R Z4893 u76 76) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1341,(R (R Z5771 u112 112) u120 120),Z1341,Z1341⟩,⟨Z2252,Z7278,Z2252,Z2252⟩,Z3644⟩,⟨⟨(R u7 Z713 7),(R (R Z5284 u107 107) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5847 u112 112) u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 Z2551 121),(R Z7520 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4092⟩⟩,⟨⟨⟨Z141,Z4628,Z141,Z141⟩,⟨(R u84 Z1001 84),(R Z5477 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1899,Z6895,Z1899,Z1899⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7825 u116 116),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4810 u76 76) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5699 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7134 u28 28),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3378⟩,⟨⟨Z550,(R Z4964 u124 124),Z550,Z550⟩,⟨Z1389,(R Z5790 u107 107),Z1389,Z1389⟩,⟨(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),Z7332,(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124)⟩,Z3754⟩,⟨⟨(R u71 Z749 71),Z5322,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,(R (R Z5866 u120 120) u124 124),Z1723,Z1723⟩,⟨Z2619,Z7640,Z2619,Z2619⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4359 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5380 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),(R Z6783 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2664 u116 116),(R Z7696 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z265,(R Z4684 u120 120),Z265,Z265⟩,⟨Z1051,(R Z5505 u127 127),Z1051,Z1051⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6922 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u1 Z392 1),(R Z4862 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z5730 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z7203,Z2151,Z2151⟩,Z3471⟩,⟨⟨Z635,(R Z5045 u124 124),Z635,Z635⟩,⟨Z1490,(R (R Z5813 u107 107) u127 127),Z1490,Z1490⟩,⟨Z2425,(R Z7442 u116 116),Z2425,Z2425⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4496,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,(R (R Z5401 u112 112) u124 124),Z895,Z895⟩,⟨Z1830,(R Z6858 u98 98),Z1830,Z1830⟩,⟨Z2731,(R Z7754 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z298,(R (R Z4724 u120 120) u124 124),Z298,Z298⟩,⟨Z1082,(R (R Z5586 u124 124) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R Z6997 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z453,(R Z4878 u76 76),Z453,Z453⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z5755 u107 107),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R Z2212 u171 171),(R (R Z7255 u28 28) u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3546⟩,⟨⟨Z679,(R Z5233 u124 124),Z679,Z679⟩,⟨(R u96 Z1585 96),(R Z5831 u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2509 57),(R Z7488 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4592 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z5457 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6881 u116 116),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2826,Z7791,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z326 71),(R Z4789 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z5680 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2038,Z7048,Z2038,Z2038⟩,Z3322⟩,⟨⟨Z503,(R (R Z4897 u76 76) u127 127),Z503,Z503⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5777 u124 124),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2256,(R Z7288 u116 116),Z2256,Z2256⟩,Z3651⟩,⟨⟨(R u7 Z720 7),(R Z5291 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5851 u112 112) u120 120) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z7528 u28 28),Z2576,Z2576⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4644 u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1008 84),Z5484,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1905,(R Z6899 u116 116),Z1905,Z1905⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7832 u116 116),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4825 u76 76) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z5703 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2081 u112 112) u120 120),Z7155,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3385⟩,⟨⟨Z557,(R Z5010 u124 124),Z557,Z557⟩,⟨Z1393,(R (R Z5794 u107 107) u124 124),Z1393,Z1393⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7358 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3800⟩,⟨⟨Z769,(R Z5326 u127 127),Z769,Z769⟩,⟨Z1732,(R (R Z5870 u120 120) u127 127),Z1732,Z1732⟩,⟨Z2629,(R Z7648 u28 28),Z2629,Z2629⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4392,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z5384 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),Z6801,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2669,(R Z7728 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z269,Z4696,Z269,Z269⟩,⟨Z1058,(R Z5530 u124 124),Z1058,Z1058⟩,⟨(R (R Z1972 u98 98) u110 110),Z6943,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4866 u76 76) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R (R Z5737 u112 112) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2166,Z7227,Z2166,Z2166⟩,Z3498⟩,⟨⟨Z647,(R Z5052 u124 124),Z647,Z647⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5817 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7446 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4547 u124 124),Z35,Z35⟩,⟨(R u84 Z902 84),(R Z5411 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1834,Z6864,Z1834,Z1834⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7760 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4732 u124 124) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5666,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2007 71),Z7005,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨Z473,(R (R Z4883 u76 76) u112 112),Z473,Z473⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5759 u107 107) u124 124),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2244,(R Z7263 u116 116),Z2244,Z2244⟩,Z3609⟩,⟨⟨(R Z700 u110 110),(R Z5270 u112 112),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u96 Z1637 96),(R (R Z5835 u120 120) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2535 121),Z7507,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4044 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4612 u107 107) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),(R Z5466 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1873,Z6887,Z1873,Z1873⟩,⟨Z2834,(R Z7799 u98 98),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z330 71),(R Z4793 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R (R Z5691 u112 112) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2047,Z7057,Z2047,Z2047⟩,Z3352⟩,⟨⟨Z531,(R (R (R Z4902 u76 76) u120 120) u127 127),Z531,Z531⟩,⟨Z1375,(R Z5782 u127 127),Z1375,Z1375⟩,⟨Z2260,Z7295,Z2260,Z2260⟩,Z3666⟩,⟨⟨(R u71 Z733 71),(R Z5305 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1677 1),(R Z5856 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7593 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4655 u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5489 u112 112),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1914,Z6903,Z1914,Z1914⟩,⟨Z2888,(R Z7844 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4842 u76 76) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1198,(R (R Z5707 u124 124) u127 127),Z1198,Z1198⟩,⟨(R u57 Z2089 57),(R Z7168 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3422⟩,⟨⟨Z599,(R Z5020 u127 127),Z599,Z599⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z5798 u107 107) u112 112),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2332,Z7380,Z2332,Z2332⟩,Z3824⟩,⟨⟨(R Z782 u32 32),(R Z5361 u124 124),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1738,Z6717,Z1738,Z1738⟩,⟨(R Z2635 u179 179),Z7656,(R Z2635 u179 179),(R Z2635 u179 179)⟩,(R Z4305 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4412 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R (R Z5389 u107 107) u127 127),Z859,Z859⟩,⟨Z1821,Z6828,Z1821,Z1821⟩,⟨Z2677,(R Z7738 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z289,(R Z4703 u124 124),Z289,Z289⟩,⟨Z1070,(R Z5555 u107 107),Z1070,Z1070⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z6956,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,Z3018⟩,⟨⟨(R u65 Z424 65),(R (R Z4870 u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R Z5744 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z7237,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3505⟩,⟨⟨Z652,(R (R Z5056 u124 124) u127 127),Z652,Z652⟩,⟨Z1569,(R (R Z5821 u112 112) u124 124),Z1569,Z1569⟩,⟨Z2459,Z7458,Z2459,Z2459⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4557,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),(R (R Z5416 u120 120) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1838,Z6869,Z1838,Z1838⟩,⟨Z2761,(R (R Z7764 u28 28) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4748 u76 76) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5672 u107 107),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z7031,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z485,(R (R (R Z4888 u76 76) u112 112) u127 127),Z485,Z485⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5766 u124 124),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2248,(R Z7269 u98 98),Z2248,Z2248⟩,Z3633⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5278 u107 107) u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5841 u112 112) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 Z2544 121),Z7513,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4064⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4619 u107 107) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z5472 u127 127),Z969,Z969⟩,⟨Z1894,(R Z6891 u28 28),Z1894,Z1894⟩,⟨Z2850,(R Z7812 u98 98),Z2850,Z2850⟩⟩,⟨⟨Z334,(R (R Z4797 u76 76) u124 124),Z334,Z334⟩,⟨(R u71 Z1158 71),(R Z5695 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2055,Z7079,Z2055,Z2055⟩,Z3359⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4946,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1385,(R (R Z5786 u120 120) u124 124),Z1385,Z1385⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z7308,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3691⟩,⟨⟨(R u71 Z742 71),(R (R Z5312 u124 124) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R (R Z5860 u120 120) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7627,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4666 u112 112) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5493 u112 112) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1922,(R Z6909 u98 98),Z1922,Z1922⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7850,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4846 u76 76) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),Z5713,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2115 121),Z7183,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3430⟩,⟨⟨Z620,Z5030,Z620,Z620⟩,⟨Z1464,(R Z5803 u107 107),Z1464,Z1464⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7393 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3868⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5372 u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1788,Z6725,Z1788,Z1788⟩,⟨Z2656,Z7682,Z2656,Z2656⟩,(R Z4311 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30450 ok30450)
