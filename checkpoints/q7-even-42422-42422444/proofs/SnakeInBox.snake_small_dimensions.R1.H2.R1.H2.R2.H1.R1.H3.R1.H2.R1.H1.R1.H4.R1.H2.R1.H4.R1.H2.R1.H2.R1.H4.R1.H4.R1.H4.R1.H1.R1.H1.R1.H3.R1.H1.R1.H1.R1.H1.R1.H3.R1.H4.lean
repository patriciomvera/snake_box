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
private def s34462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9329164312) (lf 57349) (lf 57349)) (node (lf 12819095703) (lf 8412670146501176623132) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 8456503382) (lf 14161600707) (lf 14161600707)) (node (lf 57731273482279) (lf 792726999885283370) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 900799099506311300) (lf 1053944576715079738) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8486322024707295297670) (lf 954862083492184116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 675614717875765256) (lf 50033081294923) (lf 50033081294923)) (lf 110621361578709332567834670)) (node (node (lf 5436219409) (lf 9329049696) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 100064014762038) (lf 7449600047) (lf 7449600047)) (node (lf 114912791199944) (lf 792710507210866700) (lf 114912791199944) (lf 114912791199944)) (lf 3211529)) (node (node (lf 18143619768329) (lf 102262634922008) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 109959619477576) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777864) (lf 8191246163922941165590) (lf 1777864) (lf 1777864)) (lf 3342663))) (node (node (node (lf 1335429) (lf 85771236081692) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 819749695953223724) (lf 2617548835) (lf 2617548835)) (node (lf 15369674957) (lf 119854284406874) (lf 15369674957) (lf 15369674957)) (node (lf 131407143297191) (lf 1071957878195994672) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 1053952273028038728) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101166882259080) (lf 981883682867068980) (lf 101166882259080) (lf 101166882259080)) (node (lf 8043708269824413548682) (lf 8191246156226359771144) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129789796432)) (node (node (lf 3422740499) (lf 126452897808486) (lf 3422740499) (lf 3422740499)) (node (lf 1369155862660481040) (lf 1053944575440011322) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14295916691) (lf 6272586620770541846548) (lf 14295916691) (lf 14295916691)) (lf 3326223)) (node (node (lf 102815008792731) (lf 981901273039798296) (lf 102815008792731) (lf 102815008792731)) (node (lf 34088820293674) (lf 981896877409255500) (lf 34088820293674) (lf 34088820293674)) (node (lf 999919527894007962) (lf 828752501724708890) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162463))) (node (node (node (lf 2483101701) (lf 954862086377865268) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 1053936877918928940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113812943986883) (lf 126452293746784) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500738633) (lf 936859785516154954) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647185) (lf 116556286296075) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 900819986804178998) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 7305577262904345001996) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 46732801155093) (lf 9060728952) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 954873080621727816) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 828755799856988180) (lf 52232641470535) (lf 52232641470535)) (lf 3326235)) (node (node (lf 15944730714125) (lf 119853210615832) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705567) (lf 116555749441620) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 101165808025632) (lf 53332690018385) (lf 53332690018385)) (lf 3187075))) (node (node (node (lf 319495) (lf 918834388602028086) (lf 319495) (lf 319495)) (node (lf 125906229436549) (lf 819754095744565300) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333810761) (lf 126451891175526) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857656139978) (lf 8191327255104513048646) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433735) (lf 119856096346202) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 100064014549046) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 7453178237092054122508) (lf 14966972619) (lf 14966972619)) (lf 8121139304)) (node (node (lf 7822230220957683957892) (lf 98961818288152) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517749035156) (lf 109959216627784) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287332425) (lf 6493974572352735019030) (lf 53332287332425) (lf 53332287332425)) (lf 3309867)) (node (node (lf 2214846487) (lf 126451891093528) (lf 2214846487) (lf 2214846487)) (node (lf 1564849) (lf 1053958869493825620) (lf 1564849) (lf 1564849)) (node (lf 15369789635) (lf 8191210142822503530532) (lf 15369789635) (lf 15369789635)) (lf 9060401176)))) (node (node (node (node (lf 548869) (lf 918820095219302428) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 85768350122012) (lf 1318945) (lf 1318945)) (node (lf 13758963907) (lf 125352782102614) (lf 13758963907) (lf 13758963907)) (node (lf 57731273252903) (lf 999900283755282474) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 352267) (lf 102263910498362) (lf 352267) (lf 352267)) (node (lf 12416589991) (lf 954862084565925940) (lf 12416589991) (lf 12416589991)) (node (lf 99740291179273090748661770) (lf 7674566185375712411656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411994831)) (node (node (lf 14026940557) (lf 9329115232) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 954865383637680186) (lf 16040468655) (lf 16040468655)) (node (lf 114912791167120) (lf 101164465848332) (lf 114912791167120) (lf 114912791167120)) (lf 3326217)) (node (node (lf 48930482233365) (lf 981894675969933336) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651925142) (lf 8634031101774372962380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51683154083914) (lf 8781587010278994346006) (lf 51683154083914) (lf 51683154083914)) (lf 3260747))) (node (node (node (lf 1335431) (lf 94567060471852) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 819749698234925100) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276964864194) (lf 1026940570264436826) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 1071983720075411622) (lf 972874283515314224) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112710479126669) (lf 954875280517398604) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831877675) (lf 98964100350004) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 8191327221019652587528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974947)) (node (node (lf 12013707411) (lf 126453166309478) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 7822338331533634011208) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 8781343814799604269076) (lf 1744981) (lf 1744981)) (lf 3326229)) (node (node (lf 120409073885339) (lf 1053958868151468056) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 1026932873280389196) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701911) (lf 828759098794573850) (lf 69825498701911) (lf 69825498701911)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 98965375418420) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499043) (lf 981879284820557868) (lf 99517413499043) (lf 99517413499043)) (node (lf 927851487757353094) (lf 8053981280) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1925227) (lf 114361558171728) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 9060483158) (lf 647199) (lf 647199)) (node (lf 8633913991695749628042) (lf 900819989085880374) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 8191020978444014092300) (lf 7449747535) (lf 7449747535)) (lf 8121147495)) (node (node (lf 83418980732527781374738436) (lf 85768349646872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 1035937872303800392) (lf 12550824099) (lf 12550824099)) (node (lf 4353854987594686316566) (lf 999900282278887444) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3277089)) (node (node (lf 17594132365324) (lf 119854821228568) (lf 17594132365324) (lf 17594132365324)) (node (lf 11732696719070832476190) (lf 981901275053113428) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332622901328) (lf 828755800930730020) (lf 53332622901328) (lf 53332622901328)) (lf 94567328481304))) (node (node (node (lf 1368199) (lf 100064886964278) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 7527172400960118521908) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027399367) (lf 128651317149802) (lf 14027399367) (lf 14027399367)) (node (lf 1071985919098699946) (lf 8191291228506517274698) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695919) (lf 119854821228551) (lf 1695919) (lf 1695919)) (node (lf 95119165653132) (lf 1053942375477149750) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040845519) (lf 7453205258689818394636) (lf 16040845519) (lf 16040845519)) (lf 69826908110942)) (node (node (lf 84022336846697872777953286) (lf 1035926877187244056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 1026930673720262728) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 720658410730946582) (lf 48933972287513) (lf 48933972287513)) (lf 3309873)) (node (node (lf 4228112411) (lf 8456634392) (lf 4228112411) (lf 4228112411)) (node (lf 1515681) (lf 119853210615894) (lf 1515681) (lf 1515681)) (node (lf 15504007331) (lf 855785095410728998) (lf 15504007331) (lf 15504007331)) (lf 9328918552)))) (node (node (node (node (lf 548875) (lf 981870490002604060) (lf 548875) (lf 548875)) (node (lf 10625473221738958618640) (lf 85769960816668) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15369609411) (lf 128650914381910) (lf 15369609411) (lf 15369609411)) (node (lf 65427854647335) (lf 7674755355251759988778) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1400971) (lf 954873081225707592) (lf 1400971) (lf 1400971)) (node (lf 11879620745) (lf 98962489655348) (lf 11879620745) (lf 11879620745)) (node (lf 129206509478091) (lf 891813890416492552) (lf 129206509478091) (lf 129206509478091)) (lf 1076488969238724782)) (node (node (lf 11879587985) (lf 1035953267949748324) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 102263037804602) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 5903633724897170210836) (lf 6107603027) (lf 6107603027)) (lf 3260685)) (node (node (lf 1269787) (lf 1053952271081603096) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 112156629188684) (lf 12416639157) (lf 12416639157)) (node (lf 423388398255423514) (lf 6051252716781923729434) (lf 423388398255423514) (lf 423388398255423514)) (lf 3244369))) (node (node (node (lf 1597579) (lf 94567060668460) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 900814491527741484) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964814980) (lf 1053962167089184858) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 62129454243941) (lf 972881985465417790) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552835717) (lf 112158239719435) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082665643) (lf 1035926878798266420) (lf 102816082665643) (lf 102816082665643)) (node (lf 43985633099788) (lf 5682263784414951669772) (lf 43985633099788) (lf 43985633099788)) (lf 811059)) (node (node (lf 14161207443) (lf 128651921129578) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 918844282663174216) (lf 3691421747) (lf 3691421747)) (node (lf 5906276372) (lf 7010483405318030360596) (lf 5906276372) (lf 5906276372)) (lf 3277079)) (node (node (lf 6862900449933387776138) (lf 119852807929880) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454634) (lf 1053954471044661324) (lf 104466155454634) (lf 104466155454634)) (node (lf 105785658228184424664121374) (lf 7674737332057157451802) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342697))) (node (node (node (lf 10000375941) (lf 98965375549492) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 94566456492076) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 1035953266674679908) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 60480320979018) (lf 1071975470918910040) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1187975) (lf 126450683002891) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 954863182332723254) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 6051207673089068548108) (lf 6375989319) (lf 6375989319)) (lf 8523800663)) (node (node (lf 99516339626117) (lf 85770362912792) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179428) (lf 109959619199048) (lf 3557179428) (lf 3557179428)) (node (lf 66526426882133) (lf 8191327227616722354196) (lf 66526426882133) (lf 66526426882133)) (lf 3211559)) (node (node (lf 88521223348365) (lf 7516979224) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292335) (lf 116555749523540) (lf 12819292335) (lf 12819292335)) (node (lf 1859683) (lf 7969786163542802956324) (lf 1859683) (lf 1859683)) (lf 100064886702104))) (node (node (node (lf 9739988966106397196292) (lf 100064618741814) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 900818889037381684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 828743704423596040) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574823) (lf 8781623070961850581072) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 119855828156506) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 1026920778115612726) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 8191093036038052151308) (lf 62127843418185) (lf 62127843418185)) (lf 3162371)) (node (node (lf 819742003734659206) (lf 98964502642712) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091751) (lf 1035937872975020104) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769369) (lf 7453250300183650320406) (lf 66526963769369) (lf 66526963769369)) (lf 3277119)) (node (node (lf 6375858207) (lf 810733702350274588) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 119854284357718) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 972878685722574886) (lf 1876069) (lf 1876069)) (lf 128651921014808)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053928084040663068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 85769960947740) (lf 10805829789) (lf 10805829789)) (node (lf 13758963845) (lf 8456699990) (lf 13758963845) (lf 13758963845)) (node (lf 131407143526567) (lf 8781623050071129653290) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42333143932933) (lf 981894678989979720) (lf 42333143932933) (lf 42333143932933)) (node (lf 101166882275492) (lf 98964502921268) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410416439491) (lf 101164197412872) (lf 120410416439491) (lf 120410416439491)) (lf 62129856913489)) (node (node (lf 1204243) (lf 125352379449355) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 102262635233338) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 7674521155976508391444) (lf 5839151171) (lf 5839151171)) (lf 3211535)) (node (node (lf 85231410240267290920763402) (lf 112155958018072) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 112158642454604) (lf 1531963) (lf 1531963)) (node (lf 122060489244874) (lf 7453205266386399789082) (lf 122060489244874) (lf 122060489244874)) (lf 3178841))) (node (node (node (lf 7158066364012550996100) (lf 837768496066019380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 8634031084182186917932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 119855224127578) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 972886383511928902) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7527046280383705464964) (lf 116557293027412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167038635) (lf 98964100481076) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082829) (lf 6272559594774731063308) (lf 114912724082829) (lf 114912724082829)) (lf 2023635)) (node (node (lf 1220629) (lf 9060679792) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 8412670170690432434248) (lf 3959840787) (lf 3959840787)) (node (lf 48934106587207) (lf 720657311219318804) (lf 48934106587207) (lf 48934106587207)) (lf 3195163)) (node (node (lf 8043618172539877081226) (lf 128649974693912) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 116554675699796) (lf 1564735) (lf 1564735)) (node (lf 14967062686) (lf 972862188887408666) (lf 14967062686) (lf 14967062686)) (lf 3285391))) (node (node (node (lf 1220741) (lf 98965375615028) (lf 1220741) (lf 1220741)) (node (lf 15369281669) (lf 94566053969964) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 125352379547748) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 8781587032269226901566) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302667) (lf 9329115222) (lf 1302667) (lf 1302667)) (node (lf 26391299260428) (lf 954863185017077814) (lf 26391299260428) (lf 26391299260428)) (node (lf 14027448519) (lf 5903651734897633214476) (lf 14027448519) (lf 14027448519)) (lf 7986667575)) (node (node (lf 810733704834072708) (lf 94564442800152) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 981894677983346760) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 6272586621870053474326) (lf 53332287348761) (lf 53332287348761)) (lf 3326247)) (node (node (lf 86321998758028) (lf 125351842578456) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819308721) (lf 1026937271729553492) (lf 12819308721) (lf 12819308721)) (node (lf 7181459523) (lf 972878685588357156) (lf 7181459523) (lf 7181459523)) (lf 109960491499544))) (node (node (node (lf 9740205143287027277830) (lf 102263641784378) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15503581351) (lf 918833287546896436) (lf 15503581351) (lf 15503581351)) (node (lf 14564270217) (lf 6493929528659879837704) (lf 14564270217) (lf 14564270217)) (node (lf 69826438324327) (lf 8781650096957661364312) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 126450683084811) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1035927978309894198) (lf 4228243499) (lf 4228243499)) (node (lf 101553901283135817486237712) (lf 7969759128750899150860) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3252619)) (node (node (lf 819742003734659206) (lf 1035927976698888216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 1053952272021405768) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564360392) (lf 999900282413105174) (lf 14564360392) (lf 14564360392)) (lf 3211591)) (node (node (lf 14966595743) (lf 819740902544556060) (lf 14966595743) (lf 14966595743)) (node (lf 1663171) (lf 126450683084886) (lf 1663171) (lf 1663171)) (node (lf 6980149284) (lf 8781587019075087368230) (lf 6980149284) (lf 6980149284)) (lf 8053260295))))) (node (node (node (node (node (lf 90117) (lf 810733704162213916) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 954848890426392604) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1053967664244621398) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 909828291207708714) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1138699) (lf 102263910432826) (lf 1138699) (lf 1138699)) (node (lf 11879637157) (lf 8412670159695316156468) (lf 11879637157) (lf 11879637157)) (node (lf 50032947060803) (lf 8191047997842755108872) (lf 50032947060803) (lf 50032947060803)) (lf 110620845065368920025317422)) (node (node (lf 9731940489) (lf 8053850119) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 100064014827574) (lf 11879702699) (lf 11879702699)) (node (lf 941365585509941392) (lf 936849886958714892) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227913)) (node (node (lf 48930482233367) (lf 102263037575192) (lf 48930482233367) (lf 48930482233367)) (node (lf 135801968320663) (lf 954875276960628812) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 7674755344256643710998) (lf 1794139) (lf 1794139)) (lf 3162443))) (node (node (node (lf 1597573) (lf 85771236130844) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 819749696624312364) (lf 2885984291) (lf 2885984291)) (node (lf 14295867525) (lf 119854821277786) (lf 14295867525) (lf 14295867525)) (node (lf 135805189808295) (lf 7969930285327948841008) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 109960223457352) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 981883683269722164) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 891787499989942280) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129789796400)) (node (node (lf 3025491222364862709779) (lf 126453166243942) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879702701) (lf 102262635364410) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 6493947549655459119124) (lf 14698569923) (lf 14698569923)) (lf 3178773)) (node (node (lf 120407194837147) (lf 116554675683352) (lf 120407194837147) (lf 120407194837147)) (node (lf 34088820293658) (lf 112157703012428) (lf 34088820293658) (lf 34088820293658)) (node (lf 1826911) (lf 828753601236353050) (lf 1826911) (lf 1826911)) (lf 3211615))) (node (node (node (lf 1409392645) (lf 98965106901044) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 94566053756972) (lf 11611185315) (lf 11611185315)) (node (lf 127007083520195) (lf 128650377511008) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642313) (lf 111063023288394) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 385035) (lf 116557561659476) (lf 385035) (lf 385035)) (node (lf 8633859947400709554314) (lf 900819987475267638) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 7453151215494289850380) (lf 5436465227) (lf 5436465227)) (lf 135255098540210)) (node (node (lf 46732801187861) (lf 8456699915) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 981894675970048072) (lf 12550856883) (lf 12550856883)) (node (lf 65427317907527) (lf 855785094202769428) (lf 65427317907527) (lf 65427317907527)) (lf 3178785)) (node (node (lf 18143888187405) (lf 1026940568519524376) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672815) (lf 116556286312532) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 8191327234213792120864) (lf 53332690018337) (lf 53332690018337)) (lf 3219847))) (node (node (node (lf 581639) (lf 954863185889493046) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 819754096281436212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 126452293828710) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857656139946) (lf 972886378143219782) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695879) (lf 1026940571136852058) (lf 1695879) (lf 1695879)) (node (lf 96768634470564) (lf 981884780768084022) (lf 96768634470564) (lf 96768634470564)) (node (lf 16040714443) (lf 6272613637970259607564) (lf 16040714443) (lf 16040714443)) (lf 8121139288)) (node (node (lf 954862087519248516) (lf 981883680853491736) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101167217803412) (lf 109959619280968) (lf 101167217803412) (lf 101167217803412)) (node (lf 66526963769429) (lf 828750302432985110) (lf 66526963769429) (lf 66526963769429)) (lf 3178801)) (node (node (lf 4228128799) (lf 128650914381848) (lf 4228128799) (lf 4228128799)) (node (lf 1564833) (lf 116556286525524) (lf 1564833) (lf 1564833)) (node (lf 15369789603) (lf 828755801064947750) (lf 15369789603) (lf 15369789603)) (lf 9328836632)))) (node (node (node (node (lf 548871) (lf 954848892238331932) (lf 548871) (lf 548871)) (node (lf 18143888220177) (lf 85769960734748) (lf 18143888220177) (lf 18143888220177)) (node (lf 14295834819) (lf 126451354222678) (lf 14295834819) (lf 14295834819)) (node (lf 56631493189671) (lf 101166479114282) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 614411) (lf 102263037575179) (lf 614411) (lf 614411)) (node (lf 11879637129) (lf 954862085102796852) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385855918090) (lf 8191075019440519381000) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 131407411994799)) (node (node (lf 10805715081) (lf 8456503303) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 102261024538682) (lf 11745452199) (lf 11745452199)) (node (lf 114912656949392) (lf 1071957875780075532) (lf 114912656949392) (lf 114912656949392)) (lf 3178765)) (node (node (lf 48929945329673) (lf 109957605818392) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 954875279242330188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51683154083866) (lf 8191327228716233981974) (lf 51683154083866) (lf 51683154083866)) (lf 3342667))) (node (node (node (lf 1597575) (lf 94567328907308) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 819749698637578284) (lf 11208532131) (lf 11208532131)) (node (lf 954875284611940484) (lf 1035947768579670106) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 1108012517094375590) (lf 8781623053369664536624) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552868493) (lf 1026932874555457612) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 98964503003188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 972852293282758664) (lf 1679437) (lf 1679437)) (lf 974931)) (node (node (lf 14161191059) (lf 126452293746699) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 918844280918343752) (lf 11879686289) (lf 11879686289)) (node (lf 5906276434) (lf 6272613642368306118676) (lf 5906276434) (lf 5906276434)) (lf 3162391)) (node (node (lf 120407194820755) (lf 116555749425176) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276699) (lf 1035940072535146572) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701855) (lf 972878684917268506) (lf 69825498701855) (lf 69825498701855)) (lf 3342687))) (node (node (node (lf 10000343173) (lf 1026919680415924276) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 981879285223211052) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 8456634464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076801099) (lf 1071971072872398928) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647215) (lf 9328918614) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 900819989488533558) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 666609717644263436) (lf 5302214727) (lf 5302214727)) (lf 8121147479)) (node (node (lf 99516339626131) (lf 1026906483658555416) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 1053952271081717832) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 101165002719252) (lf 1777753) (lf 1777753)) (lf 3326241)) (node (node (lf 88521223397525) (lf 119855223881752) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325111) (lf 981901275455766612) (lf 12819325111) (lf 12819325111)) (node (lf 53332622901280) (lf 7969759141945038684196) (lf 53332622901280) (lf 53332622901280)) (lf 98965106622488))) (node (node (node (lf 1630343) (lf 981884783653765174) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 7822320306140008218676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270279) (lf 8456700016) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 8191327257303536304202) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 119855828107354) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96768634421388) (lf 100063075106870) (lf 96768634421388) (lf 96768634421388)) (node (lf 8781650092566125297862) (lf 8191075021639542636556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69826908110910)) (node (node (lf 84023517438318590189256710) (lf 1053941275965161496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 531458844581576742) (lf 1026930674257133640) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 66526426865689) (lf 6493992586751244533782) (lf 66526426865689) (lf 66526426865689)) (lf 3326257)) (node (node (lf 6375596059) (lf 8456699928) (lf 6375596059) (lf 6375596059)) (node (lf 1450145) (lf 1026940568519524438) (lf 1450145) (lf 1450145)) (node (lf 15772442819) (lf 891813892429758502) (lf 15772442819) (lf 15772442819)) (lf 125353386082328)))) (node (node (node (node (lf 286739) (lf 85771235885084) (lf 286739) (lf 286739)) (node (lf 87046200935750735069642768) (lf 1026906485001322524) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369674947) (lf 128651317035094) (lf 15369674947) (lf 15369674947)) (node (lf 4353927054535982596166) (lf 8191264189316566958122) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 1663115) (lf 954873081494143048) (lf 1663115) (lf 1663115)) (node (lf 12416491657) (lf 1053941275965440052) (lf 12416491657) (lf 12416491657)) (node (lf 120410282221763) (lf 936849886690279432) (lf 120410282221763) (lf 120410282221763)) (lf 131407344681134)) (node (node (lf 14027071633) (lf 125353386180708) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 981886981401952314) (lf 16040452263) (lf 16040452263)) (node (lf 5704933443) (lf 6272568606372032331796) (lf 5704933443) (lf 5704933443)) (lf 3293453)) (node (node (lf 50031738724379) (lf 109958679560216) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 1053954470104973388) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 6272613645666841002010) (lf 122610245066955) (lf 122610245066955)) (lf 3260753))) (node (node (node (lf 1335443) (lf 94566053412875) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 918828890037256236) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964864132) (lf 1053962167626055770) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 66527500755045) (lf 999903583229689918) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552966797) (lf 112159515148364) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 1053941276368257076) (lf 129204361732267) (lf 129204361732267)) (node (lf 5167988748) (lf 5903624713299868942348) (lf 5167988748) (lf 5167988748)) (lf 679987)) (node (node (lf 12013756563) (lf 128650914381835) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 918844283200045128) (lf 3959857203) (lf 3959857203)) (node (lf 14295916693) (lf 7453205263087864905748) (lf 14295916693) (lf 14295916693)) (lf 3293463)) (node (node (lf 8043492070650799079562) (lf 6443155480) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454618) (lf 112158240014412) (lf 104466155454618) (lf 104466155454618)) (node (lf 105785658228184424395685918) (lf 8191246166121964421146) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162479))) (node (node (node (lf 11074117765) (lf 98964099989511) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 1035922480349102124) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 1035953267077333092) (lf 1646665) (lf 1646665)) (node (lf 60480320978986) (lf 122058139566174) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1302673) (lf 9060614230) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 954863183003811894) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 6493929530858903093260) (lf 7449731143) (lf 7449731143)) (lf 8523800631)) (node (node (lf 117108525670533) (lf 954857684640038936) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557179412) (lf 981894676372734024) (lf 3557179412) (lf 3557179412)) (node (lf 48934106603545) (lf 972858890352525332) (lf 48934106603545) (lf 48934106603545)) (lf 3227943)) (node (node (lf 720662262378037388) (lf 8053850136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819292319) (lf 116556286394452) (lf 12819292319) (lf 12819292319)) (node (lf 6913040483) (lf 8191147092427720228900) (lf 6913040483) (lf 6913040483)) (lf 102263641554968))) (node (node (node (lf 79791760533807327459983364) (lf 100063074762763) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282290339) (lf 900818889574252596) (lf 12282290339) (lf 12282290339)) (node (lf 119310502125705) (lf 7674512142180183867400) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856897071) (lf 999913473465630800) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473613) (lf 119856096591962) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 1026920778652483638) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 738667311682322444) (lf 62128917192781) (lf 62128917192781)) (lf 3187075)) (node (node (lf 86871553228934) (lf 900819985864507416) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015777091735) (lf 1035937873511891016) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426767385) (lf 8191120063133374562326) (lf 66526426767385) (lf 66526426767385)) (lf 3309887)) (node (node (lf 10805829787) (lf 810733702887145500) (lf 10805829787) (lf 10805829787)) (node (lf 6644359235) (lf 119854821228630) (lf 6644359235) (lf 6644359235)) (node (lf 6980149346) (lf 999900283486847014) (lf 6980149346) (lf 6980149346)) (lf 128652189450264)))) (node (node (node (node (lf 1106053) (lf 85771236016156) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 85770363600924) (lf 10805813393) (lf 10805813393)) (node (lf 15369674953) (lf 1026940568519573594) (lf 15369674953) (lf 15369674953)) (node (lf 127008828350631) (lf 972878686393663536) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42334217674757) (lf 981894679258415176) (lf 42334217674757) (lf 42334217674757)) (node (lf 96768164659336) (lf 981883681256456244) (lf 96768164659336) (lf 96768164659336)) (node (lf 129206509461699) (lf 1071957875511640072) (lf 129206509461699) (lf 129206509461699)) (lf 62129856913457)) (node (node (lf 1543675923) (lf 125353654681700) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227842879504) (lf 102263037886522) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5839151123) (lf 8191029990041315360788) (lf 5839151123) (lf 5839151123)) (lf 3244303)) (node (node (lf 85232590831888008332066826) (lf 1035940071326973976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115739) (lf 981896875395989580) (lf 34638576115739) (lf 34638576115739)) (node (lf 122060489244826) (lf 8191075029336124031002) (lf 122060489244826) (lf 122060489244826)) (lf 3227993))) (node (node (node (lf 1089541) (lf 900818890580885556) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 954857687056285740) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 125352379449440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 999907981276201030) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046286980775231620) (lf 116557561462868) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204361715875) (lf 98964503134260) (lf 129204361715875) (lf 129204361715875)) (node (lf 13758980237) (lf 6493920523659648335884) (lf 13758980237) (lf 13758980237)) (lf 2023603)) (node (node (lf 46732801122323) (lf 8053981195) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 8634031099575349706824) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 8781370836397368541204) (lf 52232775721031) (lf 52232775721031)) (lf 3244315)) (node (node (lf 1286173) (lf 7516897304) (lf 1286173) (lf 1286173)) (node (lf 34638576148527) (lf 1026937269984608340) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610177917086) (lf 828753601639006240) (lf 122610177917086) (lf 122610177917086)) (lf 3309935))) (node (node (node (lf 1351813) (lf 98964502642699) (lf 1351813) (lf 1351813)) (node (lf 99517413499013) (lf 94566456688684) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 125352782200932) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962027) (lf 972881980096708670) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433739) (lf 9060728918) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 100062001283126) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 6051225687487578062860) (lf 14966989007) (lf 14966989007)) (lf 16577781943)) (node (node (lf 954848892909928580) (lf 94566053412888) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101167217918116) (lf 1035937872303882312) (lf 101167217918116) (lf 101167217918116)) (node (lf 66526426882121) (lf 828747003898052630) (lf 66526426882121) (lf 66526426882121)) (lf 3162411)) (node (node (lf 87971467526284) (lf 125352379449368) (lf 87971467526284) (lf 87971467526284)) (node (lf 12819308705) (lf 1035944470581657684) (lf 12819308705) (lf 12819308705)) (node (lf 7181459491) (lf 999900283352629284) (lf 7181459491) (lf 7181459491)) (lf 112159514787864))) (node (node (node (lf 9731907717) (lf 981886982677020730) (lf 9731907717) (lf 9731907717)) (node (lf 15503646887) (lf 918833288083767348) (lf 15503646887) (lf 15503646887)) (node (lf 119311039013001) (lf 828744803935240200) (lf 119311039013001) (lf 119311039013001)) (node (lf 61030076833839) (lf 1071975465952804952) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957257) (lf 126453166162016) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 1053942376416755766) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298454544) (lf 8191120057635816423436) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3260675)) (node (node (lf 18143619768341) (lf 100063074762776) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 1053952272424058952) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564360392) (lf 101165136936982) (lf 14564360392) (lf 14564360392)) (lf 3227975)) (node (node (lf 10671579287) (lf 837755300651417628) (lf 10671579287) (lf 10671579287)) (node (lf 1728707) (lf 128649974775894) (lf 1728707) (lf 1728707)) (node (lf 15369789605) (lf 828759099868315690) (lf 15369789605) (lf 15369789605)) (lf 9060679704))))) (node (node (node (node (node (lf 155653) (lf 819740903416971292) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 954848890963263516) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 125351842578518) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 936849888971980842) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 106507) (lf 102263642062906) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 8486457135990288580660) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 6493974564656153624584) (lf 58829979623499) (lf 58829979623499)) (lf 110621361578709332299202606)) (node (node (lf 10805715085) (lf 9060679776) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 900822188109135930) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 972878683977744396) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260681)) (node (node (lf 48929945346057) (lf 954873077803057176) (lf 48929945346057) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 954875277631717452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 7969930271034297679894) (lf 52232909840411) (lf 52232909840411)) (lf 3195211))) (node (node (node (lf 1138823) (lf 810742500255236140) (lf 1138823) (lf 1138823)) (node (lf 2886000675) (lf 8633895976193365557292) (lf 2886000675) (lf 2886000675)) (node (lf 15369609349) (lf 119855223930970) (lf 15369609349) (lf 15369609349)) (node (lf 1108016365720846534) (lf 8191291214212866113584) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017453136398098442) (lf 109960491892808) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 32438747504683) (lf 1053941275965521972) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478226456714) (lf 7969930263337716285448) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 62129789599792)) (node (node (lf 10134659219) (lf 126452897874022) (lf 10134659219) (lf 10134659219)) (node (lf 1450159) (lf 102263038017594) (lf 1450159) (lf 1450159)) (node (lf 14698569875) (lf 828747003763834900) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 102814874558611) (lf 1026937269984591896) (lf 102814874558611) (lf 102814874558611)) (node (lf 34088820228122) (lf 112158239883340) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332690034775) (lf 6494019610548032061466) (lf 53332690034775) (lf 53332690034775)) (lf 3244383))) (node (node (node (lf 2483134469) (lf 981883684142137396) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 94566456410156) (lf 12148056227) (lf 12148056227)) (node (lf 127007486189767) (lf 128650914381920) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044872) (lf 972891881070067792) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 647179) (lf 119855827861590) (lf 647179) (lf 647179)) (node (lf 8633913991695816810634) (lf 8412616117599299239990) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 7674512144379207122956) (lf 5436465223) (lf 5436465223)) (lf 2023543)) (node (node (lf 46732801122309) (lf 9329164408) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388643) (lf 109957605933128) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 936849887495585812) (lf 52232641372183) (lf 52232641372183)) (lf 3211553)) (node (node (lf 17594132414484) (lf 1035947767908483096) (lf 17594132414484) (lf 17594132414484)) (node (lf 69823216672799) (lf 116556688965716) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332689952801) (lf 972865487422292000) (lf 53332689952801) (lf 53332689952801)) (lf 9329115143))) (node (node (node (lf 1122439) (lf 100064618528822) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 819754096684089396) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 126452293894246) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857655943338) (lf 999907975907491910) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433759) (lf 1035947770391609434) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 981884782378696758) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 828750301761896460) (lf 14966972615) (lf 14966972615)) (lf 8121024600)) (node (node (lf 1237015) (lf 98962489376792) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8486529204579442917448) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 7674566193072293806102) (lf 53332287332377) (lf 53332287332377)) (lf 3211569)) (node (node (lf 6375612447) (lf 128651317035032) (lf 6375612447) (lf 6375612447)) (node (lf 12416589985) (lf 116556689178708) (lf 12416589985) (lf 12416589985)) (node (lf 15772475619) (lf 828759099599880230) (lf 15772475619) (lf 15772475619)) (lf 119856096296984)))) (node (node (node (node (lf 155659) (lf 85770967367708) (lf 155659) (lf 155659)) (node (lf 53328528777241) (lf 8486484144393913319452) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369576643) (lf 126451891093590) (lf 15369576643) (lf 15369576643)) (node (lf 65428391780423) (lf 1071957877793341482) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1155211) (lf 102263910547514) (lf 1155211) (lf 1155211)) (node (lf 12416508041) (lf 954862085505450036) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385788735498) (lf 720650714149552136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407344877774)) (node (node (lf 11879456905) (lf 9060728928) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1053944574500323386) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 972854492306014220) (lf 1728595) (lf 1728595)) (lf 3195149)) (node (node (lf 48930482233353) (lf 1026930672914726936) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651826838) (lf 954875279644983372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51683154018330) (lf 972859989864153110) (lf 51683154018330) (lf 51683154018330)) (lf 3178833))) (node (node (node (lf 1204363) (lf 1035922481624170540) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 837764096744439852) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878649868420) (lf 1035947769116541018) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 1108016365720617126) (lf 999895881279586352) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293049477) (lf 1035940073810214988) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 1026919679140855860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 8781650052977196253192) (lf 44535388921869) (lf 44535388921869)) (lf 974899)) (node (node (lf 10403111059) (lf 126453166358630) (lf 10403111059) (lf 10403111059)) (node (lf 1450129) (lf 918844281589432392) (lf 1450129) (lf 1450129)) (node (lf 48384216547348) (lf 6493974571253223391252) (lf 48384216547348) (lf 48384216547348)) (lf 3211543)) (node (node (lf 120409073901723) (lf 116556286296088) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 1035940072937799756) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 999900282681540634) (lf 69825364451415) (lf 69825364451415)) (lf 3228009))) (node (node (node (lf 11074084997) (lf 1035926879670681652) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436579) (lf 1053936877919010860) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 8456700000) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076604459) (lf 999917876880851032) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 125353386082390) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 918834385984782390) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8781316788803793485836) (lf 6375989323) (lf 6375989323)) (lf 8121147447)) (node (node (lf 117108525670547) (lf 85769423388696) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 109958679674952) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1071957876316946452) (lf 53332287348821) (lf 53332287348821)) (lf 3195173)) (node (node (lf 88521223397517) (lf 125351037239320) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325103) (lf 1035944469373648980) (lf 12819325103) (lf 12819325103)) (node (lf 53332622835744) (lf 8191120070829955956772) (lf 53332622835744) (lf 53332622835744)) (lf 98965375057944))) (node (node (node (lf 1122313) (lf 100064887046198) (lf 1122313) (lf 1122313)) (node (lf 10847144912192639614982) (lf 900818887292551220) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512009) (lf 5460866824533992112136) (lf 13490512009) (lf 13490512009)) (node (lf 62129856929895) (lf 8191327260602071187536) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 119854821228555) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 100063611977782) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 828752500785184780) (lf 1712209) (lf 1712209)) (lf 69826907979838)) (node (node (lf 84023517546408279848181766) (lf 98963563118616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 531454995955236886) (lf 1026930674659786824) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 66526963769417) (lf 828753600967917590) (lf 66526963769417) (lf 66526963769417)) (lf 3162431)) (node (node (lf 4228112407) (lf 774704905868115996) (lf 4228112407) (lf 4228112407)) (node (lf 104465954111648) (lf 1035947767908483158) (lf 104465954111648) (lf 104465954111648)) (node (lf 15772442787) (lf 909828290939273254) (lf 15772442787) (lf 15772442787)) (lf 125353654517784)))) (node (node (node (node (lf 548883) (lf 1026906486276390940) (lf 548883) (lf 548883)) (node (lf 10625756950164884652048) (lf 1035913684256079900) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295867593) (lf 8053981270) (lf 14295867593) (lf 14295867593)) (node (lf 4353927054535982596134) (lf 8191327239711350259754) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 1155085) (lf 109960223178824) (lf 1155085) (lf 1155085)) (node (lf 12416589961) (lf 98963563397172) (lf 12416589961) (lf 12416589961)) (node (lf 129206375243971) (lf 972878683709308936) (lf 129206375243971) (lf 129206375243971)) (lf 131407076245678)) (node (node (lf 14027202705) (lf 125353654616164) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 981886981804605498) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 6493929535256949604372) (lf 5704933395) (lf 5704933395)) (lf 3326221)) (node (node (lf 50031738740763) (lf 109959216431128) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515703) (lf 112157702930508) (lf 1515703) (lf 1515703)) (node (lf 122610245001371) (lf 6493974574551758274586) (lf 122610245001371) (lf 122610245001371)) (lf 3293521))) (node (node (node (lf 1597587) (lf 94567329103916) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 954857684774584364) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 119854821408858) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 104465953521726) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6346382602072256233604) (lf 116557292945492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 1053941276905127988) (lf 102815948431523) (lf 102815948431523)) (node (lf 5369339916) (lf 6051198665889813790732) (lf 5369339916) (lf 5369339916)) (lf 64877763379250)) (node (node (lf 14161240211) (lf 128652189565034) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 8043735289215570313288) (lf 3959873587) (lf 3959873587)) (node (lf 14564368533) (lf 7674566191972782178324) (lf 14564368533) (lf 14564368533)) (lf 3326231)) (node (node (lf 8043618172539944263818) (lf 125351037157400) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155389082) (lf 112158642733132) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967062734) (lf 7674755346455666966554) (lf 14967062734) (lf 14967062734)) (lf 3244399))) (node (node (node (lf 1155205) (lf 98965107179572) (lf 1155205) (lf 1155205)) (node (lf 12148056197) (lf 1053936878858616876) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 1053967664647323748) (lf 48933703852103) (lf 48933703852103)) (node (lf 60480320782378) (lf 1071978769453793374) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1433745) (lf 9329049686) (lf 1433745) (lf 1433745)) (node (lf 26391299309604) (lf 8634031089679745056822) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449862223) (lf 828744804203675660) (lf 7449862223) (lf 7449862223)) (lf 7986798679)) (node (node (lf 117110136348821) (lf 94563771711512) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140413874196) (lf 8634058121173113978952) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332287348809) (lf 8781650059574266019860) (lf 53332287348809) (lf 53332287348809)) (lf 3260711)) (node (node (lf 87971467575444) (lf 8456503320) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911309487) (lf 116556689047636) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 792723701350400036) (lf 7181475939) (lf 7181475939)) (lf 102263909990424))) (node (node (node (lf 9740205138888510980100) (lf 100064618807350) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503515811) (lf 7822338320538517733428) (lf 15503515811) (lf 15503515811)) (node (lf 14564335817) (lf 8191020976244990836744) (lf 14564335817) (lf 14564335817)) (node (lf 69826572574799) (lf 8781650092559614853200) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435957261) (lf 125353654517856) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 1035927977370370102) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 828753600296828940) (lf 62128917192777) (lf 62128917192777)) (lf 3195139)) (node (node (lf 100065692762246) (lf 100062001020952) (lf 100065692762246) (lf 100065692762246)) (node (lf 101717107859607) (lf 1035937873914544200) (lf 101717107859607) (lf 101717107859607)) (node (lf 103971162662587912732344344) (lf 936849887629803542) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3350935)) (node (node (lf 10805829783) (lf 810733703289798684) (lf 10805829783) (lf 10805829783)) (node (lf 5570650179) (lf 119855223881814) (lf 5570650179) (lf 5570650179)) (node (lf 57181383442468) (lf 101166210678822) (lf 57181383442468) (lf 57181383442468)) (lf 9060614168)))) (node (node (node (node (lf 1138821) (lf 85770967646236) (lf 1138821) (lf 1138821)) (node (lf 88521290514576) (lf 85770363666460) (lf 88521290514576) (lf 88521290514576)) (node (lf 14295834757) (lf 1035947767908532314) (lf 14295834757) (lf 14295834757)) (node (lf 135805726941383) (lf 999900284157935664) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 109960223260744) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166211170440) (lf 8634058110177997701172) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314800843) (lf 7674737322161552801800) (lf 129207314800843) (lf 129207314800843)) (lf 62129856716849)) (node (node (lf 1812111379) (lf 125353654730852) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 1026922977675739194) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698586323) (lf 675621314945531924) (lf 14698586323) (lf 14698586323)) (lf 3260687)) (node (node (lf 85232590957989897410068490) (lf 112158239719448) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 8634058123372137234508) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489179290) (lf 6272631660065350516762) (lf 122060489179290) (lf 122060489179290)) (lf 3277145))) (node (node (node (lf 872488965) (lf 900818890849321012) (lf 872488965) (lf 872488965)) (node (lf 29140078338083) (lf 954857687458938924) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768226848774) (lf 125352782102624) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 108864000032838) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 253969) (lf 1026937272601968724) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 98964503199796) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432077) (lf 828743704692031500) (lf 14027432077) (lf 14027432077)) (lf 1859795)) (node (node (lf 29139004497941) (lf 9329115248) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 954873079682203720) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 6493992585651732906004) (lf 52232775720983) (lf 52232775720983)) (lf 3277083)) (node (node (lf 18143888236565) (lf 8053768216) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705591) (lf 1035944469373567060) (lf 69823216705591) (lf 69823216705591)) (node (lf 14966964382) (lf 972878685319921696) (lf 14966964382) (lf 14966964382)) (lf 3342703))) (node (node (node (lf 73735) (lf 837769595577647158) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 819754094670823476) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 125352782266468) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 7969930297422576746566) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695883) (lf 8456421387) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 1026920777310191670) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 6272586616372495335436) (lf 16040730831) (lf 16040730831)) (lf 16577773750)) (node (node (lf 954862087519248530) (lf 900818886352863256) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101167217918100) (lf 1053952271081799752) (lf 101167217918100) (lf 101167217918100)) (node (lf 48934106505241) (lf 7674539171474529533974) (lf 48934106505241) (lf 48934106505241)) (lf 3195179)) (node (node (lf 1302559) (lf 125352782102552) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 1035944470984310868) (lf 1564857) (lf 1564857)) (node (lf 15504023779) (lf 101166076461092) (lf 15504023779) (lf 15504023779)) (lf 116557292929048))) (node (node (node (lf 13490004101) (lf 102263910301754) (lf 13490004101) (lf 13490004101)) (node (lf 127005875298467) (lf 954862082821095476) (lf 127005875298467) (lf 127005875298467)) (node (lf 972891882211819656) (lf 7674521149379438624776) (lf 972891882211819656) (lf 972891882211819656)) (lf 69826438324271)) (node (node (lf 3288604689) (lf 128652189450336) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 1053942376819408950) (lf 4228243495) (lf 4228243495)) (node (lf 114912858317001) (lf 765688909446594572) (lf 114912858317001) (lf 114912858317001)) (lf 3318163)) (node (node (lf 13745439023113) (lf 100063611633688) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 109959216758856) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777876) (lf 855766399552307222) (lf 1777876) (lf 1777876)) (lf 3260743)) (node (node (lf 12819095707) (lf 900805695434719260) (lf 12819095707) (lf 12819095707)) (node (lf 1859779) (lf 7516979286) (lf 1859779) (lf 1859779)) (node (lf 15369781412) (lf 7969786166841337839658) (lf 15369781412) (lf 15369781412)) (lf 9329115160))))) (node (node (node (node (node (lf 286725) (lf 900805696709787676) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 954848891365916700) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235375299) (lf 125352379449430) (lf 15235375299) (lf 15235375299)) (node (lf 65427989127207) (lf 972878685991010346) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 221195) (lf 102262634921995) (lf 221195) (lf 221195)) (node (lf 11208532105) (lf 8634031088580233429044) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 828750301493461000) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 110621361574202983892762670)) (node (node (lf 11879456909) (lf 8053850123) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 918836586618650682) (lf 12819243183) (lf 12819243183)) (node (lf 114912791199888) (lf 999900281742016524) (lf 114912791199888) (lf 114912791199888)) (lf 3293449)) (node (node (lf 18143619751945) (lf 109956934729752) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 8486457149184428113996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 8191291199919214952470) (lf 50033349713947) (lf 50033349713947)) (lf 3244363))) (node (node (node (lf 1204359) (lf 819749699509993516) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 819749697698054188) (lf 3422871587) (lf 3422871587)) (node (lf 15369674885) (lf 1026940569861783642) (lf 15369674885) (lf 15369674885)) (node (lf 1108016365720846502) (lf 8191327243009885143088) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95118293082253) (lf 954875280248963148) (lf 95118293082253) (lf 95118293082253)) (node (lf 32438613270563) (lf 98963563479092) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634058123378647646346) (lf 936823496263729160) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 62129386946608)) (node (node (lf 10403094675) (lf 126451891093515) (lf 10403094675) (lf 10403094675)) (node (lf 1450157) (lf 102263038083130) (lf 1450157) (lf 1450157)) (node (lf 981901281160872082) (lf 7453178241490100633620) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227925)) (node (node (lf 120407060603027) (lf 1035944469373550616) (lf 120407060603027) (lf 120407060603027)) (node (lf 32438948806682) (lf 112158642536524) (lf 32438948806682) (lf 32438948806682)) (node (lf 69825498701915) (lf 828755800259641370) (lf 69825498701915) (lf 69825498701915)) (lf 3277151))) (node (node (node (lf 2483200005) (lf 98965106982964) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 981879283209945132) (lf 15369281699) (lf 15369281699)) (node (lf 127007486173379) (lf 128651317035104) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196226605860028488) (lf 999913478834339920) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 385055) (lf 119856096297046) (lf 385055) (lf 385055)) (node (lf 8633913990596238000266) (lf 900819988549009462) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 7969660049559096819724) (lf 6376005711) (lf 6376005711)) (lf 8523817079)) (node (node (lf 83417800140907063963435012) (lf 900805692213133336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 1026930672914841672) (lf 12282388627) (lf 12282388627)) (node (lf 4353854988144777773078) (lf 972878684514615316) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3244321)) (node (node (lf 15944663597068) (lf 119854284357656) (lf 15944663597068) (lf 15944663597068)) (node (lf 11732412989545260630046) (lf 981901273442500692) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332287299617) (lf 828753601907441700) (lf 53332287299617) (lf 53332287299617)) (lf 85771235328024))) (node (node (node (lf 1237127) (lf 100061329932299) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 837768494790950964) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745161) (lf 128650914431082) (lf 57730333745161) (lf 57730333745161)) (node (lf 129207784521898) (lf 1071965570348154950) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695903) (lf 119856096477274) (lf 1695903) (lf 1695903)) (node (lf 96768634470540) (lf 981884782781349942) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714439) (lf 7010483400919983849484) (lf 16040714439) (lf 16040714439)) (lf 69826438225983)) (node (node (lf 47832447000599) (lf 1026919677798285336) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307680295) (lf 8634103157169387765832) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 8191075027137100775446) (lf 66526426865737) (lf 66526426865737)) (lf 3244337)) (node (node (lf 2080595991) (lf 8053981208) (lf 2080595991) (lf 2080595991)) (node (lf 1515697) (lf 116556689244244) (lf 1515697) (lf 1515697)) (node (lf 15504007363) (lf 8781442903887011250214) (lf 15504007363) (lf 15504007363)) (lf 9060483096)))) (node (node (node (node (lf 286731) (lf 85771235803164) (lf 286731) (lf 286731)) (node (lf 53328528777233) (lf 981870488727535644) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295867587) (lf 126452293746774) (lf 14295867587) (lf 14295867587)) (node (lf 61029808136231) (lf 8781505956480817807402) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 918844284206678088) (lf 1269899) (lf 1269899)) (node (lf 12416589989) (lf 981883680853770292) (lf 12416589989) (lf 12416589989)) (node (lf 120410416455883) (lf 828753600028393480) (lf 120410416455883) (lf 120410416455883)) (lf 131407344877742)) (node (node (lf 14026940553) (lf 1035953267681312868) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 102262635151418) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 8781623033578455236620) (lf 5839167571) (lf 5839167571)) (lf 3244301)) (node (node (lf 396334361072549908) (lf 1035937872303685656) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 9076653868811560468630) (lf 981896874993303628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033282596890) (lf 8781650060673777647638) (lf 50033282596890) (lf 50033282596890)) (lf 3211601))) (node (node (node (lf 1335435) (lf 94567329038380) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 900814489917128748) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276696379524) (lf 1035947769519194202) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 9076870067985174806694) (lf 936853188446388286) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479093893) (lf 112159246712908) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267569981440010) (lf 1035926878395613236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5369339978) (lf 5534689831825006821388) (lf 5369339978) (lf 5369339978)) (lf 811091)) (node (node (lf 12013723795) (lf 128652189499498) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 8633995070778330677320) (lf 1466419) (lf 1466419)) (node (lf 5704925204) (lf 828750302298767380) (lf 5704925204) (lf 5704925204)) (lf 3227927)) (node (node (lf 120409073868947) (lf 116556688949272) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 1053954470507790412) (lf 102816351084699) (lf 102816351084699)) (node (lf 105784551419033653416149022) (lf 101165405372442) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309929))) (node (node (node (lf 1122437) (lf 1053941278180196404) (lf 1122437) (lf 1122437)) (node (lf 12148121765) (lf 94566053838892) (lf 12148121765) (lf 12148121765)) (node (lf 1035941177416278150) (lf 1035953266137808996) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 58830516477995) (lf 118759604682840) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187979) (lf 125353654517846) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 918834387595395126) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 5682272791614206427148) (lf 7449731147) (lf 7449731147)) (lf 8523800679)) (node (node (lf 117110136283283) (lf 85769960259608) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140413874196) (lf 109959216545864) (lf 29140413874196) (lf 29140413874196)) (node (lf 48934106603593) (lf 8191246162823429537812) (lf 48934106603593) (lf 48934106603593)) (lf 3162407)) (node (node (lf 86322065875085) (lf 126450683084824) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 1053958868151566420) (lf 12819325087) (lf 12819325087)) (node (lf 53332220182560) (lf 765702103586127908) (lf 53332220182560) (lf 53332220182560)) (lf 100064618266648))) (node (node (node (lf 40133852209157) (lf 1035927978913873974) (lf 40133852209157) (lf 40133852209157)) (node (lf 10847144912193109417990) (lf 900818887963639860) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119311039013063) (lf 6493920521460625080328) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826572574827) (lf 972891875701358672) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140957193) (lf 119856096542810) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 100064014630966) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 7969732107153134878732) (lf 53331750395977) (lf 53331750395977)) (lf 69826371108926)) (node (node (lf 84023517546408279781031942) (lf 98964099989528) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 8634112164368642523208) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287234073) (lf 828755799991205910) (lf 53332287234073) (lf 53332287234073)) (lf 3244351)) (node (node (lf 6375596055) (lf 8412526031313100505116) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1053962166686400598) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 936849888703545382) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 126452897726488)))) (node (node (node (node (lf 548899) (lf 1035913685531148316) (lf 548899) (lf 548899)) (node (lf 10625756950164884619280) (lf 1053928082765594652) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369609417) (lf 8456634454) (lf 15369609417) (lf 15369609417)) (node (lf 131407143526599) (lf 972870984980430890) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217707533) (lf 109960491614280) (lf 42334217707533) (lf 42334217707533)) (node (lf 828759099600830600) (lf 98964100268084) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314784459) (lf 999900281473581064) (lf 129207314784459) (lf 129207314784459)) (lf 1076488969238724782)) (node (node (lf 7674638256168252833928) (lf 125353386246244) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8781505959783715651750) (lf 102262098362426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 828744804740546580) (lf 6107619411) (lf 6107619411)) (lf 3162383)) (node (node (lf 50031738707987) (lf 109959619084312) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515701) (lf 112158239801420) (lf 1515701) (lf 1515701)) (node (lf 120410684874907) (lf 828750302701420570) (lf 120410684874907) (lf 120410684874907)) (lf 3342673))) (node (node (node (lf 1597603) (lf 819754097556504628) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 954857685445673004) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 119855224062042) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 936857586492899398) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7526974222789667537028) (lf 116557561380948) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129204227498147) (lf 1053941277307781172) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027432139) (lf 6124985642184786214924) (lf 14027432139) (lf 14027432139)) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 8053981191) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840803) (lf 954873078608461896) (lf 3959840803) (lf 3959840803)) (node (lf 118761551708308) (lf 8191075026037589147668) (lf 118761551708308) (lf 118761551708308)) (lf 3162395)) (node (node (lf 8043618171440365453450) (lf 126450683002904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816283967642) (lf 981901273039814740) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610177917086) (lf 8191291202118238208026) (lf 122610177917086) (lf 122610177917086)) (lf 3260783))) (node (node (node (lf 11074183301) (lf 98964099989515) (lf 11074183301) (lf 11074183301)) (node (lf 15369412773) (lf 1053936879261270060) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874311) (lf 1053967665184194660) (lf 57729796874311) (lf 57729796874311)) (node (lf 58830449360938) (lf 130854232637544) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1695889) (lf 9060679766) (lf 1695889) (lf 1695889)) (node (lf 24741830492172) (lf 954863184614424630) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027448523) (lf 7674521151578461880332) (lf 14027448523) (lf 14027448523)) (lf 7986798647)) (node (node (lf 117110136283269) (lf 981879282806915096) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557064724) (lf 981894677446475848) (lf 3557064724) (lf 3557064724)) (node (lf 66526963769431) (lf 6051225692985136201750) (lf 66526963769431) (lf 66526963769431)) (lf 3309863)) (node (node (lf 87971467575436) (lf 1035953265466703896) (lf 87971467575436) (lf 87971467575436)) (node (lf 860289795624386718) (lf 1026937271326900308) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181492323) (lf 909828290805055524) (lf 7181492323) (lf 7181492323)) (lf 109960223064088))) (node (node (node (lf 9740205143286557491204) (lf 100064887242806) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282355879) (lf 918833286473154612) (lf 12282355879) (lf 12282355879)) (node (lf 14027399305) (lf 666607518621007880) (lf 14027399305) (lf 14027399305)) (node (lf 69826572574767) (lf 999917871512141912) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2214731785) (lf 126452897726560) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 1035927977907241014) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 828755799320117260) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227907)) (node (node (lf 100066162565254) (lf 1026920777309929496) (lf 100066162565254) (lf 100066162565254)) (node (lf 135802102669479) (lf 1053952271484534856) (lf 135802102669479) (lf 135802102669479)) (node (lf 103972048137830297584074776) (lf 972878684648833046) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3162439)) (node (node (lf 12819112095) (lf 819740902141902876) (lf 12819112095) (lf 12819112095)) (node (lf 1630403) (lf 125351037239382) (lf 1630403) (lf 1630403)) (node (lf 6778798116) (lf 1071957877524906022) (lf 6778798116) (lf 6778798116)) (lf 9329049624)))) (node (node (node (node (lf 1204357) (lf 85769960259595) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 810742498980167724) (lf 1335331) (lf 1335331)) (node (lf 15369576581) (lf 1053962166686449754) (lf 15369576581) (lf 15369576581)) (node (lf 135805726941351) (lf 101166881767472) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 1026930675532202056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882275464) (lf 981883682330198068) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314768067) (lf 7969885227341442498568) (lf 129207314768067) (lf 129207314768067)) (lf 62129454063665)) (node (node (lf 1812127763) (lf 1053968765970890854) (lf 1812127763) (lf 1812127763)) (node (lf 1369155862660497424) (lf 1035930176930496570) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14295916739) (lf 6051225691885624573972) (lf 14295916739) (lf 14295916739)) (lf 3293455)) (node (node (lf 87421711769747) (lf 116554004594712) (lf 87421711769747) (lf 87421711769747)) (node (lf 32439015923739) (lf 981896877006602316) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410617757850) (lf 6493992588950267789338) (lf 120410617757850) (lf 120410617757850)) (lf 3342681))) (node (node (node (lf 1409359877) (lf 918833289358835764) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 94564443144236) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 126451891093600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 1071965575314260038) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 385041) (lf 116557293224020) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 837769594302578742) (lf 129205167022243) (lf 129205167022243)) (node (lf 114362968260748) (lf 7010429357724455305228) (lf 114362968260748) (lf 114362968260748)) (lf 1859763)) (node (node (lf 46731190542357) (lf 9329164400) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 954873080219074632) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 828753600833699860) (lf 48934106488855) (lf 48934106488855)) (lf 3293467)) (node (node (lf 18143888236557) (lf 8456421400) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705583) (lf 1053958868151484500) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610177917086) (lf 999900283084193824) (lf 122610177917086) (lf 122610177917086)) (lf 3252619))) (node (node (node (lf 188423) (lf 900819990092513334) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 8633895980591412068404) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 1053968764695822438) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207851638955) (lf 936857581124190278) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302663) (lf 9329164374) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 100063611895862) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 828747003226963980) (lf 13893198023) (lf 13893198023)) (lf 66528373178456)) (node (node (lf 954862087049461892) (lf 954862082686615576) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 828761849185206420) (lf 109958679756872) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426882073) (lf 6272613643467817746454) (lf 66526426882073) (lf 66526426882073)) (lf 3260715)) (node (node (lf 2214846491) (lf 126451354222616) (lf 2214846491) (lf 2214846491)) (node (lf 12819243169) (lf 1053958869091172436) (lf 12819243169) (lf 12819243169)) (node (lf 15772459235) (lf 1071957877390688292) (lf 15772459235) (lf 15772459235)) (lf 116557561364504))) (node (node (node (lf 13490069641) (lf 1035930178205564986) (lf 13490069641) (lf 13490069641)) (node (lf 127005875364007) (lf 8043735278220454035508) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 8191029983444245594120) (lf 1663051) (lf 1663051)) (lf 110621361578709332567834702)) (node (node (lf 5436088337) (lf 9060614240) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 100063612108854) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 7969786150348663422988) (lf 114912724066449) (lf 114912724066449)) (lf 3178761)) (node (node (lf 48929945346069) (lf 100064014286872) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322663) (lf 109959619412040) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564360392) (lf 7674737329858134196246) (lf 14564360392) (lf 14564360392)) (lf 3293511)) (node (node (lf 14966579355) (lf 918820093944234012) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 8053850198) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 8191147095726255112234) (lf 1892455) (lf 1892455)) (lf 9060728856))))))
set_option maxRecDepth 524288 in
private def p34462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d943ae4f8383d201841b48f8288a301ac2284f8b88de1422789c1f90b791dce76585bc8edf1ea43b9475385fa01840f48fa10ea63c4a3abcf8b0ead1d4e3a987bf0edd1e2e3ba878a8e6f1f0439b4fed806a10c27f5c3330d693fa60fa80ea9fcf00dc2184ea7809e3a9a7f2c6d30d693f8e2d78f0d8da21baa066c0cd0d3a3c322c3c5870d6909ae030826a8e3b1c740664fe180c20da479a4fdf822a3f7626c80ea9fb7145c74c4fd9822a3f5e26d80ea9fab0c940754fd38d3a13e27e8c7770dfd3f3e39c87789ef73dec10b4fab87e23eaa79acf3501993f3617b8f129f9704547e447858f861e127e4c091060603aa252c09309491c5e02e80cd0e2e1f0437f8075000e3c5279bc11104391dee0668f3702d51c6e06687170e361f043df86ff0ef601cc00484389f87033438b871b0f821efc37f877b1f8610e27e3c37d07ad12a604984a89f8b01a418280ea9f8307a40438fc09f87002403a4f2186d23c827e0c11f06d23d627dfc64b0d693ef636c86b49f7700f40514fb981f2132c7d24fb5898601741f88fb49f6f01747dac45908753ece07c84d10c123e927d8c78d09f13c6e78d80cc8e431c840664faf819a1c5c3e086ff00e93eb602e818102d53eae326848c9f5317147564fa78e061e427d2c45f0df3017437c4f7d83023df27d1c71701993c36786831e8a83150435a4f159e2a09aa7cdc05d1f353e861ce83c69f3f1c0c3b34f9d81ee01e602e80789f3701040384f99830203dc1788f209f2f01747964f958b8a13ea790c05d1e7e1ea43ab82690026001c7904f3f80ba1c1c3998f3e9e6b3cd413747718f721dc2793c72f0e751bd600c80cd1e4e1bd23b0c7a90ec13e4e0928f9180ce080c0b94f8d83d2021c7c64f8f845a0b9a3c0c7750f013e361e381990ee63e2e3d4873e8e331c640664ead819a13ec75687169f133d741084f8780ba03bc04f80731f0b1c0c3874f83823e05a2155c39d05553e0628b85a50b153dfe04482aa9efb017407b81e1042205a47bdc72f0e8d3de63cb87750e291c4e3b087a90e251c7e38f80cc9da30ccc1a9475b8eb63b4418d4f779d16304a7bac6d10b521bb27b9c1fd07ad3dc619a83bd07453dbe19983a29edb144435a4f6b89ba03aa7b4c4e90b751d3e081874e82e3019c100837302e13d9e19983509ecb0ab40668f270eb93d8e3e0875a9ec3089430782709ebf1efc3a94f5d8e8e1c0e3df87029eb706041084f5980be033479b816e9eaf039c1eb4f558eba1d9418e4ec980963b22386c7c30e193c3e787831c9e8f022403082251e8e0ab43a88f538f861d7279acf350ea53cc60308f468e9f023402480b48dfb012402581d88de71d3c3ab86f30dfa1bfc3bf8f309ea31c6c06646f9819a1c5c38d86f30df21bfc3bd8f319e6201d27a7c0cd08761c6c7a6c7bf0ef53d2e033837302ed3d263ab87a90efd3d1e112826a9e8b0fc42a2843e9e8703ac01681729e83047c7994f3f80e200140b44f3d813e0c6c38687658f861d9279dc0931e73135c0754f339e660332397c7bf0e5d3cde3978f358f7e1c6a799c71d1d8605a23b4c6fd0ed13cc6004843a8e571f043954f2f80be010407b81811e5b01c4785c0cd1e161bfa39ec7b90e793c7678e874e9e57079c0b44f298f821d3a39cc7c30e711dde3e087769e4f1f0c38c4f258e86084a78dcf1b0e3d06d604781b49e4704940b847318e621ee43aa4f2182d201c478fc72b1e3b1f0437f47258f861c9278dc2691e331bf43ab4f178baa194278ac757019a1bf438f41b9811e06e2789c22504d106e609681b89e230c6c787c0cd1e1b1d8c785c7c10e2d3c2606a83d69e0f1b1c3754f058d9e1baa781c2571dad3c0604781b89dff1b1c370434f827208ec1a74efd841a172a77dc6c70dd93be619d835c9def03a42de4ef5846200e2779c6d30dd93bc628b858a9ddf04d409986c29ddb0ecc1da8349058517be01980350bdd3bae10d80a903ad3ba636c85591dcf059c2a34ee5861a0b02285c30b0585140628080d70a153b8e2a78ee18a1e14aa76fc01f006a10aa76ec22f045a0eda76dc3b3076e0244116830d05853aa61ff8ea89db3024c26f83ff09513b5e1cb835a994b04940ac4c9f9dae329422b8c9e9daf328c653845b19393b5618e8ed38e9e3b463e087629d9f034c06b85b69d9b139410185b68edb1f043b64ecb81ae039c10e4ca388c21154651444980d61122764c06502160202763c009000a000426284550a7e10e40b58ec58efa3b0e3dc87309d830cf41ad4ebf81ba038c01c4231845e08c43614ebd80d6137c2244ebb89d203aa6a7cd511a3614fc6a74eb983f216da75bc5a70b993ad608581f504393ace085806508f202023d0c7c10f413ac6092815a9d5f136c2844ead8f821e32755c3090d293aa604984df09413a9604983f91d4916e626c806b08d20fdc22545b58b72039c2da4ea189b23a82753c065021e11dc0404ea5896e135c2504ea389b211c42244ea188e2142274fc261049a00e274ec6cd1d3715c43714e99890a162274bc23305813a5624286549d271b0435c81fb03fa0e22748c4850b1d3a3e3108e829d1b04ac09a81d49d171b2c2af86e297a33a2c5e8855117f93a2e2ab856317813a2636686e29d0f147c29080389d0b1b8c35683509d0708cc18582809d03169473fc5170b1139f627884f51749) (ReplayFast.packedGroup 6 0x2e862798ba0a20f143c2a6852ca20b174c2fa5103849e0d6a0b1c127036105760b1801f02b9249e33786ea91a32344493510187fe112a219c0b305d510a62148023086543fe1fc842aa1fb169c2e550fb8a3a14da87cc33d076d43de0d481d8a1b31b1c86c50f584ae0d8a879c56b0dc523e635e85fd00b60fec215435f86760d7a468c8d111f143c615c83b68cab19bc32a50ef8bbe1982876c4970b3124ae0d4859a91a3234449550eb8bc600e2495d0e7125543a62d3858ca1cf1b1c37150e58a5a1aac37150e38d5217ca870c5570dc523462ab88d0a1bf13b42e450dd8a3a166286dc6cb0dc543662a586e2a1af05541b045918a2e164286ac143038d434e2a886e2a1a30ae433150cf8bbe17f2866c2b90761432e19983a6a19308b416150c78116021486050c5872e3b02861c6c50dc5430627984b0a17f175432b50bd8a22163a7b9c30d075a3dca85dc0610efe3d3478c8f51001e09aa85cc08b099e1eca85bc08d020a03aa85aceeb01d602340eb50b387ee11ac224505b8422416c04f50b180aa02da857c70d0ef142b61f8845f215710ec854cfd100e9429e0fc81131fad429602f85451e8a3b140b743c785e60f1a851c5e50cc14286179909f8e3e1dbc1e3509d9fa201ca84dc049016d42660fd812d0361425e06b80d5205a179434950958d32180c3415093813e416c109509182660cf40d8508f83c63e22846c1ed06d205a2845c12703e6072c0d85089836206d409a85989eab0b341118f549e37021c03082fd03d23c6a843c20102e5413634a904d0d253fc62f68ff0a10b160c2db508389b616f2840c035025204ac22884038c2e1874361440188061004361507f9e3a09aa7c1c3691f061cc4134507da00a10aa3b8c7711ff541ee78e82689e933d24136507986760d6a83bc4c70f6541d61b281769f0b3e140505073864e1d3a7f4c0671fd141c62e985f6a0df0bec7a8506d8b060672835c39d05f21cdc7b1906b00260aba835c39d03d20662834c3cf01d5419e18382051fb141961028ebaa0c7056c0b1812906b5418634a86930bca199a82fc5c709ed3fde10080671fed41762ff844aa0b71c343a25059a00a10ba82bc03d037e3e2282ac4e92059414e2728450a0a30bc4302869b0d053aee18a8ebaa09f177c3334f499e9210f2826c5e50c55412e03c8fa709ed41261008fc0a08f3d74109504587ee410e2728448a0831364819503f89b2112281ec5c7042540ee0b58ec3003140e626c8502a06f167c2df503586660e82819c3f7089140c619a83a29dab0bc4302869b1daa09aa817c54502dd3c963d98f249f631ecc7d8502d862a1a52815c14b048a00e2814c1bb02b1409e1fb8450a04b08040bb50238bfe1142810c399033108c61188262a03f3c747e6501d8e0601d280dc3152033139c0754f5585de3d5415650178f1a13da80ac03302e5404e019812f06ba098a808c72b1e55403e3818078a01b1c0c038500b83be06f401f8f889e7b042425e80b88eb70b3c17780891e7a001c3ad500981120b34111875aa00f044c10e500587fa0fec361500383d61eca800c0711e3e3caa7ffc33106a13ff61788fdf81e601141698f3c9f8304940b94fbb8a2214aa1c6c1811e550e161c286bb07193ee61378fb79e9210ea3adc2ef0eb53cf60428f3c9e2b018478a4f3580c23cd27d9c08b1f713eb61788fb28de7018c3794f2f83c23cba155c08905553e562638f949f570bcc18f4fa381163eaa7ccc2fd1f813d860318f609e8b13347a24f87810a3e1a7a3c06b1fbd328e0f08fac8f8707847cc47c1898a3eda3dfc0851f751ef617b8f468f77118c651407580ba01d2038c05d00e101de02e807680e701740394199810e0662134c06104d1028e04280a2855b0224156419b810e066a0cec087033910ee031843a813f021404f44898116122221cc063087110fe031843e887b018c21e426d80c209b2138c06104e109be030826e82df017c0b7416b80be05aa0b6c05f02d905a602f8168890f022c243448b8116122a050c0850141029604280a48f7313cc25742af81120aba246c08b09191bde3df86f68f5b1efc3d6479b8f7e1e6a393c7bf0e4d1ece3e08fa28de31f0437847b18f821eca3c1c7c10f051dd63ba87bc8f5f1dd43d847ab8eea1eaa3cfc7750f3d1e5e3ba87968f531ea43dd47a78f521eba3cec7b90f4d1d363dc879c8e931ee43a446fb8f861d3200cc6fb00311bde37b80188de31bc400c4f8981ee01747c44ffb873a07a417c83c69f9b01847e64f2b823e017c7954ff383be3fca285c0910a153b960488ee49d4701ac7514ea1821e3a827fcc1131d5d128604984a08177023405d40b9811a02e2747c0691d1d128e04984a2894f024c253428180d20a02164c09105910b0604882c08587024416142c581220b1274bc0911d2d0b1e04882c6889701ac225417980ce05e2040c065010102de04680b6816b023405a417380ce05ca0d9c08f036506c604781b0836f023c0db444d80d61132227c06b089d3af61ff8ebc9d67013c7594e8380d23a0a699c1d11a653fde18a8f6a8eb71d6c1564ff5831a084a7c4cf8900e13c8e0338f229fe7021c08e81bd03313fc62f580389fdf04940bac06702e905de03381769a67041410e4ce999d206fc0de8cc299d333a40e08d329f430bcc07e831a8ecb019c0fa81768ebb)) (q (ReplayFast.packedGroup 6 0x120e12782e48903093c1b142a7a0fe01d2152c56d0dc5026e241809b1101065e09f8da481371f1c2418093012220d436b918311de1f24459809b106e24d204dc7c709061b5c3e488b3230623bc41a87c501260234041801d012200bc047904f1236223441081d902aa2164131823f1b4233b46eb8dc9032a065c04d8097054a0a9c240488d91660234047809d0326337a3e4c0dd019e024c0468d13097d1b5e3e388350f920cd4461888d0dae24d48bf91688daf024c04886670ba2179435a86d712512236049808f0a1a14442cf88ee90db0cd41de916890d70b4c67b48698126023c2ce486383be415a37ac3f10de9202e3f285a50fd120160b38d788fa313cc2e447c990ee1f1e3e3886d22e6120c3e487c70fa2202c8c1880511c20234048808f03260cd46d38cdf1ab60b3c1688da91b420e8c1b482831b45202e3e487c709061f44405886305520cd4046802d003a02441d38cf70382056c6a048638f8e037406d8093012223f4411c6650cce179434a480b90161b34869880e8fa31f44411483785521214701482391761fa42b58e8910d91f46046808f03b204e40aa8ed110911f1e43487d1104620dc74e87c6906f023404781d90272055474e8ed10f99208e3e8888d2319201606e80db01b2024c048882307ae418440d83bd0cca383c40c47d1900a20dc8ba88630fa20234047886b0412075a435c5cb0b46024c046808f03b2167409c917110d520de046808f03b2055441b48699a42231c431918310d6064c7c08868918f34844638e890aae22da463c3352306237c1d181931d12155c46348dfa306237c0c988f291bf460c47983bd1f02237a691c5a71b5934862b18e890ac61b8c365886899bb095c2fe48279a5e34940df8cbc8907337424191810f931f244134d1f82820d4a3e4c7c91055344e20a85088f933a743e44ce7811a02441734cd98d9a1b82667c33110f9217619883528fab023404781d88907337424187d510b921f609e83528fab1f5474e887c8907333c2414837906e462c7684ccf87d23672241c3e9005a00741cb815922e6024c0488483100a200c3e38ccf19b20aa440c904f102a336e11f8f6699b31f1c016801d02b2024466c8cdb1a2533663e380dd01b2024c04888412306204466c8d5f19b7059c4074cd982f635c42c285b71ae5333e0498091011e333c827881905523564690817b1b25333e40182cb003a00bc0478263102a08fc68f8d9102f6355a241c02d003a0e5c0ac82cb22e6024c0468091005e023c67182a90906348c6ca8ccf19b205ec3f987cd209e098c3f6823f19b5120e1cb802d003a056467180db01b202341ce83d719cd120624084830de9365616782d1038636541478d909a4702340478cb1059e0b44691828f1a3d45f62ea85f49a570aa4671c09122fa338c0df81c11a55338e8be808d012232e40de8ce2a31b1f7c4318e9d117545c62b29170a31702340479187827207628c1c093011e461a420d18310821f340a187de908304fc09e8840a3071f1c40181411015369628785530a5933764448cdd1b4a20840c988ef10ee024c047859d0b3e23642d1850d0a3a230c3fe86d902ce154c2a34da590ee0cd4046808f072e21640ec813906a5367e2888565028214b26cec08d011e075a66ec08d011e460c410839710b2462c8c2883519ba0f940eb4cdd81260234048808f1b3a08fc48d904f126a0aa466e82d31b4936760468091011e336c6ce82cf1b3d462e1cb8859231308ec7b351878a3a167a8c2c08d01220ba28c1d183230a06ec046802d003a024404783970ffa056442c813d1962347c1688d20a30b06ec046802d003a0244047828f072e1ff40ac8859027a32c469182cf1a41460e41a808d0122460c41a808d01220a3c1735183864e0b928c0c08d012245ea8bfc877077a25128bec08d0122023c66e8d9303863482479c8f3077a21aa856c4cb215945ee19382e6a2df093c1744d318a22169c74c4ce7a2de34c40e08ce6a2f3142425f51778b4e162a8bac8630ac621b28b9c02d01b205e2446c5631d11220606e80db01b2024c048808f110622342de906110fa1674332887b1102169c3378e54a2e31444296516f837a06fc65f516d9e3e05a28b5c055017145a615483a0a2cf08d411b86c2a2cb0224177871ea2c716f40698506a2c30454283515f8c1e10f28aec11f0ef5456e04584cd0f65456617e81f11ea1455e2e085b2a2ab041c16e80b8a2a707f41d681b0a2a304440fb80eaa29f04448a6c1f901d5452e29a857aa2930c0c16d9147845a0b028a2c035224a3a1c0ad5143809a02028a0c6410c7a2dc25b4c6370c7618cc5b4513f8a22162a89ec5d50bed427684e8438a277331c0c28caea273044c0828cc4a153131422c90a9087944de3268f54a26b00f425680a0a26716142434713859e027c3898f7ea2631884140500da01a1c3a897c091061a03aa896c6631db144ae07c8070a253046c08f8cb08ef7017c3bd4f2783ce0664793816aa24f016c01c51258bce448e36d86c2a243035c06a869281570cac05582e68ebb0bbc18d875d1efd447e1778223059a0ab288ec4d30c0610ea88dc69d063d44660fd812d02f1440626f9100a22f0eb47725115813a12d2889c65322230ee415183b0a21f1aa4374510d820e02e2707c2a90cde383a885c3cb06860ec2884c30707ad) (ReplayFast.packedGroup 6 0xb6c14e4b718cde19e45b852718b4e16a45db4951828605044a84c9f9d022f123ddcc9f0f752fe62d68bf8a4df31142d38c32a4db1444463526b82023ec28bbc51122ed438636590e0a4d319bc8d452678cd61ba2932c6cb1531498e19382ea994f329c5bb49918a9e2642930c22d0bf9497e2a890daa4bb050c42e525b9eea301a6a6cab71eea2a4a6a1cd431a9a1b9c6a452598ce23c1292bc23b06ad495633891a8a4a71534608525182860d5a41dc2291075493e12985fca49b094c175489184522242925c63f1a814926119830b0591491e237862882c3049c0b052458ac2158c2a68b4ea487155c4cf524186520baa91fc52d247b1acc1a9523b9d12299291cc5610ac629ca91bc5630aca25ba91ac1f30439380e07d8e0285570bcc155509381e2424a815c2552055404e0929012a3e703ec8f946138d9e184a83fc0fb20fd446e080911aa2b301848ac4ff581ee3fd28b1c4db22c5455e2639156a15303ec854514b88ea452a852c1ef2149425626990949f070bf47c1508189ce42023adc0f30eb53aee0468ebaa37701148dd4d218cde34826c9c1eb1b25457e269915ea28318cc8a05151860e4542793c11f1e4d402e0c3900a9f2b03fc7ca4fab81fa3eaa7d1c4cb1f453d8617d8f609e8b018c7a24f87807a3e1a919c1ff23c948c60ff9164a387010c8e1522f83ea05ca6d0c2011b413f1e0968fc6a20b18c48825131862644c287ac39721e91efe07787bea45b0cf41d84e9786163a5a915c05304c548a61fc84a2a44f183c379522583521672911c1a92443166c36083b6a43f021c04490caa43b13a418780eaa437139485952198d760ec290bc23f05ad48560d491eea4270d0c1c3521182823692907c63d0dc9483636886e88e371c6c0018011213942ae855826ca4171afc3155209830246c2903c0f90de54816360838aa4073c7c0395201867a0eca8ffc2cd1f4147f6271830f0cba1a42379d0ab0de52a0e1128a829c87390c72b864d1c1547ee6978c948fbf1ff43ef85510fc547e636a86cb0da231928fbc5ad1fb547d631f86390c8631428decca716ea19b45bd4ca78ce219bc5b74c9f8c5a327a3ddc62d194e1eec655462da37a18b25b4c6310c7e18f45b94b6596d62da45b24ebb80ca040c75d51f388c6171c27d51f184420bf4134509b8206426a8f7c51d0b3547b60ff8162a3d71b0c80291e98bd200e28f3c3b707ad142e119850aa3cb13848f1c5950b7505c60968170a3c317ac24a8660a25700fc895468f84560a02346c68d01d21a3a8efc2b905c53ab617981010d3e3ab28eec0550169476e2a985590abe2f4a8ecc6c90dc122d68ec88b90aae22d28ecc5630aa223228ebc3310d6947563f3854d0fc1383e3078e0ea3a7073405b51d1897e10aa8b2c59503653dfe7bf876122c9416e0e180f120b5473e0be87faa39b12f428151cb83de47262a2816aa38f12dc75291c5a1f610aa7c4c1e11f11470e0e180f1014108a62298581045147061b487c2a3770b4c0514c9d86ca3cd2309c6710c2516ce39a87ab0b6508a61148c9ca37303e417887b30ef61bfc0028070993b01ac03291bb0f7647048dc8c9ca383116c22e8ca6a37747048dd91b8a38301ac0328c9f195546fe1128f14a37b11748ddc45f08b239ba798c2f71e6146e6035862ca36f06a47f647d39da21f4a731c6ad06a518b6316846308ca398a316ce5d08ce397a114c4530c59089e11482270d6946d62ee85fca3671e143a851b185fa3c82316c0e301a21422314c62d0d6e18a28d7c03d1e5946b6008843ea3571cac0b451a98d8e1ba28d3c4970cc146961109056a3470fc4243515d83ce45728d0c23f0bf142ae00b80072155467e2e985f2a317019c032918aa33b1b4437650afa15e02828cdc1410a6146663f384f50fe9465e07180df0b7946561dc838e994301ac0338065195231fc29f8ca0a3271b3c8c8c6710dd1463e64a818318f5462e697918b18e2019c032918d82f631ea8c5c0671a5e01946434d2f9a5e06040c38d169a5f34bc0be8d6298fb09c4398816e98e731f40bd8c72991706046df4c7580ce019463f8c8b02f631d28bfc1a903a945d60c081871a3145ce035806922df177431550ff8282441a83fc7050efa116421c800900e5418632e865f0c490f1e0f183c6a0af0bc478a46f38de609aa80ec2c91fdb0d0c1d94fc783f605ca7a1c2211c1f0bfc1354e0389ee40743c84dd78092040c0404da989ce112a6d3c6890bca18926d0c3111f8d365606b80d50d2d1cfe25d871387f21282388c11d0382066a155c39d059e0aac0cc800500261c4a155c73f0e7a1d8438882ab000e027a6c9c58503391c4e17787129b23079c08f816e9ae7017c0f7871e9ae3101c3614d5f81a2033c1fc805900712a0e17b82709403073c0b149ef854611fc33449a582e60e3a4b3c47f0ca1252e4b389a51296050450049a5827a050c4d2496792ce27bc09f8a829ab7019c7a1497992f218cc4bb41c9813a07226acc6c90dbd355e31e8efe9a8317542f94d2583ee44ba690c8c70d5e1942689c6c70dbd33de35785f699db075c0ea8051017123f62fe805b21fd23ce24884be91c319bc78b48df8682053c1b048c78b4e1622446c0b305cd2206206841f007120de00f8fec8f93378c6f6864d1bed1f1e36b809a84bb0234048825d05d11b5e046809122dd))) (q (q (ReplayFast.packedGroup 6 0x169454b4e6989c216f2559c62b0c4a09e4349495d956625742ac8a6c956715bc2aa896094f313d42e44a7194f22a7c5598a71090a39a2983d3071546169454c53078b52169c5474a7795362a4453b8aa523ee2aaa963c0e105854ade95389650abe2a42953c5710aae258294eca951d1625b291eca9b15222a945558aa9254e2a9a889c3b3076a02445d64f7792b615645214f41811e02441da4e858ae2155c2b6898698632eb401c8bef834a4cb25a2cbef0abe15cc5a24bef9316156c4d94baf94923e045214bad86920d2c01c4b9d86060b0a328c651172b14748c192150352167c2708eed0b792e4e210922896af121432b4b2b8692178c36149e5890a3482328cb2b0ca2279461c841b084231a45da8b8116ab12149634b318b4a30624f2c9e50842104c20d84271662155c2b68b5096634c945988b5511e24c1c9b192b696ab1214259809503b2064437186ab0b1d2cc659892e51d092d0e2b889be96632eb437149e59eee2792597c05f1e812cae3289113165e2cac20d8b31168616a436885550dd219bc5ab4b4388362d0c2b789b096632cc420d8b550b9216a45f94b5589e613bc5ab4b3188422e7a595c5a70cae1214595929d08361084598855508422e52595c5a7083610842e48b550cde13d437486d116552d562108bb2965f106c2108651165e30c45ce8b5509e62fbc5bbc5a90aaa1722597c41b0b4e2cbc5bb84b50b9a025410481d703b6064409c923d0b152dde27984ef16ed2cbe20d8421175e2cbc27a85c90aaa2e4a889c41b0842194499e935922264d762ab90e6a227439c2b68b429e0b175c33c91131e094d6632b848521ce155c2b68b2aa67b1b1c99e52f78b52483294ec66f0dd21bbc35486ab0772194c2c5927785464bda74ac571136139a62778e6897471b6c13d85dd0c4d2d7693b858a8ca319446238c250842106c5d38b63090a12bc2788c4a8ca31944610841b16a64abc61149a587960d0c4d2465188422d745d18c490cde19445c88c438b5a4832328c66f090a3a549ac865105460ee435783b503223a425d1c42108362e8c94e84851886195477f832f0c860d4425982d1145d4a769578b2c97472e8c5af848526b9310e242865505460ec41dc935896bb3114621841b16ba190c94e8d12a6cb19c431b86a0a6c70d0c8da85dd0db63b6c361808f1d0e09f49b0c62b0c4e4d7e2738448a6bb439c9adceff262711842574eed81ca081477648c7993e2f2a32bc5a721d2231c0c886af0d56195c37682a326254ac628b92b09e1b19bc78653598cde194435486eaa6af0cc48c3528b8126137c960928b01d5461e1aa82d7012a461a9aac3b91ee94d4e35e8626a6a3190c353534f8b5217229a6c4f3013a12c28f5c039069247aa9a5c5a91df94d262d48c10a68f0fe425352ef8d9e19c49774c558b4e464a5b3cc550c7a190c5b34c5598aa19045bb534583224b7a9a1c6cb0dc14d0602880b4a67f169c3764ae9a5ce2ba20e2c20d03894cf6371933b8aae15b45a553398ada1b9299bc23f0bed4a962d392a4a66b0a2c31453338db617a436153318b5a169c5ff532f8a160ec2996c3b707660c3416152658dc61b1c932532b8d66231a994c6c70d962fd2993c6c90d96303a992c1391cc54c8e35f83b0a643178c12385fc9cc7398c3714bad8d8e1b245d6531f8bc6092c2fe531d84ea17a411c4a51a1ce3a1411f8a50a63703f48d253198a9614da98bc557177d2f665ec92f514792ef65de8bcca62b3a045e1531387720ed2988d0e70ae226825dec55717794c3e28b8bc2a61b143c5f9530b8f521dfa8ebc5d523ae288a984c47f24d94c1e61786c90dc54c1633c93038d9e1ba2980c5611f754bfe2d68bf6a5bb09ec96e52fd847e3a1297dc551180143960a090e4a5f3169460452f783220ed297ac23f22f925c609f8970a5e71aec35f8624a5e3151466452ef8b521ba2875c5fd084a43aa152c6c705494b3e967848f0352488c2cd86c107660c3425d84250586075c94580291a494bb636d838aa5d708ec2fe52e98aa2159c5a252d38db64b4a945c0a92515494611f9250a0e308fc8384fe586623f92973c23f1ffd35c62028d70a5cb08ec8da52e38bae19e432852e189c603aa96fc34307960eca96ec6db24254b6e04e82d6a5b3027425952d780a602da96ac85d15d935663198d58a5a709ec31552d184760d4269dc2a121360baa694cd291a7606fc66652cf8a4a06bc2cd52cd847617e2965d23d0a5d4b26287852ea58f13bc25752c58ac6439a961c5a90b954b061ff84df09454afe36083b2a57b094c17152bb86624ae628b86b4a56f2b9c7448c38816302c417352b58c521b72959c1590a6d4ac62d68588a55f190c77f52ad8da216b43764a6592e23a7453252ab841a173a954c09307f200e2953c66f0b5a46a2952c5a917d54a8e2c08536a54318f431f8b78a53f0e541c2529d8ada156c5fd48a38452228a94dc19121954a662b186e4a52f15442b18bf6a52b04e429650f38d8e43ca949c4ff01d54a46059924ca50f00ac9434bbb8aae2eea947c6cb18114a363598350a517057c0ec52898342075a943c0e30951498611b9260a50b18dc77f5283865e49da940c5630ace2d7293fc55117f549f63388f06a4f7044c284527989c61a4a93bc191076517ce2e986310be549d619783b2a49b0c9c9265273853e) (ReplayFast.packedGroup 6 0x2fc256dc6d109652b36337895c951f08fc8c34a7f8b4e16a44d84a7788fe42fa448c1a91256167c4488e6894eb124c5d64a69a51a162a4aec5d50ca5242e27085b689fb13f494948fd80d6406247cc23f06a122ee0a0885c91730cc428b8fbc91531004228404783aa075c028815e8033006402348a79cd2167a00cc01903520cf49b346f781ce140a33ec13102e9194607385068033006419e8f028bb7169c2ecc191227d15e6930856d80aa07622b3c5170b4a3ba22b0c3b924b114be2d68b908a2b11fc25845138cde1b4c37444b38cde1ba21b6c4e10945011e00c81a90af2011c9b3841f081a1b041a4834b1d7e128c2cf4047803215e4023413b8b464892023c65103522be447e88f90b3d006600c80471542194453f925f151d011e3288019008e2a2c2bc8a7b1552144455a93251d31011e2bc80190ca2011c09d836d0ac619442bc80191f760db653a8b57151904ee54392c5156d011e3288a8124be2a4200cc5790032011c6118651179204ec2a68bf282774c342954047808e04ec1b68511096615345cb848524da3062259cba5189a4cc474c436da4a6311209dcfbb008f19445e98bdf1716121498a40198032011c85a813a844f3a242974145845a2e7209dc651008e4c445e540978ad64392023c651178e497c5f440198af2025c09d84b3028a144c28a85111d22021c0dd83990ac215ac2a88f27008e242c57783310d9a0db41a8801906a5011e748808703760e643638adb06620db41a8835300c2006611380470031158674490e715dd145656682a51d11144e1a181450a2247ec5d390e7054b15445c84145988e49fc873413b828a04ec32882a50a26121432b8ad916563a22289cad5262e3a22152c1450276194415284850cae327a152c34317c21b1c2d386ed07720ecc0c88f81177d051609d8651028a2e3211ec5571705051645488a71712169c9828b87083e103453491b4827719445c2813b17a9006674c86b51d2207ac2ec811d003104ee3288bcf090a22ec45c92e3179a46d420f840d047630c476e8191251a3a4204bc0970ca229dc5aa8a8b1f762a8204bcee30af21944152813b0ace15b45ac8ae5186623a44768a49173e30e42b084ef066214ac29884b50b9212bc35785130a2a051404b84cd0b560d4411e82d10dee194c33e8f508adb48e42b69301170234c45bc456d97622ed456786570da6169c19885870c961ba22b3c5631d1212cc297d0e715cd12ce2b18fba8277194415281bb0732159c5768ba5189a241c4818ac3184631148f583310da63a6435a8485096614bc0f585db0bb2010c09d801983321cf400c456796c615b42b3928112ba2cb45a9848506624b8c1a892e516b515b67448fbb15c50a9659b856d17962cd41528bc88adb476490c856d16522d0290cd2191d122b545ab8ad8a4332ca45c64b37970a2f4c5698bd5166e2f1c5e784850d9a4d6c3714ee38af22d5477151eb974a2b0c6118e9118893b8e32891eb068648647718b93265949860ea81d9020a02e2771c19124722d647718bf2a47345dc85e8bb5090a31a290cc651174a2b0c6118c4523f74da474851eb97922f4c8eccbdf1716121432b8be6a2f319bc3504b93804200dc2154b5596aa19445c98b63216b158c776c6e30d5614aa5aac6510af23bb485a8b8d17962d045ea8b5517c1448e24284aea16b42d4594d0e70ada2ca459a8b57167542d65c28b37178e2f3c873848526253bb677f8b4126722f52746c5dd22452d8e5b18c250ace3eea5c9c8ff21cd2cae2b889ae95f31afc2f1932c9587308c2888bd28a5f14bc5e94a7794ee29cc5548561151529de53b92390ada29aa53bca6f0ace2a024aecad30ace2b0a47bcf751de62b7a447c60f20ad15e62bc8651111e06a444885bd084a123c2cf852501c6037420880390d824d8a448c0d91dd9223e96792249077023404980cf01ba45e22bcc6510af2109441d802702bd20ee2088425112229dc04780d901b6037485a45798ca2105c47f8579084a10443ea888f1d1a25741ee883b247922461f181cb02be009c889488fa3b2109420b84110faa3a3444783e907c6486457c488f882210943ea8e8d23b2105c32881d5111e069459583dd07621aec35f8bad23d6224411488f7112a43fc3eb4b2b83aa446432884170af210942088af911fe1adc2fe87d5084a105c20881db097a375c8fd8247186201ac3dd87d695f319443ea8b2b18622e4c01380d101c64a1c8b985270a122be425f918b039a0f8c1da4b2b8066149c595523d975a0ec28f5cb2b23d63afc034806b01c21a4c3174af98dba2cac61888a30fea1f5c95787fe91ff23fc9228e85135a476c5e148ff95f24ba447f51d9884a10441a1910b14e23a369308b93a58e30c257ccbb917a6156c59b4a77884a104461880330822091c8754a71811e00bc9964a69848e30c24aec5b5247a4c1c72648ff96c2153c5ff48f7920a23fc47b863723b1228636386cd0d922be244ed2df0796068444cc1730709223e74685268ca32574213841b08261084328833d02aa1f541b0824d186208a444788a1113a22642428e811129211e424884718611946328895d8a3a48540d4859f09c22e4a328c6510836104c21084a70a0216d453b930712ba29c42e484f309ea29a29b4c19126cf4cb49b1d261076d4d662d285c8a67b175c3368652a64b)) (q (ReplayFast.packedGroup 6 0x25543174a27934a089c1a1833d14c9269611383430d8222444d28a29148629242d285171dd2256a4d2c227067a0d0c2ea86c111224cdc5318a9717062a8232bca3f144e288a2c3cc3f220a3122113c2270b0e195c5ca8c1f17f6311c2d688f88b0f26941138587147e3a2c4ac458797d2161a515c6bd0a3e4d82513ce890abe25622f3c5e723d126962c382271172293a47cc517255a0ee45ae46578cae04ec11388f88caf04ec2c3822714a1161e4d28587256e195a512d3330071059628b85ad0a8e1bb40b29194934b2b0c4d24a2183520eca4d2c587044e195c47ccbcf1772157c4d146578cae439c2c346af8abe275232bc227188e195c2c386af256e17540aa8361047617da357c6570b0e089c97d8bd48caf161c11390db1801161e1138aa9044e04ec0aa8361120a2d8c5388ab6844f1abc11385870cae155c47c8a210b4e26945204a2191f21abc32b8557182525562b8855712a92696363823f0dda0ee41d9835103221acc2c548f98d5e195c2b885570b0e2fa44aa489d9d12289232bc6af21ce161c35792fd21b62912317d0db1d1228822c3c6af0b0e1abc47c862f21b62a4a317c2270d5e23e432b85a724d22d8c3178a611d3a25b232bc22711f2195c96f81911f022a6232bc8f914ca1aba317d10b0a1622722c3c8f9254d089e3578b630b0e2e543178af9044e442c96f850b0342269436d86c70dbe18cc31e8c2a8c5f161c5ca86af15f223e43578587172a18bc5258bf50d961b7c973863315ce28ac617462fa60e2a8c54e9269153d161e35786570b0e2a3c87345878d5e195c47c8b6303524b7c1d9932d076e008401485870c5e155c2b18a3525ce2b42317c62f03524b7c7448d130c7a289a317c50b05460f3c1e683b911221af435c862e8b0f06a41518586951f155c2b18bb6946b155c2b18a348c5f08fc0d486c7151e1bb435885a30b5217d4375859d0c6618f4335928b0c5e302a47bd0e117e9161e1dc8efb0b46161c6a648b9847e0d4435885f68d5f2d542c188f90d5e4b7c0c888b90b4e23dc5d7858b047e33da47bcf81152d22e67c08c188d5f2d5447c8b890d5e06441d988b90772169c47b46af8b061abc5a9823f1486145c5a046af8d5e17545c88c1096a7160c7ff8b9c917323e45aa8b89076e0a8c5a985d5171a08fc51488b914852d4e52a8b5315f52e365c48f7f1ffe28a25c4ca63152e2e0e2d285171dd225ba5aac13b11f22e545248f27186523e6561813b0cae4b1447c4af98aae3a52561c1551dc52ade12a824514ae3a1c29b840b0b01295e1228255007128f636d827b0bce110c31548f98276195c5e690e68caf04ec47c8a3d0cae442c2858b63113b0e5444e465794ae158c32b4a5794ae2bf49738ab6947b23e409d8d312532158c51e8511072e4a541ae4a3d8c7a30da47cc13b003228f45f088f9151a2f64973863315b22f74515c3cb0db60e545c148f99d3226bc56c85710d9a1b7c31e8be48caf48ec7448be91455161e53b859c8277006409d8c5d18762f5c62b85870d820cbc1a18af30da623e461385110cae3efc57c48f995e6315c49585a30c97144c62c45878276006462e8c3b17ae315c47c8c270cae2be43258587180d23e60d483b30772496a09dcb8d0276293c55488f9047e0d0c7ff8aec91f32d8c09d8b8d155231142ea8c4d11f22b0c7f28f0515da30fc88592df0db6142c0d089a491f3293c11f81a925be0ecc76e8aec82772e345c4813b14b6287c52a85d511f21b041a18a29112229242888fe491f3296c47c8a490b4e176c96f83b31f7a28a247cca5b03524b7c5148891148614342d48b5482772e245c6813b06860cbc3608ed711f22ad453185d50da622447b68aa09daf0cbc47c8abc82772e245c6813b1dc23b5c61985a722ee064496f83b315f63ef61dc8ef29daf3b8476b8be925be06448bb8aa09daf3b845f48a631542169c7de413b83524b7c1d983b707720a8c7bf813b156a2bec11f8ed6827706a41db82a307660ee480c8a8f217e1ab423f813b0dd940660d483b307723dd454b4fbd8a262ae27bfcabd16a62c0a793d13d047e2a82770cabd1872367c4f54c318d8222425c6cb89171a4314624833d1db606446988c23188a2414538924b217a2d84242824504aa2e942048c309d330cf45b18e98971b2e246988ee1067a2e3486285db1db52e365c48d31067a3b8c4e4813917193b8661c833d1dc23b8e1cb835c9dc304e48b889ea9d23169c4e44b8997a628ec7488a8b25ce2b5c5c492de9dbb0ee476bc1a90da60cc48c386ed0546168c9104e9197a62f9c19e8b631a622f247488ad71d33442c1c8850b11393a462d38bdf0a262f8a734c6d3267d34c619e81a91db63b5a56ece8921b62b7264fcf7909ed2fc61778f7e97232d042ea8f8118652d065a08b9097132e245e14bef9d1229725f4c23f22792e260c881a917112f3e2b5855113652f362b89242973b2b7c5c8cf8115c92e36883917117e52e267c08bc8970f0ee49564b8386864cbc9094b6380662fba5adc6d125752d5e05781da96ab1b4c77986b5077249d25a9c23f26ad2d061988fbc966f08fc8824b358b461bb2596c54d1dc1161e3688f751f02161c1dc92828d571aac2c545cf89e6173a595c5590b912be62d3910f15f12ca62b2919a95f3169c37791770ca60ee493b4aef82820d5a571c5a70b52) (q (ReplayFast.packedGroup 6 0x3442070c0e1072a44928a2c4f3115d44963f386c500d601a44a088c90dba499c31440e191ae1f9c07180e101be019c49c85bd128223246bc87fb02ce21d436d89250d2a19c472a48c9928216a446b47e78fce232288dcdeb0a8a37ca646c17d02f63232887c06900ce241635f86b707151f9e48286cb0fce157c3718904a18b15147f250bf92ba08ec15182e2a16b01ac03480670db6372c35f838ea143434415c9322916b22d445f854d1209407618791672039427617a911a9ffb05ec7fe4ebb840a3aea843c0f3237541fe092922ea0d300dc8a24f3380be3cca80cc1e321413ede3078fb71c1d3ff60f08be49fcb060483f84591d86328c00a800521393efe043915c9deb013477a4fbd86560c8c0754f7f84a646d27bbc04b01013db699088809e7b044c7b545118a223c9e09f852c9dd30c248a74cdd8bba3372773c347068a1b6c8b988809dc7351c64a817d1aed3b8605392409dbb039407386929daf386c6ec8d051ffa37c2654ce771cc2117c6544e9d8d721aec09b4e998bba3a5636d827b26c13a1608180b8855703cc1554e478bfa17842154c79830e05ec63c4e2f8d7e1adc1c4423984e608e244bc55f0ae6225a6fec7390e0137ee06c85bc946b1b1c51a4dd18c3e1b0a5d7cbaf0a55372e36d862a9b9314742908f009a9b04ac0ec4d3183e63c02697c05902bd343e1a38f00971300e40d2911284c309845c44c3183b6075c0a58c3099ff0cec8924cf985520b5267bcddd1a120b447054cef9eee293a648cd2f190e46346384c47886e3062618c08f007130ae0478091076d21ae6fd886b1b91307e7038e1b059e3412609c205076530166028dfd19fe0b446e84c0b9c560b3c6874c05980a0b341698cf8980b33bc1678dca94c3069c5304c038b7a16725fdc3030612198a5fac30305811bde06986f697df0cf41ae4beb83fa3c025f4c2a921952f9608d816a96972d2c50f4be18c9a0ab25ecc40509412f361c59087070d2f1e9988bf30b52308a5e2cf67162528d68fc8a34934b0be41ce89a4977f067c0ea81f5026d2d065a08a5a977715148ae4bb7a60e2aaa5cec525034e2e741b6859e975f089c9864b9d8b32166c25181a71d7d2e560d1859a972335dc64a8e1b1be21f0c6de4b899d3e2ba45c44b8d8db62b0c3614b8982960d725c1c03f00e52d8e1fb8ae8968b3a145a24b5d87162d5609886c296a7386c6ec82cd1c0d2d2e53382a915692d0663482a9164d2cee4868e4695fb115c2328c9095f3052c01c4ae9867e0d0401c48a191421b8a561c34515852b5602a8f3c95870d1c01c4ab789b6140a552c06123712a069388a80953f16945e24a9d834e167a486ce4b0dce38ba478c90d11e2169446d4a999d0e00e40a68536951f02cc25f4a878d820e1a540cbb90b5a2f1a53fca7f138216b44d949bf939616944df471b80c61c6a53ac12902561b0a3f8c6c70fe129c61a3838694df177c9274a65814e075a530c5250b35297e3708eff264d292e7b187428057177c15c86630cce024c5258a5f0572177c333866309c626a401586bb012610944468495175a45cc7554a5f857229762ef86670cc629462718712949b0f348344a4b935206a491083b5148f465c83249b983420ed2015c093076e0ec40d081a9079a03ac01584a107c222324d4c0a706560b9a4c8c4e508f915a62b489a88aa72f8c4f38553182915a62b48991137115a62b48553169526a65df89a90aba2cea522c6d9108d289e21181a9144d290636386cd160128e60d4859e946b1b3c6064a2f94a608fc5574a278d82460c53a859e94470fdc22649dd853e450c14c46358c6a31820b2c6d102c9211e2d6884692cb228436f49318db6189a47cca5706b5227637188918d8e1b2c60b48478a2e3b9a415c1a9008d20a652c823f1571195e32b8aa08fe31b443698ade8caf48444e442278a224c3a09dc55f17ed0066113813b0032195c61d8bf70abe273232bc227003204ec61d90db17ed04ee11380190276315c32b85571805195e09d82270032300c00c82270276436c62b462f8aae195a09dc62f172a04ec113801921c22fac60485a724d2301232bc571136918be09d8227003218bc873864b98123a2c4ee462fa52e2eea09dc019044e317409d86c106862bcc4488c270b4e192a09dc2270032317409d8b95184e169c47c8c06844f18bc113833d0cae2a94526834315d1195e317822706960d2436087f1113a195c2a5853702a6211c5f488291056256401c8573081628ba423c7f1044e1b0432b854b0a6e054c44e862f067a0d244b288470ae6102c5374657926222742ea862f044e0d0c99b86569263089c19e862f113a0d0c5f7489d8c5e089c19e8aa917d2293a3f8c7f1027618bc113834314822fa451b8a23148e1b3428891d68fe304ec2ea862f044e0d0c19e832f14ba2a043668a411eda2a6a317c22706960d24360862f146a22742a5853702a624c499d857108161fc43f98bac926324d449889e3007215bc2058b78913b089c3178a2714720d0c1978351047e227251cca270c5e22e452a4a278c5e089c19e8a27156928d6317822706860cf409d8a350ac62a1c56a92e7147128d61138343027618bc51a4a419862089a51ace8921ce2bf2513c3431d12297a4d2c11d1f1918be51389a50baa089c1a1862e944f089c19e89a5144e4a9c873462fa66e) (ReplayFast.packedGroup 6 0x482a456c92311f6247c49688e513ca22b29c0cd5b07154dfe1a18c2aa6fb024c0488666a1f306fc1094dfb81ba37ea7e7c091011e43e2497cf451f9e364a417c82f125e0aa444148e1897e11fc470537b807206bc8894a278352289c0eb83e307654de60488093209d4dde15c91df26eb0ba408380b6a6e718dc3515371862a198a9b7c9d309e626729b6c10b22854dae11d82a09d73165475c426d844209b29b4c7770f314d9e0d492de9fa33f44464536382020c6a9adc56b12c14d5e15c910a93ab11f44ea9355897a42c299dc14314f542be07a88c9095a42ba99cc1ed17c94cbe2568e02a64b0ef47794b3d8ad6264c31e898c96732ce431e8b3c93b318dc4ec531792de08fc4ed53158ac615ac4e75313940a05044f9531197c618c45ed4a7f942a18c450c49d58212040c23e49bf94fe26fc4ea40cd820203321c7c6db071d4c3e36983bd0dd54c362f28662a61737d46bd83691c694c160f98f369bfb0c646fe530194ea00e297ec387071608045ae8172a3db167c8f68598a5f70ad41db4ee989d23ba2974c49724494b9627484e12145304e0ff8c12a59f00f46884de785f60bdc1778de6a3b303e434f91d8842b171410a52c780ba03e4177871ca58b00dc0178029004248f295dcf9f1f353a160248e8487430ef419a83a09b2f19bc3294cdfa576365c66f52bf824e04ac2cd52bb8386337a957d25913d54ab617e826e950f1ae454352a78c1246e27dcc60905fa3ee294cc65d0585489e2699226a52f03bc03a529383c603fc390528d861e0b22945c4d9089d4a1e1ca827b053133962d386ab0dd1337e67281bd19bd365e0e08d96a507246c41a823f10b14a060208072a4ff0c54349518fa31e06340c08d76a4ef00c42165275807a027a938c11f02d549a608f819a85771a2c15d8662a4b7459c160525389c21654389524b83fa0eb4844524189c21c4a91dc1e1030223c268ec1811a3948e616782ef063548868b38ee49f3f3e7c18d521988d24102909c3f1099610ea903c03d00e547ee26b922895b72df456d8b8098f302744ad4c6f840605da42ac85518f231ba066c2f501991d7611182cd0eb9402665d8cb5201232e27bdc1e11ef547e60f091eb1ef73dec0b451eb82f632f28f4c08905de0b3478851d985de0c7a81ec0ff207932960258ca4a3af012c0af51cf82ee05d4069801f010146ee26f83ff08a146e685d843b235300448cdc0171e29417e22a905ea32f4c2c341468789aa1a1a8cacdd7052d463624b859e9fcf016c7f38262a30f016c13144078d7a166c2cf840706d944b627084a0946f055487d4953946e25642b18952a24b28ec527856512b528de2b8856b146d1e8e2d7819b0e721e8a86cc66f2352144c57650bf8216087283cc27b0db61794313502f87a60fb2814c32723bd3f5e12b8fae9413127c2cc43c383e20f0c79c4949942225247458a089fa70e4477c4faf872241e279cc101098e3c426fec5d5217e17d26e1c05b2551362e17892069acf0af415880189a9f07cc04781131e71346e0f981b09a2b04047e94d1180ba3eba650c03f023a06f407b819b1bfa01ca63ac1ef0a7a2f924a0c10f00ca08147eb48eb87fe3b6489685e508a1236e048830b01d5232626583f1087123162349044916b04740ef819a846f0b1416082370cc122162e181e51fe921e60f3816a90e307bc8174855830e060468a48478bbe198a421c41522d520366f883691c61201607c807482cb0c9c14d40e181c2059487087e68f97179486841658f96038486c88da81c3235c42a87fb01c2059c3e5854b01c6037c2de87e7128222d44068d1081c305943fd80e301be16f407087e700ce232443a880510860e546bc484380ca05f41ca8c96900b210c0348067100a0f6c423838e9087019c63a88431a6e060468d484382fa061c6b341658f96009c00d87fb02be056409c854b01c6037c2de80e10fce250442a880d10ea210c03492150686059447548478686210e7688884901b1b447ba83bd110a485442388ea900b019c406880510e920364a0806900ce4d541c247cb901a1f2c87391250f971f9c3e5887911ad1f2e40687cb01c6037c2de88d70fce01ac03385a91942362c8e78d4e8f971f2c406c8db101a250486d88da901b1f9c2ac87fe8fa706a495f47cb804e006c0af87e70f96235c43890e68f971f2c46287d301c6037c2de87e700ce20343fd85591b16059c1ca8874901b01ac0338d791c9a14fc71d47d3a6ba1f9a3e5c7e701c6037c2de8027003614742cd918d101a32843e988550aae05640338d8b0396210c3e547d3994214742cd87e700ce1f4c814881d230e072c6c587fb108706046e147d39942155c28e859b00ce362c09c80270036056449581cb1b8606043e9480d8a3a04e4421880d2053009c00d9028a31b038c06f85bd0fce04e4013801b0b52210c814851d0b522036768880ca30f1f9c43cc5590ff52036406892b10f145ce08d851b0a8d322e6bc8c8b192d3ede26982211f6d457623f8660a24b44943f351458cba128a861c1931f0103863f380e1218644962ab88718ae21f82430c87109e62182478c0f704223d7403948bfa28a24e245ac7e71192038c06f85bd11ae22d445f802700361fec0af857d02823542462c7e711e216a42d388c49a231fec3f380df01a2019c013801b103a056410e820d027a))))) (q (q (q (ReplayFast.packedGroup 6 0x79441c483f89be01ac34d860505e244bc65c8f310eb21dd43418649096e4b02203c293197905c60648cc507de3304203883d02e232fa41ec1f103d220e666485951961101e1ff84df0d363aa425484ab0c9213e482887a90f2905c666283ef19820ffc03586050192077401282f102e232c40f381eb195e33242c991bb02e605dc00f8365171a09bc2f28759080e1e5c2558d1482e3165466481ef195e05c465e42a78006003c153482f8116130c38b482d8986209e75e8cc2904b07e427285bc8f6307b47e38cae8ed732bc89d8f2087df4274301845705ea1a7408084c50ece1d8c3b58f4d0f621e5c88e843d212a1a1468a84fb07de0fc42d486490956330c1b68cc8903732ec17a810108b2489c65b881b10430a1465e481b9976332c30184590d3a13140808cb5008201d485487070e121e9c3cb864521c213ea40cc4d3199a425c832481783ba05da40ad1191961204e7078cc09023009434c869b198a32ec1838f46901f029c0ed480b86b63be402b815a9013337c41348078d1e0a82401cdbd190e06146b1480181ee3d6a3fbc7f705a20b3466947f799a20b3c6b547f392a644923f6c97912f91fa636b89ae82db078429f816c8fcb13142e3845509f51f8e08d8f328fbf0bfc38b47db81f6118c27d8fa700e51f667bc84f88f9b005421c475b876e07f41d846d792a225c44fa45bb8476477a1dfc5bb180603aa1c8c13303610d3e0878f7684bb05543ea408384f60a7a012c083011a023c1c886d70fb64de4012875b04ba2114428884f077e18dc0e9884d10061774671924f0552209212ec0250fb60e44041825d077e1fa44738637236a239212ec7db04ba1d6c1cc937907220d3c041475b804a0e443ad8fcf0fb221ea3adc0250fb64de436b839101ba036c046808f108a20e44279183077e45fc42088030eb6338c32686931a5100961c8802d003a160c01287cd1b3a0562012c0250fb6020c7e788830c6e337443f40258b0600943ef87cd8722023404781d30fb64de436b88010f991f7e1c8802507321f6c9bc808304ba0d3e3ef863719ba023404781d3102e247c695882c804b1b5c1c88025011a00c400e802f0fc60d3c4288c3110350d3e3f187db0dae0e440418025011a00c4016801d005e190c3f2834e8fd3095c3ed47e58fca106c41e47e582aa106c40347e38fb600b400e81bb104205623edc0dd01b6036406787db0fc61f1c1cb833b0db609ec9c047d9877e1f623f1c6d70106214431e884a8fbf023404781d3103620bc67147db81061f6c48a863712211f6e44480828fb33f4c3e347cd908a200c41f884f090a024c046808f19d21d6c6cc81c319c11d6e049808d011e33a469346d78722020c36b875b069a0074016815f011a023c0e988411cc51d6e041875b0c861b5c3ef87cd23064de43f28e630fd204f43f987d9082e1f8c3ed880b1fb51fa69bc88071032105c4048813090a3a0440747e590221f9409e8e628fbf1b5c041875b0c7a0e443f68e63011a023c09c813d03a6205236bc0830fd21b5c3ef47e981061d6c321863d0fd21fb42af88ce8fd3106c44b87d88f9b0e446ce475b81061fdc3f483910eb60234047813903a61f323adce6301050e461c880830fee3a2c46a439187221d6c4008c03010618f432188490fda227c43b8415117921de04b80829093105c3ec889b084221dc44948018106214431e86431096105c41e47e98abe23523e6c7f7027a206a3adc20901061f343ad863d0fda23d445b88aa8eb71f3404187f7120215c4873875a8f9b1f34046924c8f9b300c04180d9019e08741c882090f9a20043f48e8b1195200642487f70fca1f6c2798eb71001212600e808f0ae2398c09c92608f9b21243e68851107e22de2b885ce90ef15ac7dd43918f8e3f4c06c80cf043a055441081390722300c041802d07c6226413d8877111318cc31e892290ef1fb447188f522e222f2410cfd70f8d1f1614188988eb7020c49f863d12391b5e2af856b116d020e0418c0311dd0efe8c18025011a00c4016801d005e0d3e0ad8c3102bd020e8c08ceb1042020c2c1890901ba03640478d9d069e3d041ed89450b76348a1a7c9090ffa33ac410834f10b2222419987d502720d5444489090ffa33ac4108083069e216441a928326f22fa449a434f9f9e0d3a041cceb10421ff4484887701061b5c1a7c09b1fa604e40aa91711185020e67588211b3a21dc444890901ba033c04980910eb6020c18c8327106a0aa467c9283125a24f44598507090a13cc708408399d6208443b888910b20ccc046809101060b941a787d481071d6c06c820910b2160c06e85bb10ee222441a82a90666065448487fd0f8a024c0468083012225142d391690b9a172c7098cfb1bfe0efc07a84ad09861a7c2b78fb08eb733ac06c88770b06242406e808d003a00bc49a9379128a16ec2d38d3719ce1d6c941826319e134de444801d012200bc1ef83272506098c6e6839d1bc11d6e49a9379003a02440178ce72506098c6e6875b1ba521de484802500620074047937f222621dc1dc8e69128933ae2c187fd1212037406c80cf011a00b400e808f0376083410e89450b76169c6758d9b0382064c69b88891f9e0562601c0dd01b2024c0478c029a7b0b441678d3c8f8f3f3c3e353838bae19b4905c2a90ca51bd626586f4925b105c41d48fb8d76) (ReplayFast.packedGroup 6 0xc0402f81dd1e5a03e4797cefb19753c761e38cca907f374c1028cc909aa07f4658808701ce31b407b80df107d0f1e77d83c68e370e3465843c79e3a333463680f7197e077407380e519763c841b28f3f0ede1da41e38fa107320b2c74b86950d2632e43108649073a33048048cb10e3607fc6644f2198da32fc17980f7104232d402092bb05960b3465c82331d1e3a0c1618cc10bfe19748568cc29e3b31b407b8cbf1df632ec34d8fab0ece20843818f9b19693bee1448cbc8e3703dc0ee845f0a8a134438d82f3050632ea731c2891976367634d831e9777021c0ee8e631f2d20fe5dd883f1981037e07380d301be31b405f82fb06020bd465c8cbf1976349410081fd040a32cc6579129199206041418cb5008201c437f872b1946472c29e8d299ac6330241fcfbf0a7a358a340c06b004a03ac89782ed06220c1c65c8cb7197602241128d9d04d603e482b87590d021dd42329051198a193441f8cc28b570bfc26084e509b2137c3428cc9198a330c23280fb105e16ac27d492381f63442465c233197208ac65a802f0052248c310831d11963302491c233197208ac65a8037005e00a476a8cc10a8a33242749065040a34a47898923022d3ba63108ed589ce114275bc2fb199a0bbc65d831d1a511a3e22f80cb017e0bb4034802507e23adc2ff8e8305021a3c65c8033196a0bbc0208cbb00ea1bfc3bb84391da632bc2a28d2920ca3322769c20102f13ade05f90ad1cc701046014e1388be18248554e1182223fa26ffc28b113632ea6f0c28b07d9374e1468cbc913f3acc663804f1996042c0408ea708da331444f8cc09b9b114c2274d9d804a18243028cc12036333263ec30b197202241828cbb0626333402f82ed01d2039408084c90d3a1c8438c87750e721a0c342864d0dce330c66485bf0b0616546589129073a0672138c1ed00be0da463e8f511eb23d7c009827098fb00340078c7c9b33022411290569b2309c43988d909ad71a749354d5b99f6085a488ccaf06fa32fa18ec0890c4233040318ccb01da035c06980d5019e0c74636810f021625c46628cb31976131434f82ef059a2444787431d8c42330466585ff01da035c020845f00ea42b437f870719863d8c6ad876919760bbc166911f063a192434f83f9198a12dc2514d5b822a33146ad84c5099233043108ccc9ab704446598115198a03b406b80d3008217fc0448d5b198242a46b582f905f632fc66686190c3e366465785451b3716f46644d9986fa05e45aac12f16a935ae02e8f2f0f6632bc0ef81e3196232fc1be91189ab704446598115198a035c0208ccb08ca230c2ff86ff0e123ca43cb8d5b196e18846668ccb0d3247cc6b1d0b3198d356e11182f704d534de78e80749a5304546628d3701da04346368111196634a465b808901ae03546b18cc11ab60a0479782f9197e0de41bf88a89ac70444659810d18da06040f0808900ba045466280ed08b23f942a2928119921bfc38187b312820bec65f90551999356e01b80d708a134de26184c51a57330c8dd8cc09a5306040f08d27a362348e65e8d1587b232fa67dc181119d33e617782cd257533c62a288ce99d71ddc1b88e8f1d0633042ff843d19d3117c6654ce3898e3ea266fc45301da331489c810f08de32cc6368cc719bb063403c4cd389923312668c205190f197481b4c3187b232f2601ccbd050a32d24fac649059125e62038cb492e3019408680ea92a70e640dd81b092a3078c17987b29283022417c8f50927f0bc417b8cbb1f9632e2491c4dd0b79247e89c8825898a131c6608825199124768029126922b32f41ba8cae922307740f081df195e32c4480c12d02e523d622b8cca91cf10ec472c609199520560f781eb102a32ba471c10b227231b444b80411185235602090ac919f05e465748cba0ca4bc23d7c4d10f5e33221f2c3e51979230e07d8074913f0094085889700ca131403188c30022005c1f88cc31196227c27188cf0c1232dc18980eb03ba07e40fb8cc9197e170475688bc919f042c44b8065098a10f429f853b195e33240fa8fc71ab63ba48328cb1062632ec65f81e9196e040482b48c39186232e66683ef1179230e0858897098a227c21d84390c1214fc29d8cb7195e332418981f509d2356a44fc0250216225c03284c50efe3d3478c8791118622dc65d889f1155230e7a68791112e13142748cc90b8222ac45eccbb116f0a5465e48ab82021a7c27d489f8b8233240fc80eb05da0c3c1898cb9196e0894304826a91370fbc665489788b211546368eb3198d224e1ba8cbc91130fc47d187871e9a447422f88839d4e31b243fc1f319650dc61b88cbc90f73af4660487780c21c8478a878b002e1232428c089237d213e00b8e0e909b3b4c137484b82020bfc22c9226909312dc8fd4845a0ca20e60128cca8f5f132c2628cc3198a024c4a04681817a181479887590eea1a04324864d198620e476c468187721a6c302802505e2414434084c909aa331466487af000e089465c830d128231b403a87070ed20c7a3d7c69b0c0a0bc413587590f5e3bec32242c58d36181417888410112021c0078cb919623b5413583ad061a0b2c3ac82c50eea1924341484185e2018478a871f1e1e087c11287a9059632e434191171dca19241d4932c8fbf181415387de90730774064817109da20fc89c8cb303be)) (q (ReplayFast.packedGroup 6 0x37c65b806100ee33140b68caf03ea32cc07f84c503f632c404381dd040232fc17e8f511ebe0dd41448365239d0dd603b8cc5098a05b465781fb1962021c0ee80df196e01840fa8cb301fe080465f82fd1ea23d341018cc901ce03942298479198e14ec21e915f0bfe1a54666436786ce3ea4666416d80ee331426280df196e01840ee816d198e0dd465980ff11061514664820503fe32fc658912905fa0da40438f511e663d7c0c08c6d08f20a2606f8cb701a6450c144488380ee33141ba8cb301fe131406f8cb700c2077445b8cbf03fa32c40438f2b11063d447a688f50879220e06f8cb705e232ec03b8cc506ea32cc26280ff1fca220a795c0df11ca32da45bc077198a0dd465984c501fe037c65b82fd11ca09c21bac077198a131406f8cb7113e07cc0fc81f718da32c46648cbf01f615147cc416d80ee331426280df196e14fc0b68cb3113e07cc0fb8c6d196232fc07d8f9882db14fc03b8cc508aa131406f8cb700c2077407f85c7030605b439a872f0f021e5c3cf8439087a457c3f2857700223d44178937282db060c06f8cb702da3fa41ba4883916e31b203bc07711053ab62278cc0851347c465a40779996037c65b8ead01ee32cc0fa81f303ee32bc6588cbf06d20a247958f830e663b0c0038f190e0a01dc2ff92ac8513037c65b82891d5a03dc65981f5195e07e466481f7197e3d2466080e701a63e2c7ad4f4986d2182422f85451f72005c7a44ead8512037c65b81dd1d5a3304304845f23720bf465f8fcb1fd2402678f80789f9707dc1008cb3030232ba756cead1eef039c069850890f3037c65b83c71992119c43c4ead9196330c04580df196e0f1c664828908a611bc6638f5b10f301e437f87030e56456465f820103fa32bc658853d225221e2465c4691d791d8e7ad80df196e01840ee8f2d010e32c40fd81fd0ec51f7e17f87de90ff459c164483f8bca1974313428981820f1c66484cd198620fc43f8ccd01820f1c66484d119820a2437f84cd198601e47bb8f5a878f037c65b81dd040608140fc8caf078e32fa43fc0c10196037c65b81dd09aa3e9c6648203040a1d8e3b58cbe86eb0da465f42899e521cdc39580cb01be32dc14485ff1e6209ac1378cb9043e004c1ba8caf06d232fc0fb82051966332465184cd0a7a330c75e846f198d0dd60ee80e701ca07ec1018cb11992133466183ff0cba0b24254839920d90a2606080df196e07741ba8cbf0512332410181f9195e0f1e9048cb286eb08146648289899a46ec66140df83ba0f1c1ba8cb3113e07d40f981f903ee31b489d8cb1199232fc06f8087199a32f41448285199632ec65a80f905e6010443f860788ca181a1bacf1d078e07740c080df1eb603dc6578ccd197a08040fd8203050a0a2465f8cb11992332c65a8cbb05e6021c02083750ec621fe662887f1982117c2688d1090ff1884237928a8ec7017423284c71d590dd61e38181195e32f41ba8285196a01040fd8cb1010e0a2465d8201197e0bcc1018cc901be333407b81dd01ce034c2e28cc50ec647fc65c8e831d1e14242ff8cc108a6134437c476380ba07743b387630e06456c03a8cc3107f114c25b86f6878f3cbc1e385b981fa03e41faccb3113e31b21e3cfcb03ba039465e828d050a31b46658cb500ba21fc1fa870719921da44658cbf05e6456c66183c7195e07d465991ff1f42367465c82cb199a08cc94c43c7997a0a344658cbf05e631b443f87070ed2332c1fa8cc90b720a1465a8fcb0e5620fc1e38ccd196607cc894831b23960b346608e8f1971232e7e5872b0b72077410081fd1fd232bc8948cc1107e05ac66688cb22613fa60ee820103fa08146579129239233227e5c6ff10fe3c726cec2f51b3921fe6658f2f01ce03e403c846708be34a22dcc82110fd01de038807701f6117c66285b9198121fe65a887f1e5d3cae0fa81f3195e3cac658487f9ba631b4020836501f201c437f872b0e3632f41ba8ccb195e40041e3887f19611c6e0fb820103fa32cc38d8cae9e370dc465f4607898e3442300c7350f0210f21fac203040a07e465783c719650d9e6638f5b18da077407380e5113e32cc0c18caf197a07ec1468295052632c465b8ccb197632d4043806105fa088407e89511e2a3c6c8f487190ec617fc303860106ce32e43c28fab0d3e1a448fe86b50c92330c1fa84b509113ea60fa8cb3197a063463681fb1962021c1018cc903ba1354665828d052a0a4c65b8cbb196a181498d4f5b998e44ec0c681f51965037e7ad80df19953d6e26a8fa71992080c89d40df83ba039c06980df196e0bfc3028f5b195e44ec0c08cb303e607e40fb8cb12252332465f808706d209bc79a875501f63b0c66288711f1633027adc2ff03ba07d465980f71eb61f7a06fc05d00da077441f80df195e07ec0fa8cb11966021c07b8e638f6632f43b18e629f4f134c26484cf198233146618f7788de3af27adc45308be1194660904119892eee2a2843c907f2eec0fb8cb3107e060478ecdd318d92eee6e98c6d1776021c65881f31966060478e4bbb98da32fc18081dd1776060465e8cb305120a140fc8cbb199632d466480f90d36010426a86e71ae634443d4845f08ca1a146608cc51e7f17fc2dc4bbb98da32fc1808f1d196607cc0fc8cb11992135479f8041196a0a0c5dd80f919753cfe0fc8cc909aa) (q (ReplayFast.packedGroup 6 0x374c6368779063a07ac66484e109b6330c66288d510351de6269811900660a2466284d709b6330c6648ccb07e2161422f843b11121de465c87390f0a364c2dfc48d073227d218ec6191ba631b466684d30bfe021c18e40bf826204bc01982810c323334013802d00ee03ac05f8c6d1bfe043c66240bf805a009c03b80eb01da04c409780330502186466684d30bfe04b46588087001202fc18ecce90df102fe016802700ee03ac0f581df199232cc89c914f1035002601982ed001216fc66688e7050202fc657812f0262186205fc02d05da009c03b831d0b7e3334019800911ce0a0434480eb199617fc4418cc10196046405f893f1ba231b422f8ec502ce060421e8cbd19661e04142870911c632d2762c0772396366a6e8c89f051a0a2c087807f196632ec66291eb0d3e115c4c9493f80ee21c46cd40bf805a0bb40138077063a16fc66680330012239c140868901d6332c2ff88831982032c05f87351d861e04382892f08ae2eec6cd492f998a44e40878cb318da060422f807891cf002477d8cbb05e63c6a46accc105020a0c2ff9335196a31b446a8cca9107002434b85bf19991a5e01a8ee88b7f16fc0044691804e00b40878fdc863b002418e8ccd0b7f0bd4797437d9b26330a0b7c69102dd0c7600482ed023200cc18e84dd09ce13a42718cc51982332466185bf05020d9447a837d195e151443886919d8a23221bec03300120bb42df8281025a04c41c1837d197e407444145bf863a139c66084e319860fc42748cc909ba331400480cb023200d400f8027005a17fc665845708761de439c85bf07322eb46c98619026a32c22dfc31d0bfe138c66184e91992139c660800905da04640198077059232e417c8cbf07ae36841b290a5195d0c7600482ed004e00b4019807701d616fc1648cb90d220c7460145bf805a0bb40138009006a007c5d685bf0d22186630c8dd08b7f00d41cc800905da046403b81310a4a04d465784a91962330c34b85ff0c423304497832b8b7e3322004c2ed196e0bfc66688e70d2632dc17b8cb905fa32fc19583ad11ce0bfc6668077001233243a0ccd10a4a16fa004ccb705ee32e417f8ccd0cba330c32482fd197e0cac1d68cb107320bc465d8077005a0bb4473897118da009c8a88cb30196046401a85851b261cec3a087030f16123400483f1198242cc9af8cc708a60d9a195ccb705e232ec03b802d05da239c17e8cbf004e03ac17b8cb900660cac77248e7804e32dc49f8cc505ee32e41788cbb05fa32fc17f8ccd017e0bb408c803300ee13a466488e707ae0f7c1648365068e32cc1ec865b0b8a2d741c091f9195d239e17f8ccd09c6330c2738cc107e213a46648027127e331417b8cb905fa32fc065811907320eb46588d930e763d3447a88e6927f0bfc666807709ba24fa795c07722763d2c65e4f0783de07ac6578cb1025a364603b81728eeb079467145ab8c0a0bfc13587590f2e1dd42d54d63806601dc46785ff1ac609d465b4d639ac60a2410f802f005201dc17f8d910112022c65c8cc3060608b426f8cb512e203ac6368111196609ac0c08f290dfe3e6a6c8c2ff09920a2410f8f149ac700bc01481ef03c207b46648cb3197e13948a84be185fe15143078d90916f132426984cf198a330466180931e8d220e17c8cb890f307b402f82890dfe00343d982fd05e63cbc65b48278bfe18843e08cc08ec7010438dc2831969113e26483011ea10f1e44f8cb309ce11cc1e385ff089d0f1e17880fd044209ac78c921b1992131c6b9808b104d0dd61848f6a86cf03dc0b6c18d00e5037e17d8be0818702241668f0e80ef01dc63680c308a605b443c8cc080ef030c03b8cc502da330407384631ac5030e03b8cc50512030c2638cc901be0f1c63640df80ee331406184c3198605b466080df198e099e2398ebc81bf037c65b8077198a030c2638cc9040a32fc1018caf06d207e465981ff22520a242e381831ef5030e03b8cc50512037c65b81dd04ce0dd4659871b18da030c1b38cbf040207f41028caf225233242e287631106331c29e877b02d60bfc39a879f0f5615dc783915691071c6c636816d198211cc43cc0e701a621e23b1c0c300ee3314144816d1982037c65b81dd01a6060c8f58cc708e6450c14a8cb5234a32ea1b3c077198a0a24133871b18da030c1ba8cb302da330406f8cb700c2077407380d305fa1c743a48763195e080c66485c5042e0d9c23988798892008c040436786ce331a3b1c0df196e01dc66282890186077417e8fe084e3060c66340c380ee3314144816d1982037c65b80e70116021c0618cc319620ffc0fd81fd03fe32bc65f8cc904e214f42248473198d1c6e1ba8cb300ee331414480df196e1c6c0438003001a32c40fd81fd195e32fc0c0920321191c6e1ba8cb300ee3314144826701be32dc0ee83c70e2e332417e85c5197e3f2c1fac0790e0a1d2410b437580ee3314144826701be32dc0ee889f03e607dc6368cb1197e021c17e8716851303ec07f83f484cf17fc0b68cc104ce31b4236816d1982039c22742678bfe05b466080e704ce0a24227426781be32dc17e8267197e3f2c804871a85130a246638f5b199621e40018762851305b42358cc082db037c65b816d195e080465f82fd00ee33140fa8cb301fe0a246368459098a1bcc3078ccd01ce03942ff86948513) (ReplayFast.packedGroup 6 0x16e4105812d1962021c2a08cc909aa182c63688930b721a02343c5b90c1e1a068d289788cb31f7c665461180f2114c22445418a8213242698cc5118a33022a0c0610b72082c0968cb1010e002438f87690a8232fc3058c6d113e32cc7d5869b1995182e105812d1962021c00480bf01d200d403b860b1982183c83a8f348c17114422485ff08a61c5a2a0c5b9073f0b14665420b817e03a406a812d19620024013802d017a03240f581df03d233246598cbf20ca227c1888ccd18da32dc0b88cc119d2489a0b8c07702271a0466540bf806a009c0168077017e32dc10580eb01da0e7c66685411986182c66086111966044c7088cbb0cb21124229817119951966016802700ee082c0758611196644e41cf8ccd1c2232ec34e84c901da1a1c65f80bf196e04b465880870cb22102308c60b19820e7c666802d004e01dc01a861109aa13246648cc5207e13f48b146598c1633042a08659198518460968cb103be182c66085411986184432cc5ff2375184605f8cb700c204b46588087001200b40138077041603ac076871f0f521c7439e860b19821504661839f199a1a1c65f8119006a3cd41b283d7073206742c184a90c921a0c4088cca8c170e7c666802d004e01dc10580eb01da1a1c65f80bf196e04b465880090c1e134c3088cb303be182a308c0ed113e44e444b922718d915063088cc1073e3334267847f005a009c03b820b01d603b43438cbf017e32dc0968cb10262002408c803508a217fc2a09037199118461cf8ccd017e32dc3078610873f082c34a8077025a04bc0988687197e1be41cf8cc30bfe100c3088cc0873f196432e839f0d851be610586928c2300b40138077041603ac0768687197e02fc65b812d19620024265860b03be32cc44f9139112e1bcc636460b810e3cd41b290248a83018404381eb1e6a1c741b2873d07ae0e646c9439f8702479a105c0bf196e082c37c8cb9044a13040968cb1010e00241cf8cc109ca139c6648ccd03d6224c78a439f8f82331405f8cb704161be465c8225098201840968cb1010e002408c8759199a13a42718cc9198607ac47a871d1ea23c5439e8f4d0c1618446c988c9073e15023acc225098204b46588009003e383c307875910a21e040f5877919920fc42708cc28f83082c37c8cb90982035c3438cbf017e32dc0968cb1001200b426c8ff709b633046668cc90c1e07ac428420b8d0e32fc05f812d02620a243af8cc509b6135c2d0820b18da03e407b8cbb0f3b0f7c659420b99620a2466284d71986136c664858509b2333444f81d30c52227c6598cb70512331426c8cc10c1e283410589c48df31a1c65f86f9197a0dcc40b46f9898202fc65b8061025a32c40438009003e1c7438f8f510e421cf478c8f4d0f1616fc66686f909be135c6608cc50c1e213c3bcc4c101ae10ec3e087788df304b465880870012130405f8cb700c21c7439e87210f1616fc6668f511e9a035c3438cbf0232007c0198cc30df20b241cc8d931992139426d8cc1198a183c1f88fb508761de6636845301011be66618ccd0982021c00480610e421e2c7a887031e9a1c7c3d4864921de1be42c28cc909ca136c6608cc50c1e0fc4341843b09e2122237cc4c1006a007c246848b07e212ac660842d08a611b42358c6d1e5601e22dfc4c1023200cc27384e909c633046648cc30b0a364c1f885be8d0f02fc65b8061025a32c4043812f0012046401983b903d21a1c3af87790e7a1be426084e709d2138c3908cc11992330c3c585851b260fc41ce879d09191be63bc873d0d0e1d7c0968cb103d20ee405f8cb7010e04c40978009006601dc44485ff080633044738cb90df22354324865d1992330c268858510ed239e0f48009023200d4112839d10a23cc40ce84cb0ea2160c6618f530952192415748d5990e1be2444c6950d0d1ede2cd84a88f133b5466047798d0e1d7c0968cb103d202fc65b8061010e04c409780090e3a1de426284c31982330c20191ba8ef300d409781310d0e1c140968cb103d2021c00480bf196e01843af871d005a009c03b84c101d61d541dc80330ef233042658cc30d2a17fc7988cb90cba1be23bcc40319be36a23afc027005a01dc076828901d613746624687825a32c40f483b9017e32dc09780090232009c016803300ee33343af80ed051203ac66284d909b6135c6608cc91986183c37385850ef21edc3c486871f461e7632486f919711de61448cc509b6332426b8cc30b0a030439e879d033616c40dd820f1d9632ca3afcccd0ef21d7a441d19b087d1d7e0968cb1010e00240f480bf196e0184441871f0f522224664875f11271814665475f8dce002434386490ebd2226441803520a6330463780bf196e183c0968cb1010e00240f48c9c9107134c2678d2a8ef301dc3bc86db02ed1d7e0968cb103d20ee405f8cb700c204bc00480330ebd1de62ff8ccd025a32c40f483b9017e32dc0308131025e002401986c30bca1d7e37c8cb9044a0e743af82af0c9a330c4288035004e00b403b84c10992134c2518cc5198213f481f475f810e002408c875f1ea61cf438c819d09a6133c2c18cc11db2330a37cc3b3059102fe44980be8c47134c6ff8c6d08b21be430dc603199502fe098812f00660a0405f8cc1063b186c31186c2817f04c409780330502186466685ff025a32c40048435017e)))) (q (q (ReplayFast.packedGroup 6 0x9c465b860f017e32bc00b85b9063a32ec343c3691a45005e0608cc109a609c465b860f017e32bc0f3808700be002438f87211e321e0438b871d19761a1c7078c6d002e001c21f81671e591c7605f8caf04e232dc65e80c11982134c0f38009010e017c38f8f190c1e0a3c7a18cb48e2f030466084d3017e32bc0f38009010e09c465b860f1e690c760608cc1017e32bc08c8027005a01dc076828901d6331426d84d71992429466142718182330405f8caf0232009c016803300ee09c418e80ed051216e46628cbb060a3f141ba8fd90502135c6668cc906ca330c665860321490c760c88271063a02fc65781e7010e030466080090e2e333465e828d199631b43018fa48e2f021c05f8caf03ce002402f819104e20c7438e8ec30182330408c803306260a041b28871199213a449f431d8182330405f8027005a00cc03b84c109a613446668cc906260a040758347026e14947674271832202fc06082710e7a33140c8831d06221c5c05f8caf0182330408c8027005a01dc26e8f3d199603ac659892f021e1bfc636872b03023b1239ecefb1976064418e83110e2e02fc65781e7010e0304660805f0012131438f876919961a7c18f4717818202fc3af8270863b0c746654471817e32bc04381e70012017c84f439f817e32bc04381e70012017c38f876f1ff50c760c880c1198202fc6578027005a01dc13883130ebe0c7426084c501d6331489c892f022a043c65986ff197631b4395838d03020d94790431d817e03040c8827106261d7c2ff80bf195e079c04380c11982002465e828d1f4a31b2138ce9d25e6189435e8136818302fc657805f001209c4060839f196e18846668ccb063a32c404381e71cc609c41cf8cb704f2009c016807701da0a2407584d919890c76099813506390e7e23880bf195e0da41cf8cbf197a0784348c3db19650e7e05f8caf08e20da465f8cbd073e182e1ec8cba873f182c63680c104e217fc00480350b720e7c273844908a60a9c38b439f8b72030405f8caf08e20da465f839f1999185e183830d197632e42dc88508c1711c405f8caf0e7a184403b8271018202fc657889f196607843058691198a0a242ff8cbd052a0a4c65d8cb5199646941628087199a32c430e86171ddd182e2ff830704f20c3465d8cb7197216e46cc40c1818231b423880bf195e182c39eccbf06d218466e98cb68c17030463684c1006a009c01680770c1603ac18a8ccd1d46334a305c07f021e411466284c719910306260847106ca02fc6578027005a00cc03b80c1227606047d38cb3199a44c465b8369197e0c5448f80ea8183182c06084c1006a1842305c06d098211c405f8caf0dfe3ca43ac8cc5104a182c65b83690e7a32fc65e83d9022d1d6601a84c10232032405f8caf0dfe1cac0b5844900ee11bc663853d1b351cf613885ff08e202fc657802700ee0da47988733997e44bc65c46f9817e32bc013802d00ee1be2138c03504e2114237cd067022a32fc7e28369196d1a160048e8319720224688427188e20d9405f8caf0012046401a803301d2130427284df09b2139c1408cc9198633146668cb703de022c14486850ef61134657845304e219646364685817e32bc2728cc9006a14f4226846b198d11c605f8caf0012046401a84710982139426f84d91992330c66281ef01160a247ac853d198e1a14235844c8d0b11c42728cc9017e32bc26081ef09b2331414481190012137c661808b1eb2017c39087970e3e1ea42738ccd01ae007c2ff8445010231b466584650d3213ec2d4868488e300d422480bf08a61be4761870508da31b43998cb708e232ec39e846b22751cf62dc80788c171324305447180ee11c418288b70c151cce2368c6d0df23b0c38287331e32114c00487570e7a32ec06084708e7b114c004873d00e91d5e402873d800e09a237cc0bf195e1be40f7873d1991044e0898ccc8e7b01dc2de46f9817e32bc08c816904e231b4859913a8a830a9c79a4271913e11cc1388cb288e302fc657805f0012046401a86f906120c141838303199a32dc65f8cb903da02242a08f5105123314224846f199618145418f1908e21ccc636913b21191cc63988a828df302fc65780090232009c016807701d63d1c4b880ed022233146368cb3030207840b48f331d86000c38280730d2f119466546819df632da305c697199915067af90231505082e39d8f5f044a0da413440bf806a150466686810f1202fc2a08ccd062632dc1878cb9044a002410588e504d5082e05f8541199a0c4c65b8061025a32c418a8cbf061e32e41ce8225061232ec2dc820b01d2021c0048119006a1d447af8f530e723d44157819d099619243054681817e15046668313196e0c3c65c8225061232ec2dc8315197e03a40968cb1026204bc00485ff08063304473875704d5150605f854119760c0c1828cb9196e1a043a886f90bfe3cc237cc6810ea202fc2a08cbb060a32dc1818cb9044a204c05f80e9006a1142340c12d196202fc2a08cbb060e32fc1818cb9073a0c1465b8225041603a40048119006a3d4c39c82af033a1924326860b8b0612a466145418c1633042a08cb7017e03a401a827908a1182e3058c6d00ba04b465885b90416021c00484d30e3e1da42dc8d9d1995182e0968cb1017e150465b8311197e0c2c65c839d0b721d741438cb48a83) (ReplayFast.packedGroup 6 0x7b43b5437582e632ba18ec3e519650c0e1388c6c852b00246c8427181ee32cc2dc83e51975082e7808cb0833b07948ad413586ca05e2060c11506e902fe8d88cb6802f01dc26085bc8013030466080171962002426884cb199248cc661400984e232dc09a8cc90182330403b8009051216e40ce8cc5197603a437c8309060616dc6668cb90c1e2a0c8d982948013030466080bf195e09c465b81351992009c016800903c207b46598cbf113e0a346368ccd0416429c662884b07be32ea105c0e91e2500261388cb7018233041058cbf00120c1c1868315197632e46668089044a223a004c37d04e232dc1058cbf018233044728271196e005c65880bf195e017c004803310a23c5465c8221075a445c65a914905963c4465d420b8182330405f8caf04e232dc1b4831d08e2333410588e5001209c479a8cb688e30c741388cb701823304004860f1e6a0df609a8cc9002e32c4013802d00ee022c66184e10b2a3b3c075431d826a332400b8cb100ee03a418e808b23c6330a18ec271196e02fc657805f00123d447af831d199a0c3c7e68cb8863b030466080090c1e09ba138c135199209c41858cb9062633340448009060a32ec2dc80bf195e017c1888cbf03da1c843c5829501d201dc2db4295802e32c40608cc10b0616547d18cc284e304d4664807704e20e7c666427184e20a5463680c119823bec40d4295818237fc660428d89d23c4a142c4e11d7109c609a8cc9033a005c65880c1198202fc657805f0012009c0168077198a429c26d8cb301d607842db85951986022c3d986ff125e332a0cec027005a01dc076828901d6136c6624135833a32dc09a85b91e5d04d600b8cb1050a0a341b28033033a32dc1888281026a04cc30c8f731972022466685ff017e32bc0f780c11982151402f80090232009c3bd87210c461e046628bbb1e8a09c466191eb1a9e32ca146c19d196e0a1418880bf195e07bc0608cc10a8a005c65881350266002408c803310e21cd43c0828d1eb2022404580111972330c21f83ad0bfe4924140865f06fe1b0a146c0c119821d7c14a4285833a32dc0608cc1004e00b403b8285051a03b414485b9198a32ec1ba8305052b333430d831c851b32fc0608cc1023202fc657828510e21cbc0ce8cb703de151402f80091eb2250465c830b0416333437388dc850b067465b80bf195e07bc0608cc10a8a00241b28efb197632f42dc828d050a09c46368cb5008201d438486851a221e042ff91ac84e30a34665845f18d906761388cbb0182330414a8ccd0c1e06740608cc1017e32bc08c8303060e32e465f83690e6221c20cec0bf195e0674343831c852b09c465d80bf195e07bc0608cc10a8a002408c83090ebe082c7ac829506d232cc1ef8cbe8417005c6588035006602240458cb90416330a14ac27119760c243af80bf195e07bc0608cc10a8a002408c877b030247ac14a8c6c8657197494642718b72067605f8caf03de03046608545001223940ce420b89c6197416481af0951067685d91a9087d005e0608cc1017e32bc02f8009010e079c1388cb7002e32ec1be85b90bfe0674664854509a21c843c08882833b0cac65f802d002e009c1be8271017e064474e80c11982067440c862a833b0cac65f802d002e32ec105802700ee16e423880eb017e32bc0f3808700be002408c87190e7216fc1b283d70732185c0ce45bf810e09c465b80bf195e079c00b8cbb0b720df42ff80091e690cae00b8cbb04e232dc05f8caf06d20caa00bc017199a09c465b80bf195e079c04380c11982002408c8027005a01dc184875f08e203ac4b88111022a31b46598cc50302131465e8f3306d23452238c017199a02fc65781e7010e0304660805f0012130427184e909ba1c846618cc9198a1e04238437d802e333405f8caf03ce021c0608cc100be002465d85b90e2e1c843c0837d09c613a426e8cc319923314238c3f10a8a23d421c437d997602fc6578271196e11c41b48cbf06ca082c0c88035003e009c01680770b7e02fc65780770322005c6668cbb041611c41b28271196e0da465f871d199200b401380eb0b72079c004808700be1c5c38c8739023201dc6ca83d70cba0e641be471d805a009c0758035003e36541eb8bad0e820eda38bc0bf195e09c465b847106d232fc1b28cbb0416005c66681910182330401a801f004e00b403b84c1099603ac6618d950cba16fe1eb8bad23cd11c665d820b04e232dc0608cc1017e32bc013802d00ee0cac65f8471098213143d780eb227231b43e18cb288e332ec2dc8017199a02fc65781e7010e03046608009023201dc7ac854519920e7e27485bc8657082c2dc8017199a09c465b80bf195e079c04380c11982017c0048027005a00cc03b832b0e323e641cf84710e721e142a28cb9073233242df82c901d6192432e8cc307e2123430bc5831d9d0cae0608cc1017e32bc013802d00ee130426280eb198a043c89c8c6d238232ca105c5b9002e33341388cb7017e32bc0f380c11982002408c807701d20c541878cbf19720da41ce820b073e067426885830655005e1388cb7017e32bc0f380c11982002430784d3002e1c7465d85b90e2e0da430b8cbe8e3b005c07480c1198209c465b80bf195e079c08c807706060c1c65c8cbf044a0e741b48be11ec233243a88739210a067200bc0c11982)) (q (ReplayFast.packedGroup 6 0x1dc035828905fe0a3c8978cb90c9a030c65b8225002e088417880091e621d447a98785055e0e6428284ab0916160c0ca820a85ff05c4661808b04fa330426c801700d608840618cb705e216e403b82ff10a2099439942ff84fa330414482c58bfe4a2a132c0170442030c65b82f10b72002403b82651e690a3e65f81f103c633247fc8cb28513333413e8cc10442030c65b80c518da16e4229846f026a332c3b38d9c82e309f466091bb018601dc13e8cc100d63cec1108319199a05c418b8cbf002e32dc17880c518da16e4004828908a6491c1be81790cb21b6c41e883f1db10a2613e887a82e309f466084d9002e03140b88c6c802f005c1478cc4802f0a246648221018632dc17885b9018a31b414a801706fa32fc13e8cc100d613242618ccd1986024c832428f84fa33041478ccd099e232c661428f8512332411080c3196e0bc42dc80c518da0a5400b837d197e09f4660806b10890a2611080c3196e0bc42dc80c518da0a5400b837d197e09f4660806b00ee131c26a84cd198a333466183151e75005e260827d1982005c66484c71f16331213ec289019209f2144c0c518da08842dc80c3196e0bc44728407199509f611080c3196e0bc40628c6d0b7209f42ff8ccb080e09fe268826884fb08840618cb7018a31b4665860908be23446c58fad04d3005c664416f80ba1ecc7a88d111f861bfc7af800700f2059c13440c384420c640628c6d01860c4c666827d198a05bc40d8cc082df09fc061822104fa33141858cb905da16e40628c6d199611941448279196a44040b7427f81860c4c666822104fa33141858cb901120c4465f82ed01b601a42dc80c518da002403b8453051232d4115889b1982332c1478cc907ca17fc13f8179195e07b463e428f818a31b400481f10c0e00ec162428980820b347cf807484fb030c1858cb90626333411085b919961a6c4108cb51eaa19243268849198505be11580c518da030c1858cb90626333406d80690012330c326805b00720fdc1fe8cc10cd2117c301827916dd030e03480770186331479d8cc304fa05bc660427d81863314034807709b209f20b7c0c3198a01a403b816f1992136c13ec83901d505be0618cc500d2332c11080c518da01dc01280eb09ba333430182f51e0e3eca061c06904420c640628c6d00ee332c012846501d609f42df8cc107de333406184e909c60a046648cc306ca16dc48a854502de232400287810e1209c213ec0c518da332c11085b9001201dc1448cc10c42139426f8ccd1992330c13d827502f209f423842898bfe031463682210d3e16e41f78ccd09c61a246618fb50efe1da48ec832119720b2c285427d83de32ba110c221197509c622c88c28443332c3408221004a01dc3028609199a3304136c30911f90886110806700d232bc65b827d04da1a1c437426d84420314636806b1982117c0348cb704e20d941368cb5051e32f2136c26d008234da13eccbd04420f640628c6d00d232dc0338271195e002403b8cbf216a07b48d88cfb063908861ba8ccd004a03146368077078e09f465b862905fe08847e480eb19720c0c18380891e6232fc7af8f290dfe0a2403c8295195e44ec0f683691f4e1502144c0c518da119c663921b1f4e4564664427d878e0dd46668025018a31b403b8fc504fa33041418cb504e2112a13ec4c1060a009400480771e8e13942238445198a3324144803b1d7e09f46b14289818a31b4182802500ee3d1c66284650d320a2446187090f2e13ec2e08581198d0f1e1e3868088970314636845f008213040048077215a01d466186ff09c21ddc664843d1776245467843c786ea33340628c6d00ee0bfc1108fc919720c0c7988f290dfe0f1c66084d3080d0f1e6e680c518da01e414a913b07ee11ac225422185fe00940628c6d00ee03a426083c7080e33047a384e509be33146648cc30d32119441785ab03d607c41128cb1197e32e41d69149044232d2203c45f0de50f1e062830286eb00940628c6d00ee03041848cc501d60a2423284c109ce138c2748cc1198633247da808b0efe3d343c08f190e1242b40208cb5050632dc0628c6d001201dc8ac8e1300f232fc1b28cfb0f390b161fb803885270bd47a840c5818a22f2132c36506d2233a062c0c51d4e3312062c611001201dc1ba82f10b72332c44f8cb303c2031466084c508ae4a9a062c265113e32cc0f082f100c2332c34f85b9018a101c6638473105a1c7c3b48fab197e32f41628293199a0f1c65a4407818a227c65981e105e20184665869f0b7211846718cc904cf11b482240c585e2332c04580c5001e330c1ff84df04ce331c23088ab0f223d7c811826a84cf022c1338cc284cb227c65980770b8a3324132808b010e330c8f28cb084cb227c65981e1080e227c65985c7198e171466485b9199632d4110826524363302132c4c50c12415a061cccd09c6330c2748cc911ea0fc4045806305121304132822b046632d465c82ef0c1e030c38f8f510d3e1d847a6911f087210ec32785430c29183e2db88148b7f32ec34f85b909ce137c6668cc30b7e08ac1198cb5226e32e22dfc4df1986139466484e7199a16e400482810b6e3c74238c46508e116de0f781f1122111c604582f50982344401d83f71d7d0f962729026826b0bc42dc800900ee1c0c7af80790eae04d489d437d995e) (q (ReplayFast.packedGroup 6 0x1054253427186624b44867426b8abe439a134c4750a6d099610285bc8457007c0a5926084430ae4333420b892e199a0cacbc70dd105c635f86b7070d05be26381f10f65044e03284791531032e07e82928193032470082d11ba9032616982cf1b9d031607f9076817f2d948a08b6916f902be02a92a880ef1a3434a84e30ccd00ee046803a808303dc862403b815e2e2200bc4912145003e25d916a801b00340208cb7001e32fc1798f2e801f010465b8efb00ee0d940208cb7018a31b401d800d002e32ec08b82f505de003c6668cb91982332c741868f0c3e330c830884880ef010465b8295195e0314636803b19660604006801701da002403b8cbb05de0bcc0078cb9197e3304665823308be01e403786ff202232c203bc041196e003414a8caf002e01dc65c8eb70e3501de03b8cbf008232dc14a8caf018a31b401d8cb30302005c0768009046601bc6588763200101de00b8115198a010465b8295195e0314636803b1966060400680cb018e03b43b180710dfe21e48d5406fa2a6203c88b4041997a003417e8cbf05e2182a01dc00d002e044465d82f3197e0bbc65c82f5199a0bc465b80cb052a32bc0628c6d001e330401d86ff19d615141468cc88077005c0888cbb001e330400682f1196e238c601400f801a0bcc65f82ef19720bd466682f1196e0dc4747400d802e003448f800d018a003c00b81170076330c13f88cb198100ee2668268801f00340648295195e005c07680c518da04540888cc51966003c0c08d27196d003e13f8cc1098e13246648ccd0c420f92006c00d052a32bc0628c6d00de003a008c33d06c1003e14a8caf0076065400b803b052a32bc0f38cb1001a004465b80bf001e32ec07680c518da00240208cb919f2300a020c21b22a500ee0068011196e02fc0078cbb052a32bc00b80ed018a31b402e8f2d007600140208f33196a0d9403b40bf802e00240448087197232c41199153222e0f8c4074011801a03146368295195e0044037ccbd03021a42008c00d052a32bc00b80ed018a31b402e80110dfe1c1405f87491966078440087b3010e071a008c01701da0314636807100de000c00840bf87b632f2037c017052a32bc0f08cb3227207bc66480ed018a31b403c889708c6330490d8cc68023004465d8295195e005c07680d7018a31b402e87b31ea23cb455286ff1ebe001c03c826b08a610dc2ff8eac802330c4006400f852a32bc00b81111966078408a8cc501da035c0628c6d00ba1ecc37f807902261164694400d852a32bc00b80ed018a31b465f81ed001a32ec0888cb3030202fc797800d802e03b40628c6d00ba0a546578cbf03da00347a88f5f0e5e1ecc3a186ff01ae003c65b836923623cd43ab81710bfe01bc13890271981003e0078295195e32fc0f680c518da004401d8041196a01de115801701aa034406780c518da002414085ff00724aa41fb8cc319823ecc6654011801e0a546578cbf03da0314636805d002e03b400687b30dfe002403b8f2d19f632cc1109138801b005c06880090112022c65c8cc3001a32d41168dc2801b0c64062823b0536005c65f800f001a32cc89c80c518da022465c8003052a32bc0768e830bfe00440c28ccb0d3e119403a87070f4e19147448872802303146368011002e03b47cd86ff0e0e1ddc3b48827213a3332006c0c518da021c658808b198600340018295195e07b400b80ed001201dc0c0908f1f3606ec37f8705036248c43b6872b0e920e646648ca31ab616a41e4400f852a32bc65f81ed002e03b406880c518da00241b2800f196e05bc044808b001a32e466182331b8632d413291391966060410542658012022465c82330116330c00b80d11b8632d40438cb1001a000c1b28295195e07b407680d7018a31b42768efb022e082c89d82210dfe1cac8598cc110e20a146644221818a31b400b80ed0d2e01d2105c1691e3e3e6a0b7c365052a32bc0f6801701da0314636805d0f663d443a1872f02de05c614a8caf03da005c07680c518da01740048077198a44e408a8cb319760e3480c8cb112a620020b7c295195e07b40628c6d002e03b406880cf001232f41b78377026a32d402086971a2104d6115891c801f0a546578cbf03da005c07680c518da46c41b28295195e32fc0f6801701da035c0628c6d227606046599139022232ec8598cc108b205bc001800f20f62012089c46319b9030e2ff843c802f09f466080c3002e13947838cc8802f09f466080c518da030c14a8caf03da32fc00b807703ce32c4047806b03de332483281128187082c65c8091002e09f4660806b0442030c65b82f1018a31b42dc805d00ee0fdc09a8f510116330c26f80eb061e33340b885ff054e08962298ebc82e3030c65b889311a104d613e8cc1026a112409a8171198a005c13e8cc10442030c65b85b909ce137c6668cc30d3a022c22685ff04ca210465f420b82e2331400b827d198208840618cb705e2031463685b900ba02244288f510bfe0fdc09a8da9019a333209ac0c518da08840618cb704fa3304229846b026905c600b827d198201ac11080c3196e0bc42dc807709b205c4665802501d60c3c65c820b1e7e2142105c17104fa330403584d900ee332c01280eb062a32fc0f487b1196105c6144827d19820b140b8419583c232ca0b8c1711986333413e8cc109b2) (ReplayFast.packedGroup 6 0x2ffa417d1dd097d08e615b85ed047120b60c8859f23de13849144827892e428a412c273053920862b28510803b007493b47e983263dc2172c08d05c91b5e36b87e9140e04f4546481b8d16428a40cc0bf1c9d205e121825100710aae0e082aa827f205c989813f027a2a2a40bc9ad129e050c4b742338466279a40ac3331a3d204e69c8c8d1ad10be617e82f91bc5204635d86c110fd203e0978ed2900f1b343638ae08db31fc436c8b02900b2f1c61c480389ea13c45cd475783be1d5a320c6cf0c8116ae0ef85aa900313445dd47e581fe1f923fbc0f324711fce04492c68fbf03e403c47c389be23aa3b9c0330ee50aae0f482aa8f83132c8d145e9822a191215dc5e905751ec607792068f5f00f494b47a782fe31d23cec1bd1169111e0e884468897072c22541b983f606e23c4c10926a91dfe01890688ef7019477a4779868e2d723b9c01f17391dbe00f90128edb1b1c993476b868a4cca3b1c807053d1d7e08290b08ebb11a481c4759820a474a3abc0f121f11d460f392708e830b3c93a473d80be07b438f442d80aa0fe425d842c8e671ae490246938d262ad2311c623074d1cc60b38d848e3b19c435040b1875e02c45d6471b8da61b8a38bc22d25191be6813847c8deb034c2de46f383f21dca34bc3bd1ee9162e0c9858a8d272a4c36586e30abe25aa348c4e90d251a3e13d929e8d0f212486e46858a1e3c9a340c327257919e67068d0b059e388232fc65f18c219e4633465f8cde19c462f465998ca31ac3368c688c9f021402e80ef235d191626e85088c83175c33c861485b3027416c463b8352498231ac6670cc20c3c34a428d8ce20a32311c0891ec9063e0b3818e8c3736ec6b68181191d185e18882808c2313cc353460f8c7e18f45c0460b80ae0a72303c205073d170e2af88948b7f078410945b983023e222dbc189207916ae0c38ca08b2315549ac458d80d62d8a0dbc1b1036e07fc2cc4543880211222a0c033006e2e4c875842e89ab016482c44cf89a2170c29d843926d215d2252c4cd2265122e0eb805103a911ce02b805303b111c604586f488df378494f4467867633fc51241b3824e06ca225c12703e606ca223c105080f014405b418f827a063a1fec66705d2138c39f43ef978e313205fc0bf23ea0fbc320863b189d0fbe8fa8c590be247d431a43e5806e0b04163830f23c10f1e15c82e8873b13cc350431d82a20c721bacfaf00ae3f4a1b7c107053d0c8671a8e0b073a36ba18ec25b00210c2e361838f026205ca182c03500460562181c303027e05044f84303940604f454442ff94b2293c2798a32833f476c0cf856b0ae22ee217bc09300d20c4c970429589ae12e42524293a62a2ef213ec09309c24532064c0c91a0233cc1668cfc8467286409e8ab8833f476c5ff91db0aca2f0a004c38505fe0dbc13e82c5051600241b782ff04fa0b14049838500d20a9c1f6853703e6042c17b81b31e020e240e6910b0db60c0c185823311b647f48dd8d4f050e0bac00c849b171201f447f829280130d1c1c486db23760dbc17f827d058a00d400f803301260e14034830306ea37840cf81a51532086c0e6828b04ee0a1c6a780eb09c60bac74b8295060a002414987f31a7a21aa182c17f05250a561498d6f0fee1fca13ec36f05fe09f41ba8c91063a3b2c18281b284fb0dbc181857d0b02152c17f819101260e1403482a71c5e3be4134847907f2105420d841d04fa0c74389832109c62e340d2829486fb35d46a2817d19250a56648820907d6198c15082a304760df414a83e5078e39cc34d8e2487cb172c58b90cb154d0f1e34c869d1c590df61e3837d071a0f941f78c1b220a30721f7c5a909e62e3a1f2cba118490df61be83e507de16942798b9887df2aac8658b1a87cb16b42d38b0b21962a421bec37d164a432c55d43c98b4a305a1e3c3c7121a0f248658bb687932c6c7c08b10878f0e341f28aa321962c521b7c3c903960bfc1b783c687cb2f1c9b283d997da16a460e43c986de049c17f81b303e60f1e13f85350af90e366108ae3186d0df62d685a717f90dde02c815885ff0bfc02c82ff070a049c034827325510dbe1c283750396378217fc2ff06de0dd61c28de106e307cc85f436f85fe26fc0c8847f070a38bc77c8de103e6073417b83890db60a2c14382eb0bfa16341b842ff85fe0c742a58191012611fc1c28069054e38bc190801f006a2e342c0857d137e10541b78591138e272c4e4925513890dc64e189c712c6271459b895686df26cc4dd87d113310c861c2806906423c0218ec38500d2039c0f98305063a06dc190d10b046616042be841d25510c7639f81da860b00d42508581082a15f2157c2af13a626b42a689bc860707fc48542ff9d4a11fc17f8ea908fa1eec4c4898b1d02261a17fcea507f20644049847f070a01a415384bb0a6e0bfc02d8ac307121b6c8dd847d0f76262485e898485ff0a9c29b847f05420bfc1c486db237611f43dd89971312262c936898485ff0d0c1a383eb03b606da17bc3431a1d0b1677182c51a2e062c63d42c5830a05fc63842af855e2f3c4d142af8ac6490a153c6b90d820e2214acd8f195a05f46aa42939a0a39146ec8e391c6239347288e1b010a0b4c031830103e23ce2147c08505de0b3c787428d8c621a8209ac06902690a2617b885084ff463c401427d87f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69c44b462f8c5e2a648738c08953318bc86d4a93829a00e2548c3cb072a4b72305c60b02b105be179816e94cb04941c54a57919a3eba526cbf71d162732519c12702b5232e4658e44944f13cc88a4a25867a0e5c8814a0d877a39a2503c1f71e1208724c9c49f0cc120f60aa825d10791f7605981d68e371c6c3078ac917022c144c98b59077a3bcc2d187dd2061264e58283bd169e26362d68ef28fbb06448f7460f8fba183c4c6863d132609ac5a6498d8fba183c4c6826b168d20f641e853694070c9c8ca92628fbb3bfc565860f19b11c6e38d8b8116fa2b2458283a105464c3c33586710cde2dcc9868b788e37280c503860f0e361f72504c66f0fcd281e59e8b388fbb1f74562460f96da183c5bf4a038dc23bfc3668aca93eb1a2434580ea930f497c4c3458f8d12369c26f90a28327121428b81930b1d063e1068559031d25ce4b98e8b158124860d0892093e343ec29b852100cd272e071866880cf019c0ec49c78b4a17324e2cb5f21c22d324e1c29d0532043404049399bae076a44ac32d1271006e00d889491ab006c46a48cf8036233a41ec01b1079205e00d8816909f006c42740b1803602c213ec01b04f9150600d85408bcf006c2f344678036119a01dc01b0075268e00d8f3a815f006c057491d803624724cbc01b1b85030600d80c092a7006c5c6494d80364dea49fc01b144d0efe00d83be9273006c7ea4925803648f2490c01b1f79245e00d8f6c9227006c5c4490f80364aa2130c01b04c1243600d8a4c91f3006c54c48d780362ba2469c01b158513f600d84fc919b006c52b48bf80362eb2457c01b21d5220600d88809147006c692477f80361dfa43ac01b225d219600d915090c3006c85b485f803640aa41fc01b20cd20e600d8e9e81d7006c0754039803600e2418c01b1d0d207692f8a6c8fff3f1c1c447fb890a3c5a3fac0e321a11fbe844859c8a870cec2a147eb8546198a174c0b305d11f9e6fe86a28fc3438c37047dd958e18f456447d785724c8c11047d38fa628e23e7c6c11471170e2e183ad2319170e24b820b0cca179482a4573a1da4ba435e84970416492c2ce455b8036233c504803886fb038c361422986960cf40ac40e380363fc2070c01b11f1029e053889e81a320fc41c406b856a02cc1fd801b171200e41d68d4c80d3006c911892b056a233a033cd3103b5019622381d1082a0572014c01b02a22be2013cb5502e5006e2b983e101c2006c014802700d6057c1cb806900ce019494f87cf0afa09fa035c06b005203848c587dd23aa0342070c3eb0ae503463fd8e890fdd01ae1cb80e0805315cc1f38229082a106c2b9832700d2019400d80290fc215cc193801b01a202e42ad80e300d601a4033806502aa3f4c1b1835d03b623ec1ef87e722c21f3c1be8861117e01a403385c326151f3e3fd87eb127e1f3a114c57307ce228c2b9831904521fd43eb919926a108a6114857307c21f9c451857100ce01a41c2885f0b0201a4033880c8fdf1f3c88787ee8ab7156c07047ef80d2019c94f83b900d6372c3f7455b8ae601ac0348067072e156c7e990f506ba23ec3ff87fb1272235c43a89172316059c49283df129a35f23ffc3970ab60d8c034806b06ba23ec7e9890d0b861b822adc55b00d2019c94f83e10ae51fae3fa839700d2019431e829d04ae1faa2adc0270036056c1cb80d10ae60c9c05a80670ab61fec418881d11ae21d4451816719aa027420a88ae8ab7009c00d815b072e254c2ad87ff0fea106c3f5863d132d1ffe2ad854b0ae601a403380650abe09fc43288d307be106c466863d261514b6287852c8fc3098c14e45c384ae1f842e1890f0fc318cc31e89208b87095c489457381c201a40328397053d156e2e185730ab61f822e1c5c30fad1fbe3fd87f50ffe49f43f7497982aa25e486b49978ff633643e749798d8214da4b8c4c5087125ae2c1819a921f18dc48749258c7a18c449240bd817a01ca4b1c1e50425255e1dc8384901b20346bb4953921a1b8a4a6c3b9127f01a4033930a925f19b4350491f8436299248ac2bf076d15b602c856c92231b0c1d7925a921b1b2c366886492172d8431f8c48861b0c3440847bf895a1efa020ce531c7a134471e8dc11c9235ec0208c9891fb1a6434f8e2a91eb2d9c62b92a118cd222698388891535033626480cc91d70fdc23680d70891239e7308e6d08ae39da472c08501163382471c087165d164e2c984e117b1236e33088da8c0318040b5488f8b8a223a269c4d30879201e3658806855f130c25684f71ef2028a0cfc19f055d237603184d31e9d236e92482e691ab1b0c467c5250a4600e2465ce510d3a386a461c4c90d3a13ea45ec22109c643422ddc3190b7522de2b9855b1375154e5e885528deb035c37a48b58bda0adc331489f85720b9a327c17d0c9d226e2719144912f149409b489581224872449c0872005223e26180ff033a405a1d5c1fd07560e42444caab0b5a2a42441d2ff187921ee032804b260121e6027843090ef296452d925914a521ce2f5849f0cd121c6181894d028625b2437c4c91ad521ae738869b1c4521466328c6b0c623172427c0dd093a16742cf90650d7a19a2425c6bd0cc1211601f80f7030e01c2420c08905de3d4241fcb4516c215644ca46598cbe196241ec6c10a3e148452b90d690732d144de8b4f0ade) (ReplayFast.packedGroup 6 0x39f427a882f097e39341f782dd245a1fba342c57b11fe3b2c93d8e4509ea274c5088bd30d0a2ffa5b7c8ff0af62dbc1f18dbc96df0ee45bf8f0d16dd2dfe4f58c4d041a28725bdc9e7143230540cb8be296e32dc45bf4b7393fa2cfc342899496df26f45ff820d14152b8e0b38aec89df13bc5d9438d97fa312c2d6838c87932b8c1e4838c96cb03a47ab4b43840a099407483d695fb0d6c1ae80571d6125a632c8afc91eb23d44b488108edb1db41b14b2f994e2dea4e7c5571dfd08f611e8b84933723f41ae49839dfe260a249c4930b3d20ae4e784f313351dce3b9882a962b04e495149ab921e2a3a438c2f31e710c0e438830313552bf63468e5095d736340bb8fef239e07d46a98cab030e371253ec17502ee04bc5df48c384ba29f2034c86900d11d0608088c28db31b2c36c402f81de1d02010c02f00412b4607f8ad0842b03fc10a4a6b84ba29aa41cc25d10711dce01a877291cb021c472430d87520c32407c37b101d0ff61fe866288e3018c238428f81e60a3a405c33b1015044e027811290df13a466847a385ea21ba2a0c1eb0f450086010854088df0e54237495181fa2542062c1e5018925367a0894c95a3131482f421583ca0852492cf411249098613089a690230e5c12b90f50edb016483144839fde05d41a0835c89030e5c2408157144a0c9c24192490ed9120e881824f052e375c040848301aa20423b6c24f0eda120a4dac25500b20d8a26aca99119a0d8a008c33d20b2135412a801091fb108c46b489d833e15f4727451f872e1b04290851f01c121ae2ab86e484030804403c557100e1b82371c2530c5f0c9c150456391fa21aa2abc0970ac618bc2ab809721b63bb4568462f913a18ba2b8c5a30fa1158e36686e30ac626d42b84ae98cde4bda4dac9b5113b106c44e4add81a62c52569cc5b0c66318a2b1c0970ac515ae170910c8ac715ac4bd8a410ac515ae36682928ac73a6c57545578ad6158c2ab8ad0956311fc32a49b5833e3a222b8c63d027726d42b8813a936b26d42ab89cc953718f456e4a95834a00e2546c27f16792a260d68a890b3a1b046094a89835a167a4bac633136915ae4ba856b15a50f661ec85a717f12a1619f8341110129f61cb8a6a83fb0eac0fe816306b929ae0aa835d135f107420588d6933f18a4960899e934f0d6c1b1815111ad0d860148360934300a446b835c933f166435c9352931f015c01c4987834a244c4c2c3e303a925ce59782e292db10cc17580ad1c8d20e60aa841312f214dc2908838913b25b4366889d01a21b8a4b6c89d012e25ca45bc191038d227632188b7113925a601290f51e06257e209833f15312276321809711232904371481d95fa324c22f8e368edb375c1504543a5f230a2273cedd07ad0e4e46781ab0b3d0e3e06a827913b90d7e53a815a861717748b783f726c109ae2098ae8812f025c317841b06be0c2c3218637012e18bc2098e99169209ac5ba435f812e18bc20d830b0c8618dc04b862f08263a644c7430b91220a4e4e886e2812f18bc04b82930616433c12b835f151a09ac53e435f852615ac317830b219e095c04b92648617025c317835f0c6e190c1c78fd7150a0c2c535438f8c5e3f5c1af8637012e0e3c14990f315610e3e1af80970c8618bc185881c86bf025c317835f1fae2a221afc62f1fae025c1498a950a1e15ac2954293812e18bc14990cf04ae257c44e876d05270e3c14989ab0c6e269a149c38f0c5e025c273863712d20a4c4db839304ae0d7c287929489cf18bc04b8fd712d90e3e04b862f0db609ec5d1830b22de139c2a1838f1512190c535438f8c5e0c2c4c3862f17461b6c13d916f09ce150c4b680978c5e0d3404b8637071e433c11d898505262d0a4c2c62f16e60e3e1c780970c6e26141498b6e930b18bc36d85dd04f60c2c8b783f71d290e3e54d80970c6e18bc4c289a7219e096499085df004a1b6c13d916f07ee2d94469895311aa04c44cf89af13422e1c1c749859536025c31b89a70c8618bc18589849537025c54d876d8eda18bc5b9c5df0db609ec8b783f716ca0e543bc4a9b812e261c3b6c76d21a618dc4db49878c5e261c185c27b004a3b9c18549878c86261a04bc0971536227204bc097113b26ac44e855113752dbe87290e717b92d9e1a18f0496cb00945b1d1b516bf4c8412c80388617177436d916f0c4e11141854b5d87a20e125a1c6e321ce2d0a5aac0d501d2141a185c6db1dba49fc1854ae98bba109c5744645a2421912152c56305492d0e35686c906a22ac259ec9bf1c992ce6236828722dd2cbe96b82e6964b32546a381871b7922be20888ae9637102c47c48839106306a588d1ef09c22c4258bd07f07092c5610c81a319d908de11b8664962314748f6437386e60e2a57cc51d0d852ba641889528eff008c3bf437386760dcc0b9812506b92a660ab8a9895c30fdc9af4acb8b7a07fc2cf47ff86861ffc1d94ac78052076a561c0590a6d2ad655a895f0abe29f255ac55126b51abe3578b4318011abe2ab86ae954f102c01c4aa589d20c240754aa3883a234a317caa30c5e18f44e890e6954718bc31e8aa293a32a945fe855f13a12a962b8855713752a8e62590e1182d2a6e7458bc09533053c01c458b8a2e16b42c5420184f61b6c19d8393070e0e2c1008173024a3be2526c3f111b918be3178a4c912f)) (q (ReplayFast.packedGroup 6 0x2bfc4368c6a8a0b110c979857d08fa102426e916084b70e5c3b683971f5e0d6c3e389af002109264d3824904b62682233ce970dee0c4c33443c9892a413a1c7c9f915ce25fc2888ad8870f284c6138b1d0fd22bca1b9c95f15f50d3e1c382ab85060fb2130c35b053a0cfc140425d9d962d941f6424d9026061c68e41519c5236e470b8e5b1aa60aac68640318e2618d2010ccab1b1a37146868db90302218a008c39700420044130814b02aa0544764834f04ba375c04080d501a60cb41f684bf049a00c2130c397004200441b1936d127109762c08397004200440a88ec901020354069832d07da00c412b838e80633ebc76083d6804316040088373072e0084208892d04c100860088373072e0974068802100b610bc018803507f60f24233881887930e5c24183c90a0a0b121e4c02100b600441b9839704ba10bc1fc83f707f6034430e87bb1eee0f22282c02100220dcc1cb825d01a2120c02d842f07f20fdc1fd827f0396167c72785050e360f8c90045058b6a32a447a864307190f268418ca90b3226fa12ec25d02aa15ba010c01106e60e5c1b1814b004224b44574021872e26d4008897900420d8c0a5890f06b61b047d78ec106e610bc38d83f70f7612f47bb90830b323c040eb83eb05410dce008838f04ae00441c788391dbe23fc7d78175072e26d4519886b0a020dca1c7c83d08510dce4ca8b4f15921cc41afcb7d166613cc5b043159cd639e43268e1480230e5c0084157991a3202070c44b240101ee52d8a491452256c5228a42809b0ef44c6401d8cd20c548f340118022007440e80cf0a3e160429b814f009a00dc19f80e0809b004400e881d01a60cb408580cf0a3e160429b814f02e61fbc06b83ed04ca034403d810f01aa15746af83f7082643740d9815707ae0cf47608a25076e08ec151899b11ce0e342b484f109ea01345d341578022007440e80cf0a3e1604209853701a20cec3bf8818803b055c008862f136a007446f8faf06b63b041b190cf05421f1c19f858d11ae1c6c5fa8535064a0cb420785050f7500760088257048a0d7c3e3801d0a5e3f4a1afc011048a0dcc1af829f136a18bc0ab851f0aba17ac1e48763071e1bdc19e86192145266e3078a3116664b6c4fe48f5933632a422d8e3a8def451c33343c98bd600d47e9833b0efe24741bf83ed1d9618d21b9c9b501260fe42ae435f865a0c94141824504ae26d4008837309061f1c2ae803507ee103c1af83c9067a1b7448e43c984ae00440ab8325065a0dcc3e38245136a15741fb840f006a1c6c8a483c90a0b1bdc282435f91f62e3c1ae853506bd0dce1928283048a26d40ab837300211d8e14f87630c2e200a1b9cfd306e6053c5c6914911e92e3696f83cb165f3f1c1c2462f849e18ba54cc0d11c9d257e6348a1716421fa4619482f971a323a316c27b06e512067e7809a82af0044316835b067e0d8c0ab84811f5e3b0404d855d0a6a0fdc4af840f15321c6a342ca49145a293c52190c313d918b60088b2f0b02034412b882f017e32ac3428a230c592dc60688818965f00442c080d104ae09541228201105e2cbc04187c7090615741fb87bb0c3a2d3c5b08b81231e4b0a597c24504aa095c14183730f8e120c2ae83f706bf1eec1f5827f0c3903461af80d0890312040084a998a021eea401cb8507d91a16068868d1cf62dc4597455d91ae1a12297c40f10762a621afcb450ab901361c6880309ea14ba008c397002201341ad83630d761afc025835e90372fd447a4609851623ea2b4ce6f1b0a397431f86430a8a301a026c011072e15a40268257048a093c3044811921a3b94333401180220e5c150881104ae0e5c5cc41859be206146b64609885210bc1fc91e1006a17ac333830f0c1120460088397054215a4408839704aa091412785e5085e0fe4333803510361826160815b17dd00461cb80110ed90b6e4918d1101de340a008c39704ae15fc47f88191736095c192832d0ad200441ef857f043a182476581f324021c6c81987ba802315a45cd8325065a0e5c16d82570afe09fc30e8609002118763078994802315fc3dd8ebd0bca095c85186670c3a00448a446099eee17a44d190a28c0b2e7430286091c7d2e766f586031bed2e6e1418257072e0dcc5ccc57f11fe20625c9cd071bb60b4470449cb93ea09e4851849b01d5141628284dd134603744e54b8f8a0a1bdc7a384dd0c512e366f584591bdd2e2603b866291eb191475580770bd63afa322c6630cca024c071457b9c6635e41b48df28ad30e5c32285690af623d472746458c8a23fc2bf8557170f0e5c7274a33885614041fb87ba86eb3f4c1ba8a3325bd2e1606a80e504390b6e241833b15f9051616d814486e70cec36d838707a60cec36d8372849b265c1fc824d085d139e18a84e6801b00fc01e800c96e346f45b84b7b81ee085a5b9c2f30c9d266e4cd863f16df301c61385ad18b9266e60a8c350b5a31aa40ed1430102055c1b143c9903a0f222b7c40f133515762ae856f0aaa26f22aec9d30aba2ffa47ece4b1c821934702482f8a021fbc06780dd0a111fbe28f8537081e053c47e80e08ac7158c73d8e290d3a39ba1e4cc991c92116471e438d87920e32342ca9906b919161cb88ff0c8a2dcc5a7464596f623fc2bd8b6f0d0a0fb46de8b7f0cde39448908edd0c8a0c2472292790d22) (ReplayFast.packedGroup 6 0xa040aa81b707da346c37985370b36067c406852f071e0b143a780e102a106de14882c50816067c40687ed1c9d055603b8b88829f1afc35d8443004223ec559828304b9052e1cb801d00f6093c008835d1fa612044d7857c81c3155c32c860880ef0c9440140218c560fe4233401d803a01ec1cb8021029601dc1e591b706b61f140704077804205540a5801d00f609541278245072e18b42be819f036e009404b8a5700ee0ee41e98ee510ee07f4467814f070e1a3432c81cf1c320f8460541fd833e15f40e4c5b5072501de1cb862d02960d641278245039201dc4b441c981ca09dc44c4077858201da0dbc021072e055444e414f90e641542ad40bb962e0fb203bc2790d6e2e22014c5eb0c8a3afc34a402180f60074010839706b22bf44058127025601dc1e983b9033e15f43168257070e00a45c34077833e15f41cb862d06ea01ec1278e2f070a0a0c74b827707da1bcc5c480770b36393c04b81b68043008400e83cb1f9e053c03d8255049e09141cb8b8d05060b0a010c011082a004429a814f072e0074316807b04aa095c12283110d721adc01080bb07720f4c0fe8387081600e49be88ad039224f42f9891a8393274492c86ae8177053c03d8011072e02ec06780d9043a0aac44c4021803a053c0088021004a02ee2058a56804300740a7853500f6093c12a83110d8a1ae400883970c5a04e4122802107a607f405d41b785ee196473c40bb870e0722010c6b90176243c20581b70072033c06c821d02e611bc0104311872e18b403d8359002209e41e9817307160a1c18880cf01ba141c37c4311848a2472187c4950ccd07261dc86df05ee21dc37681c884f30d3c83f83888053025c13c827f10a1007603d824f090209141b18029003a0d6436e9004840f17ac3308667061e1bda100c479053d00763e3807b06c6217c0a58011040e0d64122824f04aa0e5c2f3801d00320d6c80286b9132e198430c89f500fe0a7a00ec07b04aa09143e383630296217c0088443040e093c1cb801d0a460dcc2048201070e072c1f68b4309ce0f5c188899e870f229c2cd4201870e2d0c2ad401d80220d8c461839700f6095412283590f8e052c42f819f0afa120c2f382070272093c2da801d0402147c17b8e271cee401434d86b91cf21864273880d0a5e15bc56f401d88860e1c77289970dee03945f5801c870f0fb410c821b13ea272c314436380f609541b1815b024e081c1ac8257049e0e5c1c383cf1db6049c095918d106d0f3e12e92bf0de609941f6438786c60e5c0cf857d0b6a0e1c1c9c2f71c990e1e1b1807b04ae0e5c0cf857d1c9e2a6c44843638f8e01ec12283970022053c20584d485870fb491680e10de62e142ad82c281c303841f6427fa4b228544f08bdb0a2230b20e4ca1d16fe07245da42618cb219e2103c7c700f60d64122801105220c941968283040e052c42f827f06b603ac220826108fa247406092b486b706841ad427f8f8e01ec103885f0022230c141829104ae093c1cb848306c6067c72783eb04fe14bc1b99109101a25f44bd863d12ed0dce29181a309262b72130c26100210d8e008820704c3230c2be425b87d6075a103c07b065a0a443e3824504ae093c12a839704b623342ae876f0256049c103826124020f7c48684df09ca168418a4181993237040c08d7a862b15f40cf8a8c84c301ec8a482070f8e096c466812702560e5c12782570ede091412a855d05060cb41928291027208ec008857d033e393c8408261062a46ec82985a0862b049c095844501d6167c95f855704fa081413f880d12f909860cf857d0f860c549868260862b16d42ab837305ee0c521adc3cf2401081e03d87c704b623340938397049e095c3b7824504aa1574192829100220d6c23e8431096e13f41c983e107d616d4103435b80f61f1c12d8245072e09542ae857c867f0cfc1ad8631254a150a1adc3d9185e1694607433f867e18c4441433f87b2310213cca1917c630d44f388211891098613088a110a214c4988838684c3259429885f917ad096e03d8255002200d4205815a80f714141cb836306b61aec35f833f1f5e1f1c130887b002201f403f83411d8201ec14c825b118610cc93182e303a2492474183ed1396163c10285070ab615f40cf82791c9d0bde5e383ef1662201213cce451c9a386c34f838c80f714141cb836306b61aec35f833f1f5e1f1c130887b002201fc3608ec104b60a6403d82790502185c07280e907da16f4845859a84f31b0413c844325e6102456e80eb05ee13a42cc43139d0a073c249407b872e3b0428282991d2e004412d88c306b6067c2be8faf04c201f43e38a85067e0d0403d82810ad20c4c322407b872e3b0414c8e9706c60d6c35d86bf067e3ebc3e3887b002201fc1a0844325e6187476e84e704020fb46998c0500f518764e58da704320fb45f5881103ae125474246098fe20652282c01104b6230c1cb835b04c20d8c35d86bf067e3ebc3e3887b0a0a18242be819f1c9e155c4b4456f9b4a2b5a2b4c19f0afa1a342da856f033e15f434685688c1300441cb835b04c20d8c35d86bf067e3ebc3e3887b0a0a3b0419283270b1b0b045c4456f8aae19644288bc71cf115a673d89650cb11416221860884c30e5c1508011072e0d6c7d787c7064a096c46189a70a0a0982297c5b51679147e52c8c671646))) (q (q (ReplayFast.packedGroup 6 0x43742d190550cd2147c1d286c50dda2c9a1d1c3d307724d9c36d827b0bca4bf4197801d0fda21340c8866b0fd60e8c59392f7161d18b628e8825084618b40144825904a15741938adc904b17c4316856310421fb41c2841d034e2092426c27b1262212635e8905108f3f1c1c3483da4fe13a4271859914c205cc399462d84f61b6c347862d150e3f1c2cd40298052200a41cc0bf0b020344408877f0bda1ae440185b505ee39da412c273154d1d8e5c48763052d208605f858101a214041228e6e805346340d38028903b1af436092fc8ac73f1c2b187ec9023103c21188f8849b1b6c3bf827b049a20443f38bcd00720fdc47d481393a63dd44de47e7868e04943f34811803e2b0c3608bcc901b2b6c5bc480b957218c4557480586864332313caa9246e2a2a277c5e50c4d09161228c4909de2df211cc2430471200e87691a70416463437a81ff00351fbe1f78c648fd31fa48cf8a528fdb14741c347eb96323dbc554414f829e31a23f4d1a1233e2aba130c2610c951f9e13d92ec874b0a8c74b895707490a9687d8581083a102c23c8825007108f6152823c80af015c13146278db609ec4fa86268ec7016c3b1440188024bb23f0c9f50cc51f1e17282eb0226375a3e2c27304860a623e1c2b52589019e05680668f7b09ec36d83ed0d1e29c491747bb909a0c6a172c09105c91dfe019834504e62f323bac423081e19e23b6c1a5076d1d8e116826286b30d6433044ff834a19121cfc4ff0d7a0e7a2adca610ab51d6e0a98b5685373c040eb8eeb085a0a6a08bc07f022d163e2c7889e81833b740609279151d1cc68f08663057e00e224ac9f5092913fe24b8a38822f02a419684ff022d125633186611ace12521cfc497234e4ba4544839e8e37049402346f793522432345c7bd074119e633c891282f344640bc834b076519e615f892485271f8431e8a410fc218f41494667882a160495946658cd61f2a2b9c49704421f5c35e857281570ae486688bd01562432328c3a10cd61faa325c5e512a518de2e986368c5f15ac317864b21ce15ac09d862f8c5e194432dc63d13a1194677f86af0c5d18de11f85f48c5f1b9404b863d21ce18bc5808a1b199e27a2317c01d157518b61ca827b0d1e29c47c8462b812e3bfa181c94b241e0c0a187c5eb061d08c600e82308b8703fc3ba406b812201aa2adc8690ab515ce2e185728c3b079c471461581ae213a058c08f0161044e20581128c1307cc8f745e7a3be0f1c770808d015a163c48688bd0d7e038c0d290f08b1f0ae43eb83b52142138c490456f857243443ad89f5171115ae2b5841b033e21aa2b5cb4510d50abe07a82ae8ad319ac8ae4067803e054c033437586860f2c885850b06e9158e10191ee8abf0f2c88582bf1299157610c902e8a87107c20689128a5f23e401c8535130d147e8b3922117ea0fb21fec2b907f914469bb8055078d14162ac934a89cf2e2c04e8a3a89ab211c87782c101d21c4a24cc0d30ca1119e2338cee892b12440754493a3763b5433243f387e62372029c0530ad5120e2808e4488832e942208b8a89030a8c23f904e88df290c04e8b9688cf25544ac855f147d11062a68b968557019c1558578880304945e643ef988e2e021f2c58115310f5e4c886f885870b0c4f343cf8b1a03a4018439784e609dc2c64393980e2f5c8838c3a871f45d4639438d8cc619942f584a0871721546968c8502fa35821c4c09711390dd659783b286e7191404880e3132600e21b1c0970dc10d7e04b8a5e86bb174c30a435989d218d2155c05505550d3e151933c8683175c329433f815a0baa14dc9f50cc109d613a829a862f278c4f3866f13d5093629b86b91455055e126815718ed0c560d58136805317b4071802901221912188c4011d7e22a2163c869119e166a155c2ab00cd0b0e4f0867113d50aae05c80d31e0109fe0d48523093e167a13cc6310fcd09862f583e5061d097606a80d70d2900a634680e30cb6036c0144257982616f212ac8c717a9093e9ba82e2848b39f41af420793ce4abc4f040e181c221420fec63113cd059e0b38c14836f17ac2c641558c62294a0a8c9bd13a62cb44d6414fa69231120a5c6591ca9038656986370c7a314a03dc33f071901de04b86de8043098443b401d872e00741ae834100f6093c7e9848104aa235c3608bef00422d0c03b80e107f21662070cbeb130901de1cb801d1fa601ec127835d0902095446b83f7072e00741ae802107562fbc7e98b65002201ec127848104aa235c1228ee500ee40b430b8b4307720d0436082570c8a03842cd82010a6e067c727855710a209fc28f40e1872e004403d8255003a3f4c5f7835d049e120446b8341048a00847728b6500ee40b432283ab140e2d0c24186c1052226bc2be831508fa21242d0407796ca1afc35d844325e62acc34583f90ded00861cb801d1fa6120c008835d068201ec127848104aa235c3608bef04ae091403b8a6b0afa00842be80e107da086410d814b058e1a340a780e9062e0a1c37c840916a9053e346819f0afa0a040758409101a02e403384990b32420c2b18af515e2356457f414b840e127c24a80b900cd038614181b680431afc35d844300424bcc47d8ab309ba0a1c23e4077872e00747e9848300220d741a0807b049e120412a88d70d7e1b045f78257048a01dc160814b029e) (ReplayFast.packedGroup 6 0x351c895811b22d901ee1ca824d04aa38bc153827707da0d64165813701ce15740f981f905361a5496f8233060a1144150834505be2e243db8321012e01ec0a543219c7a394c6bd83211c861514586434584aa039c1ca855d07da09dc15382cb03e60a6c96f8233060a1a5471788db082a1282194c395068a156a119c2690a6e152c2058415065104de1268359072a09dc13983ed0542094409b823304360534075840b1d7d08ce76590070a6a1be209bc359072a0fb413b8255054e0a8412882690a6e102c2358415102e234c09b87590466086c44b80eb0b6a13041bb807b192e38cc6bc8e1d1a92341c0f68b7284673b2c379869506ee025c07086671676350c4058a7f046604f4318882a86ef38d470f8c991c7a394c6848d7b1a960bcc26881f10c9d0d661ca8273230e0a8212ac39507da114c7e3907f03ea05cc09883870b6a0d640cf857d1c9a38c470d8c951b56351c0f889bf111203e41798087007e05046888a81099a09521acc3951f8e0fb40fa817302620e1c2da8035003e41fc13b827306ca09a429b854b082a0a8413182cb065206ec0ec82df06b201ec7048e331b5a26946a4435986ca38d47058d4b134a36ba194c5b504123b2c3af84a10d2a2394194809700f60e92194ce351c3e32647248daf1ca6395c17a805d03d23ce2168cdeb09a237ca14bc385053a0a263b7817284df0e0c277424d872a160406882d103760ddc1e983cb103217fc36d827b0efe09bc1448dd706524bb41a381db049a475a144c3951b7a0c6c6f88c95052e03dc1938bf5112a381c2608288863707840ef8d771f8e36aa14bc36506b22e42137c3951be20f2c1e8836507be386c178826f1ebe1d9c14b8dd726da3b5a14bcdf11c360bc464a829701f20c6c16591472456307a1bbc3950e650b460688581072a0d941bb8dd71a0a1d541e883d3079642fc6de80f10ec617fc36d827b0efe37c416882cb064e386c17887ba85a30e541b282c11c0e2a0c7af87670fee386c1488dd91c9e0b4404b82368ec716045b84755872a03442c087338d1e20621bbc0d10b020e5440c83950db609ec548877f0d1e0ddc70392731dc90dde34783d3072a09ec6f88c9506ca3f347af8f290ece1bfc3998dbd108a351c3f383768e673cdc10e81051c361fdc682468f872a09ec6f886db0efe2a442ff83651c621a3c3de92ad1f8e0c9c5fa87551b561dc4703464b8b6a32444df8c971b7e36b48058d488b7330ec6288c5d180e4bbc62c455b8cce317209dc13b0c950d667e3855a85934dbc4f340059efa00142dc426184a615ac7bf83270d02493450182610aba02b4139827726ce233c1c382c9034e177c1ac80388ccf30ec6038a130a0a276a325cd13251e1b7a316c41b079d15e636d8ee704f6177497e455f872e2d742c643cfa19e177c20f840d082e091c48b855f079e1b6c13d87788abf15f40cf92df0abe06942da8578879f0e5c1e7858d119e03941e88847070915e609f815d0af1182636d827b0615156e7e081d488031b6c2004359893e0d642ad456f9d2637221ead309151d0ca67e081da814f0d0c86690f107aa17dc2b78329014d17de2f581a501c6205c05683c68b0f27b409e895a82ab055452c457985ee3542277c0270bde05ca1d1c4790a6d0d161a285f105ee16d420a83a2874b172c6268c49232630fa1d1c0bf06e716040688e76868b0f4c00e86db04f62a1c53884230ccd08de527895b041a27b20dbc2f706e500de1e980e7006e0c9c81781f51c5e00c201bc0e701ca1a5411b84a1006e06da11cc34505ee08e41dc837386e6313450e89eb1832156477e4373946a1bb211cc5f1068a20841b9832704720fb45c28ecb10c2498c11d8251154e00d425086350ba217da1b9c2f7068a00741b98397070a05cc01983ce86e717c42e887e90bee03844149193145d0d1613084ef00fe0cb4041429b8de61822100c3b9003a17c48c387e9054203841ef8c911025019e1e583d307c60e9436d827b0bca1de497e8373053500a6014806707960f4c2bc83b90be2208417b83e1040209cc1bf8379068a10743618b1b0ba211e49b585f6868b10744184201874610741008239868a08e2100c20116350e8e00e85f107461ccc11886c50dda296c55e8c6b166e3192118c41d04620a622bcc6db04f6179497e837304c316d417b826086e728f455142618a02091406885811cd9019e2f8806706e608643ad855d064e0e9413d8a91150e09821b9c06706e617c41d2c41510710dce36d85e5004e1a3a033c02906e6019c1d280e501ce1574193857903424b7a2bcc695046e128420e8037006a206a033c373003a17c405f87e926ae0c9c1f6821b00ce020496682a0874b00a41b985f110420bdc1d283ed041210742c3838504e62c6c2a585cb189a312461f8a350af1161e0b98fc10a4214dc23c854b0542172c11d8586874b0e9420e840b0cf10e961938373074a0e8c71783968af319c40ca43a5870a0e8e0dc8fc10af10dce36d827b15221a3c53881b902e6034c10c855d03ae122c19380b8805314741b984230052103c32543738c5a17c41d183d307a24d9c2b188210fda10740c881a701c60e9428f8b89056e156c82a83728a3f10741e987ed034e038c1e88669093a127c075803904e6147a334c35921b9147e00e807f0ec50e961e983b90a3a0c9c1ef8895093a)) (q (ReplayFast.packedGroup 6 0x4934285801f0afe23fc7278b53012e287c521895b242228ea00fc56b0051002600283950012007c371841b02ba0e240cf857d0081007e0048005072a00dc2bf88ff02ba007c1c48041872a09ec0e4896926ce177c1cb4037872a00dc04b83e4806f0014014c3950b0203442108021848a120a004c27b000a0e5400486e300420e241ca819f0afa18b44b44021800a106c004c005072a00242bf88ff1a8e00841ca8040804323fc2bf827b04ee09cc1ca813f005225a49b385df0b1a007e948826080130e542c080d121f6015a002c395000a00240cf857d003e475c0ae812b024a049c01b838507a6008202bc041039100de1ca828b0aba00867278097070e072200fc395049a00242be819f1a8e001403e8021003e0c9c1488dd91c9e025c0aa85b880430e540cf857d00521b6c51e827b0d1e1dfc46983d31092235200fc395049a00242be819f1a8e001400f80790042067c1ca857d07a600a403f83d101d6211c6bb80370083025c7274037872a067c2be802912d212740a8859902f6168c1d240298b6a39344df888902822a045e58a9f17a9008603c83ed070a05c47e381f5070e009c0e486c500ed007e1ca824d001215f40cf8d47000a01f413982871c9e025c09f801f07960de41bf8da10392233c44b837d12d1007e0dd819f072a15f46ec8e1b1c620fb417982091fbe34140e683a50b460b1c17b4009849a001403e8395003e28f413d88d30802002200fc24d000a0e54004801f064e0a2c01083e1070900867e3907f194a075c20a8e84803f0e541268005001200dc03e801f0f8a04ea00fc037003e0e54126800500f20a6400480bb07a60f441dc8b8d0462451c36280290fda147c41e81cf06be0082014c363072a052c03380290b7100de00f8395049a001400480bb07a63f0448283b9171a01f40ac816314ea1fb43628363036d007e1ca824d000a01fc004807d04e609dc1438831003e0f4c1e5837906fe03ac01b814d163600e41be831108f635c492487c703760e5434684eb0b6a0c4c020835f0cb101067108e0d1a16377c1778fde806f0f4c1e5839502c61fb401b84151a7500de3a792210401007e1398113072a0fb483f807d04e620c414383050de63b2c85f83710b36007c0329262803f4b7c13b82731d2e4b7c22883951c5e157c34a81b5006d002603e800904e601e41d1400990620e8a002c24d08a60e5400286db04f6020c3bf8327053a015c131841d00f500161268453072a0d9402083270012007c0cf857d192a01ec0ae81bb026a0f4c1ef8fc11b7a00146bb413582ba0e147e3907f0e3501ee0cf857d192a2e346a3803f00f60f7c6de8b25063623c40dd8303027d01ee6f88365070a38c47e38dab0ea6402c7038dbd17ea07d480a401f872a00245c68041049a007c1f08395065a0c9c1c28fc720fe049403d815303ae105405c407b872a182a00fc32d064e0e5400f807b07be086414b401f864e0e5400f83d307be0a7414482330fda06c40199186803f0c9c1ca83850ac6007c0fa8134803f05cc0199187053900260208327072a0a0c00f81390012067c2be8e4f1bb2025c1c9815582aa08fc4054009803e0104139824d072a07b496f83cb0ffe3f1c35b8181072a0c9c1ba83cb25be081c07381ad001218d2103c8950366127433441ed803e01041418273064e093474b8181065a0c9c1ca934103da0f4c10341ed865a0c9c9a081ed06be0e5411b80e10cce055445c880a846f370467b8236840f22540b18b11040318bc2da82f717261a120f6c305072a3cdc8458ecb0de641fc14d8eab08a238bc01b8663036b025c2548320803f01041418325064e0e541b2801f033e15f47278dd91a8e025c09f81bb026e2c9416283df04323f1c1c181731c6236ac09889a525be496c7034137a62e256a00fc04104e609341ca801f25be3f1c09b81a5083a2a9a09bd2df260a324431789db13ce17cc4f0401f808209cc1968327049a0e5400f83df1b4201ec648862f0402276a00fc041064e0cb4126801f07d601ee42181da803f01041938e9705060e5403d801f026a158c152851d068e0c5209ac3950b6a00dc04b8dc11932394c6a58187137d00de1ca814b065200da00fc24d00820c9c74b807b065a0e5400f8563192218bc4ad89db117225ba00fc395046606d40b9826f003e02d420a88090c5e08e4509407b864a0e5479b8ecb1c220a6c7558e2f0cc618bc0a54041872a010414f40798d722072020c07b07960934229839506ca3684020819f0afa32546bb807902ba06ec1f180051b7901e664a8e1b01f235dc09b82c5018e07bc03c8e4d0e0e099426d84e90ed2232c18f404184e6093402081350303054c09dc535163504d61ca81ed008201ec12683cb1b420dfc13983d307720c140b187ed0542015c40b8a750bde04d416f813b012e370464c8daf0302218c684413b8b6a0bdc6458206826b0b9c249853513a9010603d824d072a07b41e58da106fe0de41e983b9192204ec0ea856f04d214dc150846b026a225c10385b5012e010209dc395192208cc57c85d1054208ec10380970bea04ea119c1b50c9507b61f1807a82971a342da82f7029501ee1ca829f072a0fb4126845304ee095403d819f0afa38c470d8c951aee03e417981ed026e057410d81cb1b5615740758065010e13049678d04826f35dc64a8365058a) (q (ReplayFast.packedGroup 6 0xaac6f2810d191e04446dd80630536043c6f780d3050e0c0c7ca879105071c0c1414303855637940888dbb03ca0434647810f1bde131c14d80ed01ae19cc33b82730f221e9427b85b109560b7e2c1871284e70a6c0698f4d0e0620043d882731ad90a1e6dd8085021e37bc14d80d3018a1bfc14342ab810a018c0878def098e0a6c07682f50e821e343d9889303de0a5a13bc69f1be9031e0838103053d000e6f9800304ee37b41ff80c719ea041c6f282f505de37dc6f184bb1135031e6f9810f1bde131c14d80c70e1e1c543818797054e3794088810d1b76323c3d882ab030e34fa063cdf3000609dc6f683ff019e031c647810d021637946dd82f505de37dc6f1889b0cba12ac76c90872386371c69f92bf045a263a063c0c7021e37bc263829b01da0c0c6f281111b760b7c69f81870386411c3d8430385360a9c3c882f78e061eba16fc2771bda031c0878def098e0a6c07680d71b760aac37f87050e121e843a4879709ee13ec2558ea90b0616c433b91bb216637dc2018df10b2e2214163c1bf1b450aae036829b01a60b1c3d84277821e37bc263829b01a605b43c8878f0e061c341558de5020e04440868cf51b76323c25691c304ee1ec2163cfc10c350aae14d82f31bd20aac67a87af11d6323a155c29b020604146478dbb0fbe211430d90491a7d05b614d810f1bde03b427b84ad19ea041c0b68de48007043c6f78df3098e0a6c0058cf50206041c0828de502da323c02e8dbb021e37bc263829b01da1e3400188930c360aa67e38da2800701743c8878d0e0603140018072854f0a6c087816d1bdd002e0878def1be6131c14d80ed01ae02140058d6d00be07bc3d987210f1a1eac27b84ab095a37b475485830b5e14f403ad0b31be1002e0878def1be6131c14d80ed01ae0354067800b1b76042c7088c8f1bca00f403a87090f2e05b64558df480ff323c01e810f1bde131c14d932e801702140878def1be6131c14d80d502da1e0c062805d0002002c647810d1bca01fc6f684ad055e122416582d3059e19246e390c91bc501fe02e8c8f00fe3af20b6c29b021e37bc07680d70dfe1e3427b84ad1bda42cc75e8df108da323c01e816c8537043c6f780d708a60a6c6f88455206637aa152cd3f022a37b214dc0d72166043c6f78deb08ae37d214bcda31f8e35b2149cc8f1bd60a2e22f8df4822b06ec0df8da3024e4592087c10f022a0a7a144c61b030e3e4c69f4287991e36ec141c7b10c3609ce0c3827284ef186c139cfc11a7d09be6dd8c8f0c36061c7918d3e84d70764151929a84c7233c54e803884bb0e7c00c40c184ba0c24060425d88661c5c446420d85462ac2074c2b5057e0062018c01d155e00c413940b1a19a0ae485087d7061e0ed42718eab016101f615c90a10fae138c12e8eab12e500c6630820d00fa098c1918c3f04d62c7c158888d17560ed40d48c2d01d20ec435f8c6513ca00c462f4263841a31841358b1f00fa09dc346826f01a6039c0d08219187e1f745d5850709e6098a13cc4fd083226aa131c07d04d62c7c10681a1076a0ae41318e83187e0ecc3608af718ca19646fc8e5906d23624101892b1cea169c616426f841a09ac58f807d04de317c13bd0cd05721afc5c4426f84de31941068c6104d62c7c61f8d21185a28840d486c1070d09be1068c6104d62c7c03e826315ee11fc3eb87d318be30b461f8c650da6169c259420d84d62c7c1e6807d1252083415c8b890d7e0edc2fb826315ee0074557826f14290836632826315ee1b4c1dc827682c708340b1426b98ca30fc131826b15ed09de32f86ea80fb0074557807d04e728541318af704df333c4f0407d80fa2f6c00e8aaf04c62bdc45d89e084cb169c93685690dd101f6529801d155e098c57b827300fa0074557826304e22bda03eca53003a2abc1328bab187e098c57b8c5f00322c7c15490cb0322217409c807d03aa31842a582090b9d0996137826484e74b9c628426f987e098c57b8c6504d62c7c1cf8c2d13c2159c606426b8d2e3032132ca5318be006458f826315ee0cd48b483bd18c9098e00e89290011098600e869284bf165489642558a6a34ba126c08920dd092e21a824b05160a443028ddd1bea3edc72b424b9936180c64c42398cf6122211bcaff05262bc2119c5830b6908c69bc820084172eac5d991931769081e1a18c2b0403007400441ed843603aa0e7c1531061072674889ea836f0a8c56641b5840a21d20d6c5df084a0ae41e488bf015506064e28b7c82e3177c01582b907fa082c28841638aca43f20a5c14b16922d445a69285169d05562ef92eb1ecd052e0a58b51169a2d1c6ab8b4e82a31b6c135834320f9052e30491b504762b0400e8fff14d904ee22c800c826b1b8477f86c916e903ce12f824b0071003600680728177018c04584cb1ea101f687d85370a420aaa03dc47300ef08b400e826280cf43c435f822080cb19b413c4057847e0074531404181e6210201bc1011e1e3ec416584ab1d0900a639587770a8a13443e691ca804334d4644817d1ac9007e182815911a62992004c0050012106c1ca889d012e15f40cf857912d229bc1e740098012025c1ca83e480130e54004800500f2160406883950c1200840e489690bbe200a004c00500120a1c867801f0ad6106c13d8395033e15f44b4401f850e433c14583951bae) (ReplayFast.packedGroup 6 0x36ec2e284c7053603b402181c30082327c0504041800e043c6f780d7095612b43898dec801700046f9800301ae034c06a8861022233d46f2800b1a7e010439d804505960b3c0bd8de31b4607ac11a82c103820474810404580821c3c06980d501ae218467a810b191e00f4003810f1bde03b43df80a31bda12ac3894041801634fc06980d501ae218467a810b191e000c14d87030f6205f40228d6c8017001c0008df30896368c0f58003001608bc06980d501ae218467a80850216323c01e81111bca043c6f780011be6131c14d87af05b61c0417982f505de1c346f48df71bc60c341d482c10cba0b2c3df8dec8017034c06a80d710c233d4042810b191e00f40888de5021e37bc0008df3098e0a6c0768dc70f5e0b6c169870105ea0bbc3868df71bc61efc05182871bd9001e00080030d82160c2cd800b0376043c6f780011be6131c00180d302660eac0d88de9075e0d0c0f88de3000e33d40818107020a323c6f28dbb0fe617143a4826f16f5001e001800b037604cc06981b1075e378c04483ab1bd20be40008df303e20104647810b1b76070c0038d3e8083043c6f780011be6131c14d803d1245002e0878def000237cc001829b01da009c67a8085001636ec0858111191e379402e803d008201146b6807524d2368c0bd8059013e37a40b7870a80eb0bdc39d4059822237940858c8f00060a6c1d5817b03963e1c0be8d3e808b04bc9174041800237cc00181eb03de07c46d18d6d1bd20dec88c400b821e37bc0008df3098e000c07685c503ca002c6f4880f1ada01042d787a50f561cbc3a58ffd042634fc0c182731be101060008df301ae151429e80751bd5002e0008df3021e37bc0138cf5042a00046f981e5021e37bc2e28085098e0a6c07687430e961e843cb85b109ee1b9c2568df7224237b432e82f900161ecc0318dea804f043c6f780011be6131c00180ed0206041c0828c8f1bca36ec02e8027101e37a417982150e86224c1544027821e37bc0008df3020a36ec2e2810301da35b430d85bf0e8e1c0c0ad4007809608a2000c003050636ec052810f1bde03b402c8c8f021a040c0278de519ea02140008df1243637ac03184c5000e009c1398d3f03a6010c0bd809f0e1601fc3d98de905ea181c6fb4027850636ec02c8c8f009e040c67a80011be2001c23c810d00060a6c1f6880f1ada01044a340078006034c0dd81bf0386368c69f90910a6a0582000c059191e040c67a810d1bca000c1418dbb014a0a6c0878def01da034c2e38027037606fc08a8da31bda05ec1c884c3055e0e641d78001000e2fc46f14027804e0164647810319ea000c1418dbb014a043c6f7903d0e961e5c094804507ee0fe46f58ded095a2b42094c10f1bde009c1418dbb0006029481e87450e1a171c02c8c8f020633d40868de501da424c0508277095a0fe46f640a583c607846f4880f1ad901160818cf500061aec36080cf008a010c6e38d3f02521dea013c2831b76000c35f86bb01a6060c0138d6c80b30a0c6dd810f1bde034c0368289054a35b40f080591be2171c0ad87050e121d243cb8ff5014a37b408a836f19e904560e18114814b043c6f784c302d901be2d58da280b30a0c6dd82a51ada0784036828900ba000c0878def01da486c6f584c5014a041c6f280590e0621046f1823500de022c0438ded1b4604cc057406f800601b41418dbb243637ac05281071bca01741528d6d03c2043c6f784c501da0a2402c87031082378c11a86c101a60a9c6f480cb1bee0c341d4886f0266280403742a780da0a0c6dd921b1bd602940838de5021e37bc262828900ba254437f815a854b000c0978f9085130a0c00186bf0d76034c013861a8507035c78942778006035406782cb05a60b3c6e38de3045e016c45f82c082f7000c35f86bb0d82035416582cf1222378a0adcc8f00b30a6c7ce404180060104085817b1b7501060018c8f008205f469f812900b214d410d815a82f705ec69f8273803a04a412a4239898637b20dcc3e31bd1045608a8d3e836706cc6d140a599ea323c01e820904e6010438787470f0e0292063cda324a637b2052c10f1bde03b47678583014a12b46f685951b4606fc0ef8210814b03b406991c301421f04152407f87720fb2020cdbb0512323a001c6f50006043c6f78df30b8a36ec0858111053d000e6f980031bd6031c67a80a51b76042c020807f1bd901060858c8f007a08e40878def098e0a6c70181111bca042c647808500c6043c6f784c7053603b406b80d309560a1c6f183f905de128c32480411ea61d8438c8d7303d635b44808da280830b3c1778063055a447c10f8dc7132e0bdc02081eb03de368c0968d6c814b0214031810f1bde131c14d80ed03ca02942e18f5104e6323c08682771bc9029611c810f1bde131c14d8283191e04346f282f305de37a46f182a70f221e3c7a687850e1a02946f683f1095a232425284870a8a368c2c18d6d075a06e2052c0ed01aa197414390871b8e08b4864832b05960eb416380a4850f12ac1fc889a8507079411c866b021e37bc263829b01da035c13987910f4a13dc25584ad1bda0fe4389889b0b060be47f185b084e701b4104829b01a60a0a11cc063021e37bc263829b01da37dc1558de5022204346dd8c8f050e37b41f884ad09ee223c3c8878f04e61e1411c42879bee))))) (q (q (q (ReplayFast.packedGroup 6 0x12b4050870f0e4e05240768003000e34fc0218def1be237b42568033191e013c29480f501421c543cb84c3012a13dc2a690af1bd60fdc23691d08067118c08540279bde03d40038d3f0086000c00f8c8f004e37b48069134804f007c647854b1bde03d40038d3f00860254001817b1bd620bc09d810b1f0e1bfc380870909560b2c39587370e4a1e5c0a48529004e36ec02281151be6472c6b6922f1f8e00cc41b81311b4607ac0cc859b073205d49a34115800e000c07a809502f637ac09d87090f2e13141fc8093022a48cc0be404582f637ac2a584f3008a172a013cdef000e34fc0138df324663eec3ce8da2830b046c08e8296830711b475e417f8126001c69f804300061ec408584ab1d52097c0bec583005e368a022c0031f2a00a46dd80451ad905ee2358ebc814712dc051417594a21352013c0071a7e070c2e28026805f001c69f81c1023a1bfc38087370e1a066c0038d3f038200040f581e91be637a427088a310ca00ba022c4ad1bda024c0fa804482df000481c8ab72235056e0038d3f037a37c40ad815d191d05b68e18cf482d7000c184816181fa37920aec3f9009e11dc8e3415b800e34fc0ef85b71bde22146f988c51d4a37ac2c1845d0b5505662c18ea481fb03f41084133823615142d991ca8103013c040412f804a000427d88ab0d3237941368df68253001c69f8003040607e40ff8d6d1b76368c0de85be822b1384896873f095633d407a84f6807b000c229846d191e03ec01e41139d4e323a088c4ab097608e427b402781de000c3d880270e0a37cc3a48962805f378c0178de4821f07842df853f002a1d0a040c46d010104369198da282171ec40778f84818f2ad431340158eee1cac21c801502d500f625584bb1bda130c825402781fe000c01e87b10e021c143868749014244d43ab84ab018d001e0138df1000e067a065c00101960bcc6fb8a471bd1030e6478003201d009e2be80078006001c6f785351be2009c076898b018637ac1fb80071bde14d46f880270b82410c6f940ed88c237d2061c5351be2001c6f78455004e03b40a540279bea14d46f880071bde000c20a841b018611b401384450216171c2e08dbb1e2637ca085c9cd0cb6274a013cdf51be2000c37c83d7004e039c6f98fc10a7a35b2061c5351be2001c6f780031bd6030c076c53b0a7e37cc7c98d6c81a7034c4ec89da81a718cc0fe40c3933226cc27989ba814700040614007800e000405180c389ae141a051c0c308ee323c229800700021d746f585351be214a46f680a31be6136c28340a387e2000c29d84cf014636ec2238cf48187001c28040a388ba01fa04fc45d0a7e01fe7e887b080eb3efc6b6405988b637d2003c5290002001c6dd85351be23a9c20a84b7191e37b402c8deb09b2142202cc003000211741f884cf1d5e37ca013c9b712ea26f2003c415000614d425b8df11bda3fe429985991be6112c6d18585138226242aa89b08007000c6dd8059191e009c0038def2296000c6dd80071bde11d493d80031b7601646478d3f02fa35b40fa80dd0089016600380379d4e37ba003c03700b237ac0318007000636ec000821d03ba07cc0fc81f71b4637cc6f4808700ea1d3c83982cb10e2379203ac0591bd6000c6dd8001006e08740fa8d6d03f237cc2a281f31b46021c0fb8de903ba3b2c5c284c500c6001c2768c8f105e03ec0be8d3f088e0fac2558de50f460bcc6fb8f510d2a3d34061403780b237ac262800709da000c6dd81d1039a34fc6d18037191e20bc0be803f1ada01b40018dbb03ea07ac6f98f910262211c2da406d991e021c1f183eb1bd237941798922806f001c6eb8453000636ec02c83eb1bea36ec6f584c500c637940e68da3010e1a7c1f18de903d20bcc01b4059800e01642368dd680b3323c00380031b76000402c8d3f02fa062c6b68df103ea11ac90d81771f8e01e475e8df31b4616846f685851bea025c2328b5880b3074410e80e703ea42cc0c2405187be37a2003c0070006012e1f58dba808b08040bb40079bca33d407a8085000636ec000801d053e3acc0278df11bea277414c869f08da37ac03184c5000e35b40bf8d3f008a05640ae8033024e106c6d1918703ce0b2c78782f3037101160018dbb1d6637c40bf8d3f08da37ac26280631bea1a7c0128cf50396368c0f3828f1bc608b40898552800f0a7c00089dd1bca37d434f80031b763acc6f880070836154a003c0031b7607d4000821d19ea000c6dd829f000227746fa802520fe34fc02181f508da37ac2628de50d3e001c0dd8041095605cc0198113106d010607a87d90141009e6f88185031641fc69f40078002114c4ee40038002000c64780071ada060c01340078006323c00080071a7e0624013c00b1be1007e000800b88f2013c4e1829113b9001e0928f910006323c000804b010204942368deb1be63a9c23c8def1bea37c42e2853b02ea025c5ff400380da08240c68df1030e34fc30d801d024a0952000c0cf01a6000c35d800b1b76001c67a8103191e009c0dd8001030e09bc69f833b00a2007a000c00719ea040c64780011be6002c6dd81e5021e37bc2e2829b01da0fd2013c007004e33d2003c0011be6002c6dd810f1bde1714263829b01da010427b87930e9208540228d3f001636ec00380d3037606fc0d94045821e37bc0008df30016) (ReplayFast.packedGroup 6 0x7c647803f01ee01cc38487970dfe1cdc3958703001a37b490d8deb0996018c0458def004e33d402a804b1ada046c0f081690f66008c0ff82051b4637a41dd8ff2809737cc0138cf500aa02346f780450296486c6f5800d1bda132c1f88003000e34fc00f8c8f007e03dc03986ff0eee10ec36a87090f2e1c0c031854b0116080c01181df014a078c6d18de9025a44641c090050072087c8b986f0804702340068ded09960fc43bb843b00c6022c00087b305da032c0758de509d237dc12686731bc6008c27c4027800e34fc0e18026808b114c0068ded243637ac1f884cb00c6001c69f8003000211d423c8def191e37d407f803f00e6009406186ff0eee10ec3028a471bd2078c4a08de3003607fc1018da31ada06f491d4035804a000434f86991bca2a946fb402f959616d2011c4ab22a9003601180071a7e000c0178cf502f637ac0518def004e03d40e181c11b76368c7598c8f105e003437f80351ada00a409d4035825a48ba017c3f90046001c69f8003000212ec02a80b7037600bc647803f006a114c23a8def01f601cc3808725008a10c429481850291011600084bb22d64c7c0578045004600d422984751bde00bc0bd8deb191e03ec06187b5098a37d402a8001097602dc27084e31be629846fb86050c524d1c34c83d90c9219fa022c023006a000425d916b263e02bc00180071a7e00bc647803f08a611d46f780fb00e61bfc02a80b707f21cfc2518a61034e028201ac001097600d46f784d70a0500d600084bb22d6015405b83f9085610b42f88529000e34fc0178c8f007e06ec011817b1bd60b2c049800308b203ec03987010e4a1bec0a48119002603cc1208dc6805f00040058023800e00bc67a80350092008c25d846d009d008e0178cf5006a01240008023097602da011c04b1be637c46f5853b05a200d40038d3f0046368c08e802f19ea000c0dd84bb02ba37bc2e085410b0637d452886050c5226da01ac04b1be600bc67a847f000200d46f784d70089012e025802f097633d2050c6490376164c2708da30126001c00081d504fa07e41598de320d637a452383870719012e2708023005e33d4003800121623c4c0ea40458972141a011c02f19ea008c6f984e10b2a1cfa011c0231bde00bc67a8df108fe001c69f80030b8200d4050804b039a36ec0f283f901fe084c3a387430e961cbc3cd87970f4e35b40fd812d097601147ca80ed0126000407580ef0945012e0178cf508fe008c6f7804b006902860178cf508fe008c6f780350376012e25d909a806b323c07d80a0804700bc67a847f000212e40118df3006a06ec84d8c8f014203e407b804b1bc900d601a8597000200bc67a802302162e543c4410b800200bc67a89a30f1200d4000802f19ea008c6f984b909ae024c23f81cd14c236ec0f283f9094603bc64780f7014103be32482ed00923a1401c82cb0566087c45a8de3055a292c0b54035805e33d426b873e804712e42ca81ff04be0a5401a80230bd63c0405c8f6921a100be0178dbb021637cc086802f1b76001c69f81c3004e04740ef815b0e8a3a9439c896a805f37c404980071a7e000c08a8c8f026637ac22e87b101de368c0e0802f02b2009a077c47f022a03bc09dc2851be504ce23f811501de37cc647810d07fe001c69f81c1044a05fa08ac1831be2001c6f5815d1bde11546f58df1000e34fc0018def004e03d40dd81c11b463ad46b682851be6170429f811b098a07bc014860102661e343cc84fb250a15da085c47f01de001c69f81c302ba009a077cc8f01de02866f88ded000e34fc647803f0006028c6f784630b82131c03987db0dfe1c143a680a101db1ddc2e08ded0006137c2718deb1bee14ec34c84d30c1a1b842bb40a19be2028c6f785c1191e118c2638003000e34fc01f80730e121e5c27b84ab0e0a1d34389858321f601bc2148ebd1bd615ac29d857680df323c6f88def08c6001c69f8003007e01cc37f872b0f4e35b403787090f2e1704263847d025e37d2037c0071a7e07d40fd806f1b75010622f8033a43237aa013c0071a7e06146f780071a7e010c00180271be200cc1fc80450082323c08587b109561c0439281490a52028414e805b08fa10aa050c0071a7e010c0018def004e37c401980450082323c3d887010e4a051c1a681490a521bfc39b8f870596042c25583f90126137c9608ea9053a3f9c2fd829f0b06001c69f800117f603ac0ee8b5f0e2206ac6d140418066060c020404f87f2471475440419bde009c6f88033008a001c69f8043000637ac02084ab009e052439187290e6e1e7c0508df30a7617042ba40a187f2001c69f825f2482368c2c1879d0e2236ec0f481b8809f01042558def1bd613140138df1006601141fc8093000214a443c85f11bea013c050853b0a7e15446f98d6d09c20db410185df01d62fec6f288ab0d3e1e443d68646814337bc013803307f201042558529009e37d443c80a10d321a7c6fb8de509c6128c14890ce814337bc6f584c5004e37c4019804501ea000c27d87910f36155c2bb404f8a5237c42798552808337bc6f584c5004e37c4019804501ea001c69f80430006000405080410e1e1c547a687270f2e052427b8ad10b8215346dd8df3087a09f46fa869f0c0a0c246f2404588aa08946f54033804e37c46f780f5000e34fc02180031bda)) (q (ReplayFast.packedGroup 6 0x36ec0068ded0006007c7e3876500f2368c2d085851bea11944c4401f802a13946f9801b191e48646f780fb1bee13040038d3f007e00346f6808b000635b40f7801f1bca0bd47cb401f802a13946f98d6d03de006c64780fb1bee01740058dbb001a37b4045801f0e06113c028401f8036323c07d80071a7e00fc0018070803700540008080802b002c6dd801503ea001c0bb81731df200b400440159bd635b400d80150a7e007a00acdeb001a37b41f884cb1ada0054011843f004e1cb43c284890c9200a42ff868c805337ac0068ded07e2132c6b68023005210fa013c00d1bda37ac6b6802307e2132c21f80071a7e046c001800123961d4499c8df31b4637a40478a470051008e0038d3f001636ec001877d1d864ce40dc401b9ada37ac0068ded000e34fc0018c8f007e008c149801b1191008e64780151ada37ac2a28df30516002c6dd81f9000e34fc01f800d1bda37ac1f884cb0006008c6f780fb00e61bfc38487770f061e5c90987c1091213e433685831ed237da011c00b1b7607e4841401b8efa1e047618709017a2f9200acd6d003637bc2558deb0002005467a8023191e11dc55b8df303de002c6dd8023191e3acc6f8853f000e34fc0068ded00062f9439a878100b22322011c00d1bda000c011809f1be1008e0068ded000611d40b7828b00fd00566b6801b1bde12ac0068ded1bd6132c0058dbb000e34fc0018789039a368c0f383eb1bca3a9c647803f01f200546f884750a01005622e853f00e6005437f401b8956001c69f811b001a37b46f583f100c6002c6dd808b000600042568cf500aa1d7c8b587590376368c0f3801b01f604046478de51d660b741708df11bc6371c29f8ec7044640ea00dc1e7000e34fc08d8deb001636ec0068ded00361cb439787390176066c17685851be607e443084e91bee0bd417d8de505ba378a00dc1e709da001c69f800d1bda37ac265800b1b76000c5f2853f1be23acc647882f007e01b2005c01b004e33d4011800b00ba00da005c00b003637bc2e280ff001a37b40f2808b000600cc0628743042d00ce011804100662b846fb82f5007a3792019c0230036009c67a8deb0066375c4174033801a37b41f887031e9a006c6f780ff000e34fc001897100662e0c64740418036002c6f785c501fe07940018747042d00f618083e11bd1008e0218deb08a6006c0138cf5001637bc2e281e5000e34fc000846b08da37c46478023007a0102021c4530036009c67a800b1bde171407f81e5001a37b4001800107e2010c6f8853b12e21df47a687490f22012c81e404388a6006c0138cf5001637bc2e280ff03ca000c000847901861d1c3c8804b042501060dd90b0806f375c6474033801614ec00fc01f1be100a63028df48037006c7538c8f008237d200dc01b006e368c047802903f6044c0068ded001613340f280071a7e000c000805d007e03dc03986ff0e0a1ddc3c1819d0e920bb410980eb09ba13646fb8deb07e2232490985a50cf61232014c00b000e34fc0018d6d1d4e323c01f80f700e61bfc0148032806f002c0068ded000e34fc2c285ab0225008e01f83671eba3fd200dc0071a7e06ec0e1878919e9002e0068ded1be6002c26584c31bd623146f7400b801637c400d84531be64114027401b808637dc0118de903c6002c6f88df3001a37b404580071a7e000401b8c8f007e03dc1b380a10e0a0bcc17c87491bca006c022812919ea171c16e8ad51bdd00de75380071a7e37cc0218df70002008c6f480370146012417c801b03fe368c0de82031ada002c6f880031bde171c087808c814737cc031808d84ce37aa01bc0ff006d01266f980431bee13a40118de903c6002c6f8800d1bda022c0038d3f00021c7c3d987690e86011467a808d0092028c0dd81bd016a368c16581ff01d60c247d08de48147078c0068ded01161ecc3a1800301fa40f46f28def08ee17a2022c1e3000e34fc00181c30421010e0118de903c6002c6f88df3001a37b404580071a7e000c3358301008a33d402180f10386009c05180a1118a37ac03183f111ba42e4125874302c1028602e80a08147011467a8027001637c46f988c5009f01646f54045801637cc000804f08a601146f784db2399013e0118de90602078c0058df1001a37b404580071a7e013c647805d007e03dc050cf0b06cd013e0118de90602002c6f88df30002099c6f58063009e37bc26d84bd08ee140a027c1e3001a37b40458003000203fc2e392931e4a1e5c025c1bb022242c2011cdf3040a000401184db10ea378c0058df1001a37b44628deb07e237d4012845b148e20fc6fb87c91bce18146f2911d0d36465a011c00b1be237cc0068ded000e34fc00180011bde009c07f85c719ea02345238df70046323c01f846306ce1f6c37f87090d3a01547b187971bca044405c915500a60b2c6f18dc70446037a011c00b1be237bc0008df3004e33d40468a471bee01142e380231bd600346f683f11bea1a6488e8f4d0f221f92011c001011a291c6fb820509ca008c07582ed060e37943a0869d0f2a1ea434183f708da4172022cdf108a611548228dea804700340008ebb040a21d43e4400b9be60004011921b1bd6002c1458c8e804737cc02280071a7e000c000801f191e00fc07b80730e021c3401184db0a0612ac25e816c8047000c0038d3f1be6) (q (ReplayFast.packedGroup 6 0x3fc0d490f101f903fe0088a7313fa2d8407f813902862cfc87d854b0b9209142b9880c81ff0044539885d040e2b2207ecb7903022e0433785a3241a052a07dc349122903e613f88bf11a903de2a78bae81eb063c00440f19ece2c82077c23d08810106020805881db052c2d48b80812f3ffc5504085812e3bfc35786e4803f021400f40cd810a0332041c0851e71014e0428f108003177496986db236a2ce42068001004a107c4698e8d012e177423580ed16bd00062ee92d31746177436d84430c421de4000937916c500065d18621082e11a4235846d053a020c0298145000103b60988a75058a0022046c13d001101fe986803080fb19940184045808a002203cc079187101462ab805080f323dc6124051a6521b8201ec167046d00d600e80048037286450b866f1439002600489eb062e274c97b89bc801300244ed801d007a006c0aa807c8037274c03c894f0012276c028899d13ce006c867895b006a08ec9a6848105ad01e602882c913a600244ed899d003a00f401590cf047609641ab81390c7607240464051840e25f44f586d30012276c4e9801d00a2105c21088ff073e26b409f853080a327ac00489db0bbe272413284211359002600489ea80470ae42f28023011226e2004c01d0ffa0144004897c80a302144f385f1003a00f43fc80790bca00c403f82c32326496438e863700a101e603c807d0ca24c3a03cc01d0be201e411d9029026d01e600e807881bf46d401840d39b2e444449340cb82720032062d0df07a9030e0a688bf122a00e2042c085018a030c37040c5810a1b1c062801d10b5031604286cb0d9a219c90f80850d92234454880850d8e222a061c557010902f61298056811749440314089917a021e15c86f6810b241c04288ed010e022c8748942810b0214499893b1286022c0448654810b021440f8907017a0e7c45890c7127502f600e8857243e221a042c085003a215a042c087010a030c41990d5017a2302061c943120e022c04280891276430445880c30caa24ca061c087011215cc8658886817b022c0428089242e246496c8421116102ee048809301b6037441140b7a5aa0162010c38f004102d67c782ea809301244e440b1807222fc97d40a58f860062051c587143d02863f886d91831027e48683b28133007402c408d8b9a08240ed8081812a12d203fc0d313be275c02fc63d0061004e2d486d126ba01fc27984b325ee19c433a86770fa2162c37686970b9a15642aa83c1041e431c02f801303220e6c0df861d01464304286851908fe12342d0878b11d21c82009c07f09e612d42d4807f09e61b4425992f70cea19dc3e886ed0d2e17342ac83c1041e431c338855500be02040dd83990132027482d80a10026023404f80a30a72029484c8c831d4236ca052cd811d4231fa051c54907e61ad204fc5a90cee1b4435983370a9211c43dc408d8a360ce4091408183760e6425a809d037e36dc84c8d8700271cf479987610026048415683a680bf12ac0dd839922c61bd402f85bd09c2139404081bf09690206040808d213236d45268db0811b360c5268d7e810314fc7998db1023206c202fc4ab03fe080c0408d5d00be1f8c79981c70026048404e8622810306ec0de81bf0c3a34642038cd680ff01fc9ae85a90da21ba4282831680ff01fc977935d006216a436880810a0a162c4e44081a4ce209a03fd35d0a0a2672016c1a9005901f64c085571306260203ccfff007901d62d386ee80e7086c08b40378d9200da038d29d1571005e344801680db01b4031406f98562a54996406d830208c40378b79170219bc0368b6080df155c304813480db4bdc0a5406396d601b40318ac480db0d943078b6a80c718ac5b6405d816201f202ccaa9139e2aaa02bc32725be0f2c1ca83ed24c604140e6923480ab01544038b1880ab2c6404b9343161501461e186a2809f11bc505404b847e105c613404990fa283a022caa1141e333c572404395c62ffa019c0331451010609e8a10807f00fc4de89d3008216a44f54041807e274c2a585c9082a0b2201fc54b10d500f64b7855712c21b2c95b86de8007139c04e933a80030d947248c991c9e3424705800108c6000a01bc6cf0daa306201ac99d18f2253a019c05715e500b63e783b680530ac413c40279fde19f453e402393ea1f2a00fc6d10b52143c2a692c30a5a4d3c37486ed03c603fc26483010fc6151a00dc25302e1005615883cd07690036059826b05d1002e05682e6800f2f4c4e78bd48007407c3d740018002000c0038d3f001a37b40058dbb002a006c647803f003e114c23483f71bde37d407d802500e61c043928027095612b467a916b0ebe06ec02a87591b4604740a485290862008c98f8df304c600a2011c015003e11a46f7800d1bda009c2568cf500aa12ac0058dbb0eb2368c00d8c8f01f6008c2c2806e8053002c6dd80270956005400f84691bde00346f684ad19ea1d7c02a80030036323c22980071a7e00fc07d80730e021c940dd87591b4604740a487090f2e37d401284c3004637c400081f909ca03ac0978ecd05da153403a40278006006c647801f08a6001c69f803f002a11a46f780fb00e61c243cb800d1bda130c6fa80231be2002c6dd84f709f217046f981f90069008e00f846b0029007e00a83f7089213946f992191bde4d7c00d8c8f0016) (ReplayFast.packedGroup 6 0x1b44374866f18b1030600e808b1876284c5568009027a217457993450389029607e8b1c8117030c045801d0181022e48d80b3011600440648409018a0f9c05a8ac68117029458e8aad01163b42062c0a5163a246c1f483eb111a0a8c06281910192432c55640c98022102412440c587d602cc05a84330432246c23988cf070d029662e80b3187624fc05289da81832ab400480c10a3a2f5c9088c0681830024556891b018a2f5c0a080c9035224ac51c80c1002a247c13e8772818b30ec5d48c5901da031458e40c39876002448d80cb02162c7412e81a9003215b4930827f0185042e07e8c3a811702cc4ed813902822f5c20a808a81fb03f462e8af30d2e301a07ec91b040103e62d386ab267d03de2fb822081db03b42a587d10b46437423f87b881db147429b8a3702723b4455640cb97ae00745948aac81933b4458e40c598b2317448d80c118ae2ba460340c183520ae41da89a90c2a2432052c91b014a029e059803b018a06a400a891f0fba03ac1f1848f0fa502965eb816300fa284a051c4230a5d025e05980c50762163c0528028811716044f8408595f62c841de8c688107002403980a3027a4b9c4fb407380e60d5a040cc4d21b2311203ccb3700b101de97b8505003501ce42e803280a319bc34940458c72003201dc051186a01dc03c803b184e0074550823b01020b2c022832700e6017c318928715ca1b4c0418b130bce30cc337819500f1020e3698331077a0dac493868a80e701dc01d8c270476020402280731626179c6a08c3280e701e401d8c271a82467c6198073006101de03b8ae5003a025a03bc01d15423d9c589808111de011403b8c35003a2a8401d8c271ece2c4c8be8a9100bd020603c80450102006461a801d154200ec6138a49047e4414018835125ce1ab457290790cd60652040c01d154200ec6138a49047e2f1203bc0a7186500ee01d8253010630d4082803b803a2a84524803b162630d406f8155186500ee0228019186a01e401d8b9f00ee003427880850062020438e408580ee0074550803b11de46d4123823b04b205447ff8ae480ef011401d88ef14ba0afc20d854311022f241d6822b0cae2fca01dc03b1869012e297842e807700ec61384170076309c2108bc9001a03dc5f9403b80ee18fc00e800d15420214524804b00762f12039cc2317e64bdc34b866b20f22b9201dc08500ee18fc006805f008a23bc00c85e5002e01cc48684950342031407d84090075021602280b322f601dc31f800d00be01e4151808516260ae45668c32810b23bc0228399010a030492486291db211a45474085873201e40228017056e0acc042866b06564c3c5478ae508d21b6c13d904c810b01e483c8bf315ca1a5c611407780ee2c4c042808b1491021603b8b13008a4b3400e8085154101de0228077019202cc52491a1003a2a82064c0cb008a01e447788e1097e30cc07688f301920af406280ea819301e406588e118660f1c524807f0d460c6406440ed808a035407680e90bda0d2498e8b8881db3bac10d81a51abe076a065c07909da3a948bc86a1051a30cc33590a30061031610c928880ff19ac338807e80ef016c02285f100f223bc062801900ee0c3c33c88bf07720edc92c81a50062191433586eb0da62a4457240c591de01140598d4118660ae444f830f063222fc35190f10cd613fa042c0cb1da1020e8678c32809302144034045809201e436383630089012600e8aa101062c4c1998048810701e40418045079620146198c3506860ec4151866f0ca61aa40ca4083810630d2045c01d19b62a82041c0791492007455080450106309c1188c33000200c49c18b67162500061ca80010c11020e11f91051ece00c45488b12808b201c00e804480df177c2f085e3084e01ba040c6390c8600c202fc63100bd01f62b2806d8b4e0312035c6710d9e1bac35086e903e20d7435182fd0105018e3678926801b003403180850c1d018e2b5800d802229cc00689fd00c628c40358b3f011617c40a1885d00da2b22035c06314620044539806b160a03f40088a73021a01ac582800d13fa2de42108b3300fa2d640c9814a80fb2de40088a7300d62c140318a310a3a20b45f4406b802229cc00689fd00d601b407f8ac880d70044539818100c628c48d092e716d22a44564406396c22e040318b79001a27f40c0814b01da1b440098b0525de01f4374406382160602006c18116c20034582808100c62e040878b79003203e40598d4116d20c9c931888d04a201ac0888a910a262b22088c5a30b4e24ac5ac40f9801a2c14087801916f202045c08b6103022ccc4f28b5901f24854214410f8102018c0068b050302004453988a5040e2b2408792e71461043e15c85e7135208ec0119105006102060088a73010204345bc4081801a2c143248019252202040068b050c9200640c080f9244648941068b8081032d84599818116b227945c0400d83020044539800d146202040878b7901bf3d9c11d938301bd043e0088a73001a0204086c23104e22b22040c0fd146100360088a7306660d4c7b38139047600349318b33048a0202085cb8115d2052a082cf7f0d020d3c018408d811a0d5a07fcccf001103f666d806281f3052c07e83490d7e1aec36088a50b4606045b080ff035228e400a891f04fa122c07c8b8115d22de207ec14b0b46)))) (q (q (ReplayFast.packedGroup 6 0x2b4094811d02ea04b410f80e1057206fc35086110cd60c6400587f4815b0ae4059888d07c2060a032c0310056022c032812c814b00c420a8a23033a0732048c02d006206541a0402b805606a410d8dfb012213840fc86c103e207bc1d980f301620f8419f4091843606a448f8dfb013e3c4c360834b0692122c48781f8805708cc01586810122094c19380ac8057029412980bd064e25b4015802d25220594891821c82cb00ac948840d03fa17fc34684ed04a64614770931f0a86243430b84eb08da059210fc12d09e6047210ec15b02b204a4574815c815b0bac05682e3056a104c297421b835207ec065803b012610142b680b083f706a40fd42118bca04c40b8821108fe198433592f70259085e0b780ed024221b40b6405180a2035210ac11106a5084e0a280d5102a0452108c1311d0205c2107d115026d083609c81ab819214da0c4c189023a1694090405180a206aa006c4550019082e27a800c841310dc00642058aaa0032101c63f001907fe2c1852683fb160c253403b8b3600ea0fdc59d007507e62cf803a83ef125c01d41f5893a00ea0d1c1a3007507ce24f803a835f06bc01d41a9835200ea0f8c523007507be292803a83cb1b4495c4029811e00a2001c2cb0005077e9be873083073d042c740ab985602aa009c071021a004c02881ee8027004c08681e5029e077c335807f05460e8483c814a80270434009808b0596060c018805f00d5077e02c81df0219079608681e503df05a497b805883cb19ac3e580508027004c0b0810d00b201c4279816903c300242ac934e835b29bc016401380e2043402c801303c200b2009d291011a04340c28071035a053c0098058838f01640e385a902d1071e0388059232600c42f281c70076147440141c7882a003427a859102d106ae086802d029e21b40a581ab005a071c0f241eba36a00c20e3c02d035600040e341e989e605820f3c581102107963248051068200c2009c01302d10786574816880bb00c42b0805c83bf4bdc0b441dd882a0034210863f011506ce0ad81290b524bdc57481b30cd61f2c01641d38842022a0e8c1950d1a073605f8e668397428c01841c98232051c1de810e838f257404541c5828a002490880ec8383063c004411186660cc408841bf86961db20decb770019069e0d3803a83731a1c01d40a59efe00c2024c0490149022e024808a810701240414073809201ca021c04900850206024808080ff012403f4077809201da06fc04901bd0416024810480830124020401b8092006a004c049001100f6024803c8143012405040b7809202da019c0490065013e024804e800701240014031809200c20d9c049041506c602487ee835701245a541a1809220a20cec04907dd066e024824483330124485413f809204fa0cac0490cb1064e02482fe831b01245a0418b8092089a0c4c0492661061e02488b2830b012442c41838092214a0c0c049120505fe024890882fb012446c417b809224f20bbc049126d05d6024894482e701245e14171809230520b7c04915bd05b60248b0e82d701245ff416980922a5a0b3c0491715058e0248ace82c3012453d415d80922e5a0adc049176505660248ba482a701244ff4151809228620a7c04914cd052e0248a6282930124545414780922b5a0a2c049147504ee0248a58826f012452741358092296a099c049106904c60248c48825f0124576412d809231aa094c0491769048e0248b268243012460c411d8092313208dc049160504660248be6822f01245834115809228b2089c049164504460248abe821f0124584410d80922af2085c049145103fe0248afe81fb01244fd40f180922872076c049148503560248a1e811b01244f940858092282a03ec04913ed01a60248a04809701245f1402d809203b4024804b176200b46228c6924de002463384f316563042025c049010a02340599291005a00ec6228c69126a0c9c93180b500120944034807d0096103c5ef408d809200743498a1701fe012457d92df03223114024802d01aa00ea034c049005a00ec0428c69082a31145ef807d02c6285a016c26100920214078802d011a002450b813d10ba01a2046c049005a285c00e869304760232034c05715f500b602480f1010a3114016831d015a1a4c87b815300122f7c87f8c10805b01240788085126a01a40168a39056a233a034c049010a03c40d4801500d21a442d1891f18ce31a449a84e104fa027c3ee92c123264bcc01840f1809203b60768bdf1642002440a826081db01246338c451822053c0768bb10fa2156400440ed8092053c6228c67082a034453c800c810b012400e869314aa0214045823f01da03c2042c04901da31a4608814f0da203f404286ec81fb01246088c4518d2319c9778001006103b602480ed188903d602480fe81db081c0248afb0032285c608801d01ea1a4a06acf81182101460248abd00a201c2065ca610075032628e803a80f701ec1b040c58bca4df406a80e5057a1f82051c40f014500a60d081a50166223405a80288187166401d40c1a3de00ea052caff15f62794567408b9876029404580c10075022e0458a1318ba301c2d6820715e61b4437683b91de206449008aad199e276a045c9db180e022c5b780c318ba246c61d80cb165646741dc8c590eea13cc5d440c3980e315c0608b6f18ba) (ReplayFast.packedGroup 6 0xa8c1d7806480af0d241a586c10d0249341d780af03f1014e00e80572052014c0988171001601dc004405380ae40a40168053236a022c2ea866f12ba0a8c069910b014101864a492f70109014e016800b059600c4029808b00c2011420b841f069e093a030c02d0cde1a8c18c807b05c5014e01885d70cde017c031864122fa24bc351861300c20bc49b18101098a1d9c0298f5f078a47c202bc01300ae027a051c12102321b5c883409f8016026607880f50235025e0649318811f059c0a1815281131ac419786ad0662034c08d40878276082c09b407b85460242037c07b02a201bc09d808b010e044c103809e810f04ec66d808a80f7021c03d808a810f003c0898cdb027501ee0078155022501be11880f501fd019e1d0930f054601fa024d0cf04764d3424092da808f083c0ac402981fa050c087401980ce016200ac02502f60e740bf400f80920054023800f0322021a00ac011002a08ec00585fd0d7e01ba00ac01d001e0644024818914d2016400a81688023002c00c80110092003c0c48191227e011c20a802903ba084405f4029802201240c4800f032244fc023841504660dca008c029040e00440b1816f01fe13cc0f0811a80db15640044029840e04bc008c08b01124b9c04c8097002201b401480090b4a0074595806783d201c2014c00b0032023c01481848023002c00c8067082a00440e3810c80533f3c19e81a9005203ec03d83b6813f4b9c07f4097803a05a2044c00b026e012409a85a7011205142ec800e811f06a42b6809e8113002c00c8089001204dc0c98133026a025c047809f835200a407d8a9324c1025e04b81a90ad9025e00581350112002409b8193011f169c59580ec8113002c09d8019040e042c09b81330092003c09a85a7034a1b4c62a86e9006219ac2f280c5002e077c015875a808f022402380308113012c08c86cf0111011e00580190bca046402480070b4e002c00c804708fe198433586e90dde339436983b903223fb40a340478092046400385a7008d022600380490232169c8c84067801e06440248067010e001a033c1910092019c08c8087831244fa033c06d0092019c0258d9f0011019e02485a700160064103819100ce051c36986e921d201e6335867108fe072a036c01d009204340a480590bb6003a024c1a90091019e0c891770351003e96f800b003203ec024800f01ae019c0ea848b19da01e41d983dd0016006400b806d0466062436e8087029a15f40cf8e4c810f00e41fd837c80f3005c018800b00da22fc204841100eb02fc8cf808a80cf002c036807501ce4b7c00c806701f601240dd839907c60fac1f483b302f21afc330868909d20a040c48d791c3a38cc6d6857b023e0bcc7c6407581ae002c00c8491093633b41f1856d0cf1011e0c58588801f002c036801900ce00ac0eb8047001e012405482de808f0124119800b0032019c036802b03aa122c0eb80fb009201d40838103008e0f7403c81cf02560fec0ff40798016006403388230752122c0ea804900da01e409280090312322a03cc37d01c618d4330861f053d011e005806d0032019c01581d703aa122c03a8109015203ec024920107660d2c0c480470a6a2c6c0cd80d11cd901d6005806d0032019c07580b9013e0d6c1a588bf081e057a036c0bb003101260248093019e036406d80dd077e07ea024c00b0032019c02481f503f607e4274884a80cf359c1db83b50d7e4dc2024c00b003200a407d802b0916244c45f8039076e032c37a81b4805708640f6402983e207cc0fc4023826201e409b401583223e040d4400b805206a400580b304b6339c053400b805206a400592df0fe201241dc8015166a07ea00ac02903520054015802d001611fc04992c124f24b8c01880230d721af43124049805600b401481a900163d041d986c103f2008c23f92e3006100ae01481a90572019c1da809303ea021a014c00b0052012401582b921e20ed435f83b921a204c43358074805700b40368049001604c40ad84850056022c2ea932b017901b6024802902f6028a024c029009202cc12d8ce701450126005802b01160124016866f00da1fec0ac406d805a27940ae89e50365012601482b921e202ec1da86bf011100a60058191005204c40248159016200b415c807f188605aa024c029064e002c098802b011602b444681b7005900a6015808b001601b400e8013012e00b42ea8049016600a415a92c507c202d2014c02b0116002c0c8806d003a004c04b802d0baa012404780e901ee35041018327005103de2d3913f009503a620a81e6809300b40248331017a27943378c4302b902f60f28170812f002c0c880bd001606441dc80f880db01b40c8808f001643a4058847f01ee00b2036c08f00da025c0d9815c812f105488580e903cd01b61a181a50322023c005802b01160594056802d0796025c036804b04063502036d24500d905962d3913f02cd02f63eb847f21d102c624290e9256205aa005c165030602f4005817500461b040f881ef076602c4239848b0dfa0f6c1ef82a08047005448f802303f200ec960927909c24bcc12b419d8242028495c41838352059605e8129043e002408e81891656048205ec17501460644053811d1f020482051c0b3003a1f740ec825b07c602d41d9834b014634ba032ca7703f1002e032802d0056)) (q (ReplayFast.packedGroup 6 0x3c0018049083600340258041009e04d451380f0809f06f402784b4809704b40b881bd0261012601e801d001e011e00080568083011c4a4403d802e0074007800100e2043402c80d5011a0584024804a802f007400180170082074a00bc003082a00d435d801d002e00f4045805d1eea4bdc10292c3037a0ee40f1808704160ec40bb81a10546033416a405d803a00f4045800302d205c4076823f03ba17e201ec4210005005e0018415001600740868121025a04d4102820b03ba074c00192f5005a005c2e4818900790106001841500b204dc0cc91a0806b007401a800f00020104025c00900ae012c02c40578106022a025c1690a0a0232020c001003a010201ac00b00061774210803500960964123841b0826066c185800d00ae05d441888bf0d85015e0078003096a013c257847f00ae00b49bc90ef106222fc30c40578cde2ba40238060809746d40054035803a003c0008171026201c407f81c102a100061038000804b08142e44001803a00d401280190002022c45c8193064e339c1004025872a00d400586db00060094064804b00ae0114003802f25ca13a4016887f11f9015e0498200809703243b5850122c62d5424c8269008a03040938d5f134500961ca8189046608040128e52800300040054035801600040018415107600d2021c1891cfd010604c810c806f027437486ed25b60b641e2864d019a12c2018c12902ba05640b18697022d00a60218168801b04a40ae81bd02b1002e005802d0062007401b800d00ae152c02e8041009605f40ae817101da0804279806300510106005801d006e06540048031005a175c0bf81370402482c02a800f008202da025c01d0016003401b80570a960654004809100be4bdc025405fa5564bdc0c6800f01e101760b4810d00b200649a740578d1a065402b800900620174233805f02d2156402c405f80be00c202ec05d1ce200640c9805f8006106c838808a80bb000c8b18e79031206e202bc501033616040688e70801b000c20a8581001900de0058195005a00c401b85d7000606242d18967008900de00e8013001606543468009000600dc0ba8121023a04b4100855900461f440949291014900de0058195260600c2011c121023a03c40c7811a801b06543468031000610542078421089a022c05f81d11cf608240d8800d00f5002e01880030016106c04585d3003a105402b8067006e008c098807125ee3dd433583b921424cdc09d4023806e003c001800b082a106c045801d00ce015c018805d25de008a01bc0030016105420d808b003a00c401b805f00da006459b819280bf01bc03840378006002c20a841b0116019c02b80bb006e04c40898697006a03fa01bc2cb00ae00c401b86710dd200c402b80030016106c045805f082a019c2d4818100d501b6001800b0836022c02f80570e3a00c202bc01d0016000c20d841500ea0c9c094821f025a0384090810d0062022c2e98037220a08ec02b926305c6048c04a82a31fd612c4865850d0a2e01b203ac0e1021a022c8d0813480cf00c40ae816b02e20484279805f0e39010e086805902961a5c0a7403d819207dc01780748017000c0058067089a20ec004858101a2080421080bf15d600f4021820b017e022c01880770dea3abc72f81b1041201ee146817080ef02fc018800300ea062473281b10412464c0b8407583ee0112005c067089a00c42c080d10a02066c72e81b10412002c0b840678062000c209840b00e9012e10f8128808b032406140299ffe05ba00dc0f100fa2522002c005026d001e0728ef6800b16a40764003800600740a481690a1e031c2954003800a000c02280550052025c0874003840e00140018007129249740974011a5a2014a001c067005a000c103804b0142004400d808915d219bc0b986e90286169c034c3550476014a033c0050006081c02582b90142004403f92f70dd205cc04285a70286495c0294003838a000c11f808b0476001402590cf005a01a4033894915d203c2033c069000608ec11f808b011e019a034c003047608fc045800500ce02140a1807a80cf012c003817302324bbc0f54003813e00140258067000e01a40b9811925de2ba497b8031005a19ac54885e5028e0cc41aa8003214611fc74081f6800700141a6804b000601dc86089ef05ad027e0228055021e001404f4045800a0d3409f8ed0802300141a680a2801719c40224005801200440058005014d019e5778008800b4624008832705ca002c033834d05c60a8c81a8009102a00140e44067809604140d6401f823a019c0974011801e0d340258011003e08ec867802d0012084c06f80a7821e0504965401f801e029a008c011003e029e0048aef1ece043a00fc011011608fc08a8135028a04dc40a801f01d901f603e80850d2e03f2025c0a9001e054402580a702e102a6025812d022604c400e8071102a007c0b840a7832e002200fc697003d027e0148097a20e05b2047c143259101ee0cf923e80ef059c077808f0a5901b60c8847f03f1019603687d0808b066c02286a0807f04e401f40638cda4cf416686a4807f018c09c80c90356152c01f819b096a12bc0e1847f129215c4061406389e6173c4e3809680af17d42dd86a68037002c00d806101e1005600a8186807707e41b6803a80a70c9c02991df005a015c04582e30d82) (q (ReplayFast.packedGroup 5 0x624005811d001204b2005c001000a000c003800b009a04ba005c189004a082c50680fe800b000c0038189000a044c02a816d0013082c0124003801600240038189000a0004108800d00060484992816e800700040018415001600240038005031200c4108800d00ca007a006c18900aa05b409192f700f239fa004c003082a001c0028001003a00b400480130836022c2ea8111005a06240188015090a0204690819c801300b40c48031090a39fc10b4007800a000400e8003001e001c004802d00a2106c045913d006608fc08a80ed026e1a5c09a40098006003c20a8011083a001c00680050002026c0048aa6801b069c0a692608013000c0048139003a003c20d8007000a000403980288013003c00180c90a6e11e4008841d000e105493081a304d20014000809b0012009c005801d001a0aec0fa802b01d600840ed81570032041c037869f0715001e0088003001e1074005801702721f54205801b001a001c0118038800f069c065891f000e0752011c327056e090c171401b8006003c06480170272102c008820d08f21f5420a800b0836022c20e802d0076069c01c913d04760c9c13a4017800a00740008215002500460028001003a00440098009003604f410a40118006003c20d80050002007402b8028800f001c13e400f8002000c0648005003a00a458a8214801b032402292e5005d0016000800b003a000c0028013001a105441d800f002e00440294017805a000c20a80a10842022c2ea80150112080c50486b50a2e048200ac12d02e22d6c07f401184761084016913d0115003e2f282b901560c3c21188be801b0044002800b0bca088423f87cb0cd602ec00785110002028400b812100860074002801300020284008800f0a2202ec00585e504421f2c3358015002e046c198811d0242008c0068128802f1ba43758189077207cc866805b117d00563e5866b025a05c497b8130802300b400e80050026000400b801502e203fc198801123ee056a008c01d0022004a00ac0170006028433780150dd2168c0c48045018206bc029847f1e2e022c20980f2802f003c090811d025a04a40118089001a06247ed400d801e000c01f8068800b003c000801d000600d435c8017007a00b4002810d024204740968129026a008c078934d013a11fc24281f9007e22da002c041001e005c00e803d005a00d435d800101420014023808b0baa034c0b8813102ee04ec07f815102b606842d48036800b000c006804b0cde018437485a303120014022809d0a29011e20d80028083005c007801d0006066c0238018807b005c0078003007a01040cd8047883600740234041802e) (ReplayFast.packedGroup 0 0x8007000a000c0b58121141a05ba001c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34462 : (runProg 6 (evenMask 217) (s34462,get4 s34462 0) p34462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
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
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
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
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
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
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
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
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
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
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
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
  have good : Claims4 f s34462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4048 u76 76) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),Z5015,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2617,(R Z7641 u116 116),Z2617,Z2617⟩⟩,⟨⟨(R Z189 u76 76),Z4408,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z969,(R Z5375 u112 112),Z969,Z969⟩,⟨Z1873,(R Z6762 u116 116),Z1873,Z1873⟩,Z2847⟩,⟨⟨(R u7 Z344 7),(R (R Z4664 u112 112) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R (R Z5507 u120 120) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6990 u116 116),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3352⟩,⟨⟨Z551,(R (R Z4824 u76 76) u124 124),Z551,Z551⟩,⟨Z1386,(R (R Z5707 u124 124) u127 127),Z1386,Z1386⟩,⟨(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),Z7275,(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4116 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z5213 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1755 98),(R (R Z5820 u112 112) u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2658,(R Z7696 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z269,Z4498,Z269,Z269⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5395 u124 124),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1919,Z6866,Z1919,Z1919⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z401 1),(R Z4698 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5582 u124 124),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u121 Z2119 121),Z7056,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3390⟩,⟨⟨Z628,(R Z4860 u76 76),Z628,Z628⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5731 u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2347 u125 125),(R Z7310 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4276,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z5281 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1792,(R (R Z5846 u112 112) u127 127),Z1792,Z1792⟩,⟨Z2680,(R Z7754 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z306 7),(R Z4583 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,(R Z5445 u107 107),Z1070,Z1070⟩,⟨Z1977,Z6894,Z1977,Z1977⟩,(R u121 Z2963 121)⟩,⟨⟨Z456,(R (R Z4730 u124 124) u127 127),Z456,Z456⟩,⟨(R u121 Z1271 121),(R Z5671 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,(R Z7108 u28 28),Z2200,Z2200⟩,Z3449⟩,⟨⟨Z657,(R (R Z4876 u76 76) u112 112),Z657,Z657⟩,⟨Z1569,(R (R Z5758 u107 107) u120 120),Z1569,Z1569⟩,⟨Z2459,(R (R Z7451 u28 28) u116 116),Z2459,Z2459⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4326,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,(R Z5324 u120 120),Z910,Z910⟩,⟨Z1835,(R (R Z5866 u120 120) u124 124),Z1835,Z1835⟩,⟨(R (R Z2766 u118 118) u125 125),Z7827,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4624 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,(R (R Z5480 u107 107) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6926,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z491,(R (R Z4790 u76 76) u107 107),Z491,Z491⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5691 u112 112) u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2253,Z7191,Z2253,Z2253⟩,Z3524⟩,⟨⟨(R u7 Z710 7),(R (R Z4896 u76 76) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5785 u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 Z2541 121),Z7536,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4080,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R (R Z5022 u107 107) u112 112),Z758,Z758⟩,⟨(R u98 Z1739 98),(R (R Z5806 u107 107) u127 127),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2623,(R Z7649 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4416 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5379 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1894,Z6788,Z1894,Z1894⟩,Z2863⟩,⟨⟨(R u71 Z364 71),(R (R Z4668 u112 112) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R Z5549 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z6999 u28 28) u116 116),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3359⟩,⟨⟨Z559,(R Z4841 u76 76),Z559,Z559⟩,⟨Z1390,Z5713,Z1390,Z1390⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7286,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4226 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R Z5220 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1759 98),(R Z5827 u127 127),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R Z2662 u116 116),(R Z7728 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z288,Z4516,Z288,Z288⟩,⟨Z1032,(R (R Z5401 u112 112) u124 124),Z1032,Z1032⟩,⟨Z1923,Z6878,Z1923,Z1923⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z421 65),(R Z4704 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),Z5653,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2136,Z7067,Z2136,Z2136⟩,Z3420⟩,⟨⟨Z635,(R Z4864 u76 76),Z635,Z635⟩,⟨Z1484,(R Z5741 u124 124),Z1484,Z1484⟩,⟨Z2407,(R Z7343 u28 28),Z2407,Z2407⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4288 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,(R Z5290 u124 124),Z895,Z895⟩,⟨(R Z1813 u107 107),(R (R (R Z5850 u112 112) u120 120) u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2719,(R (R Z7761 u28 28) u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4594 u107 107) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1075,(R Z5452 u124 124),Z1075,Z1075⟩,⟨(R u7 Z1987 7),Z6898,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z462,(R (R Z4744 u76 76) u112 112),Z462,Z462⟩,⟨(R u121 Z1279 121),(R Z5675 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2215 u171 171),(R Z7134 u28 28),(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3472⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4881 u76 76) u124 124),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1577 u32 32),(R Z5766 u124 124),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7502 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4336 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),Z5352,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u98 Z1845 98),(R (R Z5871 u124 124) u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2771 u125 125),Z7834,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4641 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5490 u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2023 71),Z6940,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z514,(R Z4794 u76 76),Z514,Z514⟩,⟨Z1358,(R Z5695 u120 120),Z1358,Z1358⟩,⟨Z2257,(R Z7200 u116 116),Z2257,Z2257⟩,Z3550⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4902 u76 76) u120 120) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5789 u107 107) u112 112),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 Z2548 121),(R Z7588 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4024 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4092,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z779 u32 32),(R (R Z5040 u112 112) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u98 Z1744 98),(R (R Z5812 u107 107) u124 124),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2633,Z7673,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4474,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5383 u107 107) u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1900,(R Z6841 u28 28),Z1900,Z1900⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z368 71),Z4676,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R (R Z5558 u107 107) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z7038,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3376⟩,⟨⟨Z599,(R Z4845 u76 76),Z599,Z599⟩,⟨(R u96 Z1421 96),(R (R Z5718 u107 107) u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2321 u61 61) u173 173),Z7293,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4246 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z5256 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1763 98),(R Z5832 u120 120),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2667,(R Z7737 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z292,(R Z4547 u124 124),Z292,Z292⟩,⟨Z1051,(R Z5411 u127 127),Z1051,Z1051⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6885,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z428 65),(R Z4714 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5660 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),Z7073,(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,Z3427⟩,⟨⟨Z646,(R (R Z4868 u76 76) u107 107),Z646,Z646⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5748 u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2425,Z7378,Z2425,Z2425⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4304 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z902 84),(R (R Z5297 u112 112) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1817 u107 107),(R Z5855 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7765 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4603 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R Z5464 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6903,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3030 57)⟩,⟨⟨Z483,(R (R Z4750 u76 76) u127 127),Z483,Z483⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5679 u107 107) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2245,Z7167,Z2245,Z2245⟩,Z3500⟩,⟨⟨Z689,(R (R (R Z4886 u76 76) u112 112) u120 120),Z689,Z689⟩,⟨(R u96 Z1584 96),(R (R Z5771 u112 112) u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2507,Z7518,Z2507,Z2507⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4358 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z943,(R Z5360 u120 120),Z943,Z943⟩,⟨Z1851,(R Z6738 u28 28),Z1851,Z1851⟩,⟨Z2830,Z7845,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),(R Z4646 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5496 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,Z6956,Z2042,Z2042⟩,Z3317⟩,⟨⟨(R Z540 u76 76),(R (R Z4798 u76 76) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1372,(R Z5699 u120 120),Z1372,Z1372⟩,⟨Z2261,Z7232,Z2261,Z2261⟩,Z3610⟩,⟨⟨(R u7 Z725 7),(R Z4949 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R (R Z5793 u107 107) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z7593 u28 28),Z2560,Z2560⟩,(R Z4034 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4108,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z787 96),(R (R Z5054 u120 120) u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u98 Z1751 98),(R (R (R Z5816 u107 107) u124 124) u127 127),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2652,Z7684,Z2652,Z2652⟩⟩,⟨⟨Z265,Z4482,Z265,Z265⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5389 u107 107) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1908,(R (R Z6846 u28 28) u116 116),Z1908,Z1908⟩,Z2884⟩,⟨⟨Z387,(R Z4687 u124 124),Z387,Z387⟩,⟨Z1182,(R (R Z5570 u112 112) u124 124),Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z7048,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3384⟩,⟨⟨Z620,(R (R Z4850 u76 76) u107 107),Z620,Z620⟩,⟨Z1447,(R (R Z5724 u107 107) u127 127),Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u125 125),Z7301,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4260,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,Z5273,Z859,Z859⟩,⟨Z1787,(R (R Z5837 u124 124) u127 127),Z1787,Z1787⟩,⟨Z2672,(R Z7750 u28 28),Z2672,Z2672⟩⟩,⟨⟨Z296,(R Z4562 u112 112),Z296,Z296⟩,⟨Z1058,(R (R Z5415 u120 120) u124 124),Z1058,Z1058⟩,⟨Z1954,Z6889,Z1954,Z1954⟩,(R u121 Z2956 121)⟩,⟨⟨Z440,(R (R Z4722 u120 120) u124 124),Z440,Z440⟩,⟨(R u57 Z1254 57),Z5666,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2191,(R Z7080 u116 116),Z2191,Z2191⟩,Z3443⟩,⟨⟨Z651,(R (R Z4872 u76 76) u107 107),Z651,Z651⟩,⟨Z1553,(R (R Z5754 u107 107) u112 112),Z1553,Z1553⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7393 u116 116),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4308 u124 124),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z906 84),(R (R Z5310 u120 120) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1825,(R (R Z5860 u120 120) u124 124),Z1825,Z1825⟩,⟨Z2757,Z7790,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4616 u107 107) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5472 u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2010 71),Z6917,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z487 u76 76),(R (R Z4777 u76 76) u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1322,(R Z5685 u124 124),Z1322,Z1322⟩,⟨Z2249,Z7176,Z2249,Z2249⟩,Z3506⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4891 u76 76) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u96 Z1637 96),(R Z5778 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 Z2524 57),(R Z7527 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4386 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z950 84),(R Z5370 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u98 Z1859 98),Z6753,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2836,Z7850,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),(R Z4655 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5502 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2053,Z6978,Z2053,Z2053⟩,Z3322⟩,⟨⟨(R Z545 u107 107),(R Z4808 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1378,(R Z5703 u124 124),Z1378,Z1378⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z7254 u28 28),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3644⟩,⟨⟨(R u71 Z740 71),(R Z4965 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5797 u107 107) u112 112),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),Z7626,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,(R (R Z4041 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4060,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R Z5018 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),(R Z5803 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R Z7646 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z194,(R Z4412 u120 120),Z194,Z194⟩,⟨(R u84 Z997 84),Z5376,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1876,Z6776,Z1876,Z1876⟩,Z2848⟩,⟨⟨(R u71 Z361 71),(R (R Z4665 u112 112) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R (R Z5508 u124 124) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u112 112),(R Z6996 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3353⟩,⟨⟨Z553,(R (R Z4825 u76 76) u127 127),Z553,Z553⟩,⟨Z1387,(R Z5708 u107 107),Z1387,Z1387⟩,⟨Z2295,Z7278,Z2295,Z2295⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4120 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R Z5215 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1756 98),(R (R Z5821 u112 112) u124 124),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2659,Z7723,Z2659,Z2659⟩⟩,⟨⟨Z270,(R Z4506 u124 124),Z270,Z270⟩,⟨Z1023,(R Z5396 u127 127),Z1023,Z1023⟩,⟨Z1920,(R Z6867 u116 116),Z1920,Z1920⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z410 u137 137),(R Z4700 u120 120),(R Z410 u137 137),(R Z410 u137 137)⟩,⟨(R u96 Z1210 96),(R (R Z5584 u120 120) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2126 121),Z7057,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩,⟨⟨Z629,(R (R Z4861 u76 76) u112 112),Z629,Z629⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5735 u112 112) u120 120),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2401,(R Z7322 u28 28),Z2401,Z2401⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4278 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R (R Z5283 u107 107) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1794,(R (R Z5847 u112 112) u120 120),Z1794,Z1794⟩,⟨Z2683,(R (R Z7757 u28 28) u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z309 7),(R Z4584 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1072,(R Z5447 u112 112),Z1072,Z1072⟩,⟨(R u7 Z1981 7),Z6895,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z459,(R (R Z4731 u124 124) u127 127),Z459,Z459⟩,⟨(R u121 Z1274 121),(R Z5672 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2206,(R Z7128 u28 28),Z2206,Z2206⟩,Z3469⟩,⟨⟨Z663,(R Z4877 u76 76),Z663,Z663⟩,⟨Z1571,(R (R Z5759 u107 107) u124 124),Z1571,Z1571⟩,⟨Z2461,Z7483,Z2461,Z2461⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4332,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,(R Z5325 u124 124),Z915,Z915⟩,⟨Z1836,(R (R Z5867 u120 120) u127 127),Z1836,Z1836⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7828 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4628,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5481 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z6934,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z492 u76 76),(R Z4791 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5692 u112 112) u127 127),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2254,(R Z7192 u28 28),Z2254,Z2254⟩,Z3545⟩,⟨⟨(R u7 Z713 7),(R (R Z4899 u76 76) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5786 u120 120) u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 Z2542 121),(R Z7568 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4084,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z769,(R (R Z5027 u107 107) u124 124),Z769,Z769⟩,⟨(R u98 Z1740 98),(R (R Z5808 u107 107) u120 120),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2629,(R (R Z7650 u28 28) u116 116),Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4419 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5380 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1895,Z6790,Z1895,Z1895⟩,Z2864⟩,⟨⟨(R u71 Z365 71),(R (R Z4669 u112 112) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R (R Z5552 u107 107) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7000 u28 28),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3372⟩,⟨⟨Z561,(R (R Z4842 u76 76) u112 112),Z561,Z561⟩,⟨Z1391,(R Z5715 u124 124),Z1391,Z1391⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7287,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4228 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z5221 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1760 98),(R Z5829 u120 120),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R Z2663 u116 116),Z7729,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z289,Z4532,Z289,Z289⟩,⟨Z1044,(R (R Z5402 u112 112) u127 127),Z1044,Z1044⟩,⟨Z1924,(R Z6879 u116 116),Z1924,Z1924⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z422 65),(R Z4707 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1222 96),(R Z5654 u107 107),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z7070,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨Z638,(R (R Z4865 u76 76) u120 120),Z638,Z638⟩,⟨Z1485,(R Z5745 u124 124),Z1485,Z1485⟩,⟨Z2411,(R Z7358 u28 28),Z2411,Z2411⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4292,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,(R Z5291 u127 127),Z897,Z897⟩,⟨Z1814,(R (R (R Z5851 u112 112) u120 120) u127 127),Z1814,Z1814⟩,⟨Z2731,(R Z7762 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4596 u107 107) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5453 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z6899 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z472,(R Z4745 u76 76),Z472,Z472⟩,⟨(R u121 Z1280 121),(R Z5676 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R (R Z7135 u28 28) u116 116),Z2242,Z2242⟩,Z3475⟩,⟨⟨Z679,(R (R Z4882 u76 76) u127 127),Z679,Z679⟩,⟨(R u96 Z1580 96),(R Z5767 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7508,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4340,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),Z5353,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u98 Z1846 98),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2825,Z7837,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R Z4642 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5491 u112 112) u120 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2024,Z6943,Z2024,Z2024⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z515,(R Z4795 u76 76),Z515,Z515⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5696 u124 124),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2258,Z7204,Z2258,Z2258⟩,Z3551⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4903 u76 76) u124 124) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5790 u107 107),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u121 Z2550 121),(R Z7590 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4096 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z780,(R Z5045 u124 124),Z780,Z780⟩,⟨(R u98 Z1746 98),(R (R Z5813 u107 107) u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2634 u179 179),Z7675,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4476,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5386 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1902,(R Z6843 u28 28),Z1902,Z1902⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u71 Z369 71),(R Z4682 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z5564 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2091 57),Z7041,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3378⟩,⟨⟨Z609,(R (R Z4846 u76 76) u120 120),Z609,Z609⟩,⟨(R u84 Z1422 84),(R Z5721 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2332,Z7295,Z2332,Z2332⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4247 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5266 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1764 98),(R Z5833 u124 124),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2668,(R Z7738 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z293,(R Z4548 u124 124),Z293,Z293⟩,⟨Z1053,(R Z5412 u120 120),Z1053,Z1053⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z6886,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z430 65),(R Z4715 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5661 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u98 Z2171 98),Z7076,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3428⟩,⟨⟨Z647,(R (R (R Z4869 u76 76) u107 107) u112 112),Z647,Z647⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5750 u120 120) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2426,Z7380,Z2426,Z2426⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4305 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),(R Z5305 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1818,(R Z5856 u127 127),Z1818,Z1818⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7766 u28 28) u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4610 u107 107) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5466 u112 112),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6906,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3031 57)⟩,⟨⟨Z484,(R Z4774 u76 76),Z484,Z484⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5680 u112 112),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2246,(R Z7168 u116 116),Z2246,Z2246⟩,Z3501⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4887 u76 76) u112 112) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u96 Z1585 96),(R (R Z5772 u112 112) u124 124),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2509 57),Z7519,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4359 u120 120),Z163,Z163⟩,⟨(R u84 Z945 84),(R Z5361 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1853,Z6743,Z1853,Z1853⟩,⟨Z2832,(R Z7846 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z337 7),(R Z4648 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5497 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,(R Z6957 u116 116),Z2044,Z2044⟩,Z3318⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4801 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1373,(R Z5700 u124 124),Z1373,Z1373⟩,⟨Z2262,Z7235,Z2262,Z2262⟩,Z3611⟩,⟨⟨(R u71 Z733 71),(R Z4950 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1675 1),(R (R Z5794 u107 107) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R Z7594 u28 28),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4112 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z798 96),(R (R Z5055 u120 120) u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u98 Z1752 98),(R Z5817 u112 112),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2655,(R Z7693 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z266,Z4484,Z266,Z266⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5390 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1909,(R Z6847 u28 28),Z1909,Z1909⟩,Z2885⟩,⟨⟨(R u1 Z389 1),(R Z4688 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5571 u112 112) u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u57 Z2099 57),Z7050,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3385⟩,⟨⟨Z621,(R Z4854 u76 76),Z621,Z621⟩,⟨Z1459,(R Z5725 u112 112),Z1459,Z1459⟩,⟨(R (R Z2344 u110 110) u125 125),Z7304,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3727⟩⟩,⟨⟨⟨Z35,Z4266,Z35,Z35⟩,⟨Z864,(R Z5275 u124 124),Z864,Z864⟩,⟨Z1788,(R (R Z5841 u112 112) u124 124),Z1788,Z1788⟩,⟨Z2674,(R Z7751 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z298,(R Z4564 u112 112),Z298,Z298⟩,⟨Z1062,(R (R Z5416 u120 120) u127 127),Z1062,Z1062⟩,⟨(R u98 Z1957 98),Z6890,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u121 Z2957 121)⟩,⟨⟨Z450,(R (R Z4723 u120 120) u124 124),Z450,Z450⟩,⟨(R u121 Z1265 121),Z5668,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,Z7081,Z2194,Z2194⟩,Z3445⟩,⟨⟨Z652,(R (R (R Z4873 u76 76) u107 107) u120 120),Z652,Z652⟩,⟨Z1564,(R Z5755 u107 107),Z1564,Z1564⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7413 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3824⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4311 u127 127),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z907,(R (R Z5312 u124 124) u127 127),Z907,Z907⟩,⟨Z1826,(R (R Z5861 u120 120) u127 127),Z1826,Z1826⟩,⟨Z2758,(R Z7792 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4618 u107 107) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R (R Z5474 u107 107) u112 112),Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z6918,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z488 u76 76),(R (R Z4782 u76 76) u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5688 u112 112),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2250,(R Z7178 u28 28),Z2250,Z2250⟩,Z3517⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4892 u76 76) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u96 Z1638 96),(R Z5781 u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 Z2525 57),(R Z7528 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4392,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z952 84),(R Z5371 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1862,(R Z6754 u28 28),Z1862,Z1862⟩,⟨Z2838,(R Z7851 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z341 7),(R Z4656 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R Z5504 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2055,Z6979,Z2055,Z2055⟩,Z3323⟩,⟨⟨Z547,(R (R Z4810 u76 76) u120 120),Z547,Z547⟩,⟨Z1379,(R Z5704 u127 127),Z1379,Z1379⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z7255 u28 28) u116 116),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3645⟩,⟨⟨(R u71 Z742 71),(R Z4977 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5798 u107 107) u112 112),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u98 Z2596 98),(R Z7633 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,(R (R Z4042 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4064,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R Z5019 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R (R Z5804 u107 107) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R Z7647 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4414 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),Z5377,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,Z6782,Z1879,Z1879⟩,Z2850⟩,⟨⟨(R u71 Z362 71),(R (R Z4666 u112 112) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z5530 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),(R Z6997 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3355⟩,⟨⟨Z555,(R Z4839 u76 76),Z555,Z555⟩,⟨Z1388,(R Z5710 u112 112),Z1388,Z1388⟩,⟨Z2310,Z7283,Z2310,Z2310⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4192,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),Z5218,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1757 98),(R (R Z5822 u112 112) u127 127),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2660 u116 116),Z7724,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z271,(R Z4508 u124 124),Z271,Z271⟩,⟨Z1025,(R Z5399 u112 112),Z1025,Z1025⟩,⟨Z1921,Z6874,Z1921,Z1921⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z415 65),(R Z4702 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R Z5585 u120 120) u127 127),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u121 Z2128 121),(R Z7058 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨Z631,(R Z4862 u76 76),Z631,Z631⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5736 u112 112) u124 124),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2402,Z7332,Z2402,Z2402⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4284,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R (R Z5284 u107 107) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1797,(R (R Z5848 u112 112) u124 124),Z1797,Z1797⟩,⟨(R Z2691 u20 20),(R Z7759 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4590 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1073,Z5448,Z1073,Z1073⟩,⟨(R u7 Z1984 7),Z6896,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3018⟩,⟨⟨Z460,(R (R Z4732 u124 124) u127 127),Z460,Z460⟩,⟨(R u121 Z1276 121),(R (R Z5673 u107 107) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z7132 u28 28),Z2207,Z2207⟩,Z3470⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4878 u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1572,(R (R Z5760 u107 107) u127 127),Z1572,Z1572⟩,⟨Z2463,(R Z7484 u116 116),Z2463,Z2463⟩,(R Z3966 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4334 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z5326 u127 127),Z917,Z917⟩,⟨Z1837,(R (R Z5868 u124 124) u127 127),Z1837,Z1837⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7830 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4632,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1125 u118 118),(R Z5486 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),(R Z6936 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z493,(R (R Z4792 u76 76) u112 112),Z493,Z493⟩,⟨Z1341,Z5693,Z1341,Z1341⟩,⟨Z2255,Z7197,Z2255,Z2255⟩,Z3546⟩,⟨⟨(R u7 Z714 7),(R (R Z4900 u76 76) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1649 96),(R (R Z5787 u120 120) u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2544 121),(R Z7578 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4086 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z771,Z5031,Z771,Z771⟩,⟨(R u98 Z1741 98),(R (R Z5809 u107 107) u124 124),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2630,(R Z7651 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4420 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5381 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1897,(R Z6791 u116 116),Z1897,Z1897⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u71 Z366 71),(R (R Z4670 u112 112) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z5555 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z7032 u116 116),Z2083,Z2083⟩,Z3373⟩,⟨⟨Z564,(R Z4843 u76 76),Z564,Z564⟩,⟨Z1392,(R Z5716 u127 127),Z1392,Z1392⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7288 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z5233 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1761 98),(R Z5830 u124 124),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R Z2664 u116 116),(R Z7730 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z290,Z4536,Z290,Z290⟩,⟨Z1046,(R Z5406 u124 124),Z1046,Z1046⟩,⟨Z1928,Z6882,Z1928,Z1928⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z424 65),(R Z4708 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5656 u112 112),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7071,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3424⟩,⟨⟨Z641,(R (R Z4866 u76 76) u124 124),Z641,Z641⟩,⟨Z1487,(R Z5746 u127 127),Z1487,Z1487⟩,⟨Z2413,(R Z7359 u28 28),Z2413,Z2413⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4296,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z899,(R Z5294 u112 112),Z899,Z899⟩,⟨(R Z1815 u107 107),(R (R (R Z5852 u112 112) u124 124) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2735,(R Z7763 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),(R Z4598 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R Z5457 u112 112),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6900,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z473,(R (R Z4748 u76 76) u120 120),Z473,Z473⟩,⟨Z1288,(R (R Z5677 u107 107) u120 120),Z1288,Z1288⟩,⟨Z2243,(R Z7136 u28 28),Z2243,Z2243⟩,Z3489⟩,⟨⟨Z680,(R (R Z4883 u76 76) u112 112),Z680,Z680⟩,⟨(R u96 Z1581 96),(R Z5769 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7509,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R Z3988 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4344 u112 112),Z141,Z141⟩,⟨(R Z941 u20 20),(R Z5354 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u98 Z1848 98),Z6713,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2826,Z7843,Z2826,Z2826⟩⟩,⟨⟨Z334,(R Z4643 u124 124),Z334,Z334⟩,⟨Z1129,(R (R Z5492 u112 112) u124 124),Z1129,Z1129⟩,⟨Z2030,(R Z6949 u28 28),Z2030,Z2030⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z518,(R (R Z4796 u76 76) u120 120),Z518,Z518⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5697 u127 127),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2259,(R Z7217 u28 28),Z2259,Z2259⟩,Z3606⟩,⟨⟨(R u7 Z722 7),(R Z4935 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5791 u107 107),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u121 Z2551 121),(R Z7591 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4100,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z782 u32 32),(R Z5049 u124 124),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u98 Z1749 98),(R (R (R Z5814 u107 107) u120 120) u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2635 u179 179),Z7682,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z247,(R Z4478 u107 107),Z247,Z247⟩,⟨(R u84 Z1013 84),(R (R Z5387 u107 107) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1903,(R Z6844 u28 28),Z1903,Z1903⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z370 71),(R Z4684 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R Z5565 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),Z7042,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3380⟩,⟨⟨Z615,(R (R Z4847 u76 76) u124 124),Z615,Z615⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z5722 u107 107) u120 120),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2336,Z7296,Z2336,Z2336⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4248 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5268 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R (R Z5835 u120 120) u124 124),Z1765,Z1765⟩,⟨Z2669,(R (R Z7739 u28 28) u116 116),Z2669,Z2669⟩⟩,⟨⟨Z294,(R Z4554 u107 107),Z294,Z294⟩,⟨Z1054,(R Z5413 u124 124),Z1054,Z1054⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),Z6887,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u65 Z431 65),(R Z4716 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z5664,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u98 Z2177 98),Z7077,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3430⟩,⟨⟨Z649,(R (R Z4870 u76 76) u107 107),Z649,Z649⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5752 u124 124) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7383,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3821⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4306 u124 124),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z904 84),(R Z5308 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1823,(R Z5857 u120 120),Z1823,Z1823⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7767 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4612 u107 107) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5469,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),(R Z6907 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z485,(R (R Z4775 u76 76) u107 107),Z485,Z485⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5683,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2247,Z7171,Z2247,Z2247⟩,Z3503⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4888 u76 76) u112 112) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1590,(R (R Z5773 u112 112) u127 127),Z1590,Z1590⟩,⟨(R u57 Z2512 57),(R Z7520 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4362 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z947 84),Z5363,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u98 Z1855 98),Z6745,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2833,Z7847,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z338 7),(R Z4652 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5500 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,(R Z6961 u28 28),Z2047,Z2047⟩,Z3319⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4806 u76 76) u112 112),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1375,(R Z5701 u127 127),Z1375,Z1375⟩,⟨Z2264,(R Z7252 u28 28),Z2264,Z2264⟩,Z3613⟩,⟨⟨(R u71 Z736 71),(R Z4951 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1677 1),(R (R Z5795 u107 107) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7595 u28 28) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4038 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4114 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R Z5056 u124 124) u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u98 Z1753 98),(R Z5818 u112 112),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2656,(R Z7694 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z267,(R Z4486 u112 112),Z267,Z267⟩,⟨(R (R u84 Z1020 84) u116 116),Z5393,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1911,Z6864,Z1911,Z1911⟩,Z2888⟩,⟨⟨(R u1 Z392 1),(R Z4692 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),(R Z5575 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2115 121),(R Z7051 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3386⟩,⟨⟨Z625,(R (R Z4857 u76 76) u124 124),Z625,Z625⟩,⟨Z1461,Z5728,Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u125 125),Z7308,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4268,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z869,(R Z5276 u127 127),Z869,Z869⟩,⟨Z1790,(R (R Z5842 u112 112) u127 127),Z1790,Z1790⟩,⟨Z2677,(R (R Z7752 u28 28) u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z304 7),Z4568,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1064,(R (R Z5417 u124 124) u127 127),Z1064,Z1064⟩,⟨(R u98 Z1963 98),(R Z6891 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u121 Z2961 121)⟩,⟨⟨Z452,(R (R Z4724 u120 120) u124 124),Z452,Z452⟩,⟨(R u121 Z1268 121),(R Z5669 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z7084,Z2196,Z2196⟩,Z3446⟩,⟨⟨Z653,(R (R (R Z4874 u76 76) u107 107) u124 124),Z653,Z653⟩,⟨Z1566,(R Z5756 u107 107),Z1566,Z1566⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7449 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4316,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,(R Z5320 u112 112),Z908,Z908⟩,⟨Z1827,(R (R Z5862 u124 124) u127 127),Z1827,Z1827⟩,⟨Z2761,Z7823,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4619 u107 107) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,(R Z5475 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z6920,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨(R Z489 u76 76),(R Z4787 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5689 u112 112),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2251,Z7183,Z2251,Z2251⟩,Z3519⟩,⟨⟨Z705,(R (R Z4893 u76 76) u127 127),Z705,Z705⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5782 u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 Z2535 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4396 u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z958,(R Z5373 u107 107),Z958,Z958⟩,⟨(R Z1869 u116 116),Z6759,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2840⟩,⟨⟨(R u7 Z342 7),(R Z4660 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5505 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2057,(R Z6980 u116 116),Z2057,Z2057⟩,Z3326⟩,⟨⟨Z548,(R (R Z4811 u76 76) u124 124),Z548,Z548⟩,⟨Z1384,(R (R Z5705 u120 120) u124 124),Z1384,Z1384⟩,⟨(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),(R Z7263 u116 116),(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124)⟩,Z3647⟩,⟨⟨(R u71 Z745 71),(R Z5000 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5799 u107 107) u112 112) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7639,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R (R Z4044 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4076,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,(R Z5020 u127 127),Z754,Z754⟩,⟨(R u65 Z1704 65),(R (R Z5805 u107 107) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2622,(R Z7648 u28 28),Z2622,Z2622⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4415 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),Z5378,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,(R Z6783 u28 28),Z1893,Z1893⟩,Z2851⟩,⟨⟨(R u71 Z363 71),(R (R Z4667 u112 112) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5540 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6998 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3357⟩,⟨⟨Z557,(R (R Z4840 u76 76) u107 107),Z557,Z557⟩,⟨Z1389,Z5712,Z1389,Z1389⟩,⟨Z2313,Z7284,Z2313,Z2313⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4196,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R Z5219 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1758 98),(R Z5826 u124 124),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2661 u116 116),Z7727,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z287,Z4514,Z287,Z287⟩,⟨Z1028,(R (R Z5400 u112 112) u120 120),Z1028,Z1028⟩,⟨Z1922,(R Z6876 u116 116),Z1922,Z1922⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z418 65),(R Z4703 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z5586 u124 124) u127 127),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R Z2131 u107 107),Z7062,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3415⟩,⟨⟨Z632,(R Z4863 u76 76),Z632,Z632⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5737 u112 112) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2404,(R Z7333 u28 28),Z2404,Z2404⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4286 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R Z5285 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1803,(R (R Z5849 u112 112) u127 127),Z1803,Z1803⟩,⟨(R Z2692 u20 20),(R Z7760 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4592 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1074,(R Z5451 u120 120),Z1074,Z1074⟩,⟨(R u7 Z1986 7),Z6897,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z461,(R Z4739 u76 76),Z461,Z461⟩,⟨(R u121 Z1277 121),(R Z5674 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2212 u171 171),(R Z7133 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3471⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4880 u76 76) u120 120),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1574 u32 32),(R Z5761 u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2472,(R Z7491 u28 28),Z2472,Z2472⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4335 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,(R Z5338 u124 124),Z935,Z935⟩,⟨Z1838,(R (R Z5869 u120 120) u124 124),Z1838,Z1838⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7832 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4640 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5487 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z6937,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3231⟩,⟨⟨Z503,(R Z4793 u76 76),Z503,Z503⟩,⟨Z1352,Z5694,Z1352,Z1352⟩,⟨Z2256,Z7199,Z2256,Z2256⟩,Z3547⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4901 u76 76) u120 120) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5788 u124 124) u127 127),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 Z2547 121),Z7587,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4022 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4088 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z773,(R Z5034 u124 124),Z773,Z773⟩,⟨(R u98 Z1743 98),(R (R Z5810 u107 107) u127 127),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2632,Z7659,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4470,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5382 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1899,(R Z6808 u28 28),Z1899,Z1899⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u71 Z367 71),Z4674,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R (R Z5557 u107 107) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z7033,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3375⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z4844 u76 76),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1393,(R Z5717 u107 107),Z1393,Z1393⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7291,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4244 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z5251 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1762 98),(R Z5831 u127 127),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2665,(R Z7736 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z291,(R Z4546 u124 124),Z291,Z291⟩,⟨Z1049,(R Z5410 u124 124),Z1049,Z1049⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),Z6884,(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z427 65),(R Z4712 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5659,Z1235,Z1235⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R Z7072 u28 28),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨Z644,(R (R Z4867 u76 76) u127 127),Z644,Z644⟩,⟨Z1490,(R Z5747 u120 120),Z1490,Z1490⟩,⟨Z2423,(R (R Z7360 u28 28) u116 116),Z2423,Z2423⟩,Z3799⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4300,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z901 84),(R (R Z5296 u112 112) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1816 u107 107),(R Z5854 u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2738,(R (R Z7764 u28 28) u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z318 71),(R Z4600 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R Z5462 u124 124),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6901,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3029 57)⟩,⟨⟨Z476,(R (R Z4749 u76 76) u124 124),Z476,Z476⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R Z5678 u107 107) u124 124),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨Z2244,Z7155,Z2244,Z2244⟩,Z3498⟩,⟨⟨Z683,(R (R Z4884 u76 76) u112 112),Z683,Z683⟩,⟨(R u96 Z1582 96),(R Z5770 u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7510 u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨Z156,Z4350,Z156,Z156⟩,⟨(R Z942 u20 20),(R Z5356 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1849,Z6737,Z1849,Z1849⟩,⟨Z2827,(R Z7844 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z335 7),(R Z4644 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R (R Z5493 u112 112) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,Z6955,Z2041,Z2041⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z519,(R (R Z4797 u76 76) u124 124),Z519,Z519⟩,⟨Z1369,Z5698,Z1369,Z1369⟩,⟨Z2260,(R Z7228 u28 28),Z2260,Z2260⟩,Z3609⟩,⟨⟨(R u7 Z723 7),Z4946,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5792 u107 107),Z1659,Z1659⟩,⟨Z2556,(R Z7592 u28 28),Z2556,Z2556⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4104,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z783 u32 32),(R Z5052 u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u98 Z1750 98),(R (R (R Z5815 u107 107) u120 120) u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2651,(R Z7683 u116 116),Z2651,Z2651⟩⟩,⟨⟨Z263,(R Z4480 u107 107),Z263,Z263⟩,⟨(R u84 Z1017 84),(R (R Z5388 u107 107) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1905,(R Z6845 u28 28),Z1905,Z1905⟩,(R Z2877 u127 127)⟩,⟨⟨Z386,(R Z4686 u124 124),Z386,Z386⟩,⟨Z1177,(R (R Z5569 u112 112) u120 120),Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R Z7043 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3382⟩,⟨⟨Z618,(R (R Z4848 u76 76) u127 127),Z618,Z618⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z5723 u107 107) u124 124),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2339,(R Z7297 u28 28),Z2339,Z2339⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4256,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z5270 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R (R Z5836 u120 120) u127 127),Z1773,Z1773⟩,⟨Z2671,(R Z7749 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z295,(R Z4556 u107 107),Z295,Z295⟩,⟨Z1056,(R Z5414 u127 127),Z1056,Z1056⟩,⟨(R u98 Z1951 98),Z6888,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u121 Z2955 121)⟩,⟨⟨Z436,(R (R Z4721 u120 120) u124 124),Z436,Z436⟩,⟨(R u57 Z1253 57),(R Z5665 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7079,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3441⟩,⟨⟨Z650,(R (R Z4871 u76 76) u107 107),Z650,Z650⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5753 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7389,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4307 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),(R Z5309 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1824,(R Z5858 u124 124),Z1824,Z1824⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7768 u28 28) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4614 u107 107) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5471 u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2007 71),Z6912,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z486,(R Z4776 u76 76),Z486,Z486⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5684 u120 120),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2248,Z7174,Z2248,Z2248⟩,Z3505⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4889 u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1605 u127 127),(R Z5777 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2518 57),(R Z7525 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4364 u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z948 84),(R Z5366 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u98 Z1857 98),(R Z6746 u116 116),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2834,(R Z7849 u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z339 7),(R Z4654 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5501 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R Z6972 u28 28),Z2052,Z2052⟩,Z3321⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4807 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1376,(R Z5702 u120 120),Z1376,Z1376⟩,⟨Z2267,(R Z7253 u28 28),Z2267,Z2267⟩,Z3642⟩,⟨⟨(R u71 Z739 71),(R Z4964 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5796 u107 107) u112 112),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z7596 u28 28),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,(R (R Z4040 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4115 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R Z5206 u124 124),Z811,Z811⟩,⟨(R u98 Z1754 98),(R Z5819 u112 112),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2657,(R (R Z7695 u28 28) u116 116),Z2657,Z2657⟩⟩,⟨⟨Z268,Z4492,Z268,Z268⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5394 u120 120),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1914,Z6865,Z1914,Z1914⟩,Z2897⟩,⟨⟨(R u1 Z398 1),Z4696,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5579 u124 124),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2117 121),Z7054,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3388⟩,⟨⟨Z626,(R (R Z4859 u76 76) u107 107),Z626,Z626⟩,⟨Z1464,(R Z5730 u124 124),Z1464,Z1464⟩,⟨(R (R Z2346 u110 110) u125 125),Z7309,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4272,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R (R Z5278 u107 107) u112 112),Z882,Z882⟩,⟨Z1791,(R (R Z5845 u112 112) u124 124),Z1791,Z1791⟩,⟨Z2678,(R Z7753 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z305 7),(R Z4582 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1067,(R Z5429 u124 124),Z1067,Z1067⟩,⟨(R (R Z1974 u110 110) u118 118),Z6892,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨Z453,(R (R Z4728 u120 120) u127 127),Z453,Z453⟩,⟨(R u121 Z1270 121),(R Z5670 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z7097 u28 28),Z2198,Z2198⟩,Z3447⟩,⟨⟨Z654,(R (R (R Z4875 u76 76) u107 107) u127 127),Z654,Z654⟩,⟨Z1568,(R Z5757 u107 107),Z1568,Z1568⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7450 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4322,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z5323,Z909,Z909⟩,⟨Z1828,(R Z5864 u124 124),Z1828,Z1828⟩,⟨Z2764,(R Z7825 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4620 u107 107) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R (R Z5479 u107 107) u124 124),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z6922 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R Z490 u76 76),(R Z4789 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1338 u122 122),(R (R Z5690 u112 112) u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2252,Z7190,Z2252,Z2252⟩,Z3522⟩,⟨⟨(R u7 Z707 7),(R (R Z4895 u76 76) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1640 96),(R Z5784 u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2538 121),(R Z7530 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4404,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z961,Z5374,Z961,Z961⟩,⟨Z1871,Z6761,Z1871,Z1871⟩,Z2846⟩,⟨⟨(R u7 Z343 7),(R (R Z4662 u112 112) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R (R Z5506 u120 120) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,Z6988,Z2069,Z2069⟩,Z3351⟩,⟨⟨Z550,(R (R Z4812 u76 76) u127 127),Z550,Z550⟩,⟨Z1385,(R (R Z5706 u120 120) u127 127),Z1385,Z1385⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z7273,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,Z3649⟩,⟨⟨(R u71 Z746 71),(R Z5010 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5800 u107 107) u112 112) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z7640,Z2613,Z2613⟩,(R (R Z4046 u76 76) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34462 ok34462)
