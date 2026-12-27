import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s34182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 7969732104954111623176) (lf 57349)) (node (lf 35736342749209) (lf 139651399090187) (lf 7674737332057157451802) (lf 35736342749209)) (node (lf 106115691389105) (lf 8486511165991677591580) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690001951) (lf 17047322700) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 900799099506311300) (lf 109960491499544) (lf 7231790286609372577804) (lf 900799099506311300)) (node (lf 12282290339) (lf 139653278654564) (lf 936839988938145830) (lf 12282290339)) (node (lf 127007083520195) (lf 112162266251316) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071983720075411622) (lf 1080989269525135460) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879587985) (lf 94567328825388) (lf 6125012668180596998164) (lf 11879587985)) (node (lf 16040452267) (lf 131953878499352) (lf 8191327254005001420868) (lf 16040452267)) (node (lf 14027432133) (lf 1035933479894564928) (lf 14027432133) (lf 14027432133)) (node (lf 25233924184) (lf 12349259798) (lf 25233924184) (lf 25233924184))) (node (node (lf 48929945329673) (lf 1116992771199516683) (lf 5903651740395191353366) (lf 48929945329673)) (node (lf 105015642841255) (lf 1117024657037197336) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531272257522401300) (lf 9150593972437638709312) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211553) (lf 7674476113383164837896) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204359) (lf 3539297) (lf 7453250292487068925960) (lf 1204359)) (node (lf 123708011454621) (lf 1035944471588290644) (lf 936849888300892192) (lf 123708011454621)) (node (lf 15235326147) (lf 7822230229749414133804) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 8412724220483030745172) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112710479126669) (lf 125353654517784) (lf 7674539165976971395084) (lf 112710479126669)) (node (lf 12416589961) (lf 2080779) (lf 972878686393663536) (lf 12416589961)) (node (lf 48933166964745) (lf 1080983769416859700) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860044872) (lf 126458870415456) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 14161240211) (lf 900818890580885556) (lf 7453205263087864905748) (lf 14161240211)) (node (lf 12953460911) (lf 13422362648) (lf 972888577166475338) (lf 12953460911)) (node (lf 14027448519) (lf 1523798) (lf 14027448519) (lf 14027448519)) (node (lf 3162371) (lf 118757993938976) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868947) (lf 125356808953956) (lf 7305658333195195957270) (lf 120409073868947)) (node (lf 136902151184565) (lf 8855247889082935050268) (lf 136902151184565) (lf 136902151184565)) (node (lf 48934106603593) (lf 112163608428616) (lf 48934106603593) (lf 48934106603593)) (node (lf 3506477) (lf 7674512142180183867400) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 7305766411889671651336) (lf 2483134469)) (node (lf 11476983971) (lf 704523) (lf 909815092638990368) (lf 11476983971)) (node (lf 97926681115943860034904068) (lf 9150539918246993887276) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1013431976446263456) (lf 1144046260975435860) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1187975) (lf 102265051504668) (lf 7969759128750899150860) (lf 1187975)) (node (lf 1417261) (lf 1035913683047514136) (lf 107764488405060) (lf 1417261)) (node (lf 114912455614601) (lf 136351522422836) (lf 114912455614601) (lf 114912455614601)) (node (lf 1144046262788145326) (lf 1144050660095754340) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117110136283283) (lf 1026919680415924276) (lf 7674611227969055965204) (lf 117110136283283)) (node (lf 12148170899) (lf 14630436888) (lf 12148170899) (lf 12148170899)) (node (lf 101553310987325458780586000) (lf 15436562534) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293449) (lf 130853293113386) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 918839886428602432) (lf 7305766419586253045782) (lf 88521223397525)) (node (lf 11732417495893667069982) (lf 1144019868937879580) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332287234073) (lf 8486529204579442917448) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244351) (lf 7674521149379438624776) (lf 3244351) (lf 3244351)))) (node (node (node (lf 188423) (lf 14630838283) (lf 7969903241739952013320) (lf 188423)) (node (lf 12148056197) (lf 17047437447) (lf 891813892429758502) (lf 12148056197)) (node (lf 7822338331541218279556) (lf 1144050656337657900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909249589412) (lf 139653278367830) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 2214731789) (lf 1026906486007955484) (lf 999876090070286348) (lf 2214731789)) (node (lf 1433647) (lf 139649519812632) (lf 130854232637544) (lf 1433647)) (node (lf 927853687049044106) (lf 981901279213813814) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 87970325725196) (lf 2023635) (lf 2023635))) (node (node (lf 84023517438318590189256710) (lf 864791193341919286) (lf 7674728321559367811092) (lf 84023517438318590189256710)) (node (lf 101167217918100) (lf 15033171992) (lf 101167217918100) (lf 101167217918100)) (node (lf 8855446076609906966728) (lf 981901279884902464) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3277079) (lf 118760812511306) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 1116998270033264704) (lf 909809595080851478) (lf 4228112407)) (node (lf 140200551866551) (lf 8855392004271011168284) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245066907) (lf 13690912844) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162443) (lf 6493974564656153624584) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3424599) (lf 828753600028393480) (lf 286731)) (node (lf 53328528777241) (lf 1008918476045942860) (lf 7969732118148251156512) (lf 53328528777241)) (node (lf 106115624272048) (lf 1144037461124186140) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202833862863) (lf 1008922871206690900) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 352267) (lf 116553869885451) (lf 7969660049559096819724) (lf 352267)) (node (lf 15503646887) (lf 15435874315) (lf 8781650069469870669862) (lf 15503646887)) (node (lf 1035937878814244998) (lf 8486457135990288580660) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454243941) (lf 1080990369036763238) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1204243) (lf 11543863340) (lf 7231817312605183361044) (lf 1204243)) (node (lf 1450033) (lf 105558888153112) (lf 7969903275824812474438) (lf 1450033)) (node (lf 936861435992506508) (lf 1080973874214862920) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712122552) (lf 10067181590) (lf 16712122552) (lf 16712122552))) (node (node (lf 10330573015638421454856) (lf 105565599621184) (lf 828750302432985110) (lf 10330573015638421454856)) (node (lf 9076653869361651925158) (lf 7084324429206577840156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307415701) (lf 8855464081656258527296) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162407) (lf 5534689829625983565832) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3506533) (lf 7305703361494888349704) (lf 1335435)) (node (lf 1008911880453079196) (lf 1117009264881107028) (lf 1071957877122252832) (lf 1008911880453079196)) (node (lf 14161633475) (lf 981884785868062764) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738332016672) (lf 9150593983432754987092) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 112711552966797) (lf 196619) (lf 7231844329804901122060) (lf 112711552966797)) (node (lf 101166211170440) (lf 139654083993712) (lf 7305793455477668479024) (lf 101166211170440)) (node (lf 44535120437257) (lf 8486511179185817124916) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897071) (lf 136354475212896) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801122323) (lf 954862086109429812) (lf 720657311219318804) (lf 46732801122323)) (node (lf 11879686289) (lf 13690830872) (lf 999913473465630800) (lf 11879686289)) (node (lf 14966972619) (lf 1786042) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 104464611000356) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539877081226) (lf 1523851) (lf 7305703369191469744150) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 954865386053599260) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769431) (lf 116561655005256) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309873) (lf 8781316786604770230280) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 7674728314962298044424) (lf 9463472261)) (node (lf 1351717) (lf 136347495612427) (lf 999887085186564128) (lf 1351717)) (node (lf 117111747289283) (lf 11543429164) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 1785942) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302667) (lf 918820090991050763) (lf 101164465848332) (lf 1302667)) (node (lf 26941055082509) (lf 139648445939736) (lf 108864000032838) (lf 26941055082509)) (node (lf 119310502109321) (lf 954865387798429750) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856716849) (lf 9150666050922397696102) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810733704834072708) (lf 12080021515) (lf 855785094202769428) (lf 810733704834072708)) (node (lf 12550824099) (lf 704536) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595533) (lf 16644522104) (lf 132505178595533) (lf 132505178595533)) (node (lf 3244301) (lf 130853695766576) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 105562445103168) (lf 8781505945485701529622) (lf 88521223348365)) (node (lf 1432179319744348190) (lf 9150485866255372320796) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 136904298930389) (lf 1144039663100264520) (lf 136904298930389) (lf 136904298930389)) (node (lf 3408193) (lf 8781325793804024987656) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1237127) (lf 85771235328024) (lf 8191291192222633558024) (lf 1237127)) (node (lf 125905692565637) (lf 15033491552) (lf 101166210678822) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 1026922981702271028) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029942616103) (lf 16107044950) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473609) (lf 1035913685531148316) (lf 6124994653782087483412) (lf 3288473609)) (node (lf 7449485359) (lf 1008905279020367896) (lf 891817186803892286) (lf 7449485359)) (node (lf 1679437) (lf 139650191245366) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 84672327663636) (lf 1728691) (lf 1728691))) (node (node (lf 86871553228934) (lf 954863185621057590) (lf 7674737328758622568468) (lf 86871553228934)) (node (lf 1499191) (lf 1035953265466703896) (lf 1499191) (lf 1499191)) (node (lf 8855446076609772716176) (lf 1144030866470240320) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3490073) (lf 14496366680) (lf 3490073) (lf 3490073))) (node (node (lf 10805829783) (lf 109960223178824) (lf 972859989864153110) (lf 10805829783)) (node (lf 140200551833759) (lf 1008892084881113116) (lf 140200551833759) (lf 140200551833759)) (node (lf 1794261) (lf 1080983771027472460) (lf 1794261) (lf 1794261)) (node (lf 3342667) (lf 7305631303900850290696) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3293535) (lf 7674593206973476683784) (lf 548899)) (node (lf 53330676293657) (lf 1080976070084001868) (lf 8191102054232423186464) (lf 53330676293657)) (node (lf 106115221553312) (lf 1144039660147474460) (lf 106115221553312) (lf 106115221553312)) (node (lf 1144037465621479630) (lf 1080980466318360660) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1400971) (lf 9328836632) (lf 7305586270103599759372) (lf 1400971)) (node (lf 12416508069) (lf 1117019160754192486) (lf 972878685991010346) (lf 12416508069)) (node (lf 44535120453701) (lf 1144030865664933940) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 2080986) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10134659219) (lf 819754097288069172) (lf 7969687075554907602964) (lf 10134659219)) (node (lf 62126769446957) (lf 12885426200) (lf 7969930297422576746566) (lf 62126769446957)) (node (lf 7449747535) (lf 13691732044) (lf 7449747535) (lf 7449747535)) (node (lf 140204310388959) (lf 96767358402586) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10404098780955983101962) (lf 116560715931732) (lf 7969714098252183502870) (lf 10404098780955983101962)) (node (lf 9076653868811560468630) (lf 94568469331996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 8855473088855513284672) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309863) (lf 6124985639985762959368) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3228009) (lf 855785093397463048) (lf 1597603)) (node (lf 1335331) (lf 14630838358) (lf 8191237162221244547104) (lf 1335331)) (node (lf 46734412128323) (lf 8265006130714777223212) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101321377) (lf 1144039663905570900) (lf 15101321377) (lf 15101321377))) (node (node (lf 7527046286980976582794) (lf 136348502523928) (lf 7969714092754625363980) (lf 7527046286980976582794)) (node (lf 1342097980609806346) (lf 774704900767711256) (lf 891809490222497840) (lf 1342097980609806346)) (node (lf 57730333810761) (lf 8486529193584326639668) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192058031) (lf 8855473108646722584676) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46730922074117) (lf 98961818288139) (lf 7969732111551181389844) (lf 46730922074117)) (node (lf 12953460881) (lf 119860995194904) (lf 12953460881) (lf 12953460881)) (node (lf 16040845519) (lf 1026943872825852000) (lf 16040845519) (lf 16040845519)) (node (lf 3449251) (lf 12349390886) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 136351925198968) (lf 855785094336987158) (lf 15944730714125)) (node (lf 104466155454634) (lf 7379562406379015110684) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426882073) (lf 1117002666804428872) (lf 66526426882073) (lf 66526426882073)) (node (lf 3473717) (lf 6124994647185017716744) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 8781532959386884407304) (lf 10000375941)) (node (lf 11611185315) (lf 123159933182048) (lf 972878685588357156) (lf 11611185315)) (node (lf 125907840344261) (lf 1080983768879988780) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 1026943867054456918) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1433735) (lf 954848892238331932) (lf 7453376395475658784780) (lf 1433735)) (node (lf 97318390292621) (lf 918828887084204056) (lf 972891881070067792) (lf 97318390292621)) (node (lf 936859236700815496) (lf 139650460467254) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1657386792259289136) (lf 17047617648) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 7822230220957683957892) (lf 1116991671687872523) (lf 936849887495585812) (lf 7822230220957683957892)) (node (lf 20669964324) (lf 123159932829720) (lf 20669964324) (lf 20669964324)) (node (lf 123709085556937) (lf 139654621249656) (lf 123709085556937) (lf 123709085556937)) (node (lf 3162383) (lf 13960151120) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 1008911878976176192) (lf 882787997316579350) (lf 720662262378037388)) (node (lf 140200686117051) (lf 112160655638556) (lf 140200686117051) (lf 140200686117051)) (node (lf 123159866671304) (lf 1144040762611908680) (lf 123159866671304) (lf 123159866671304)) (node (lf 3547567) (lf 6272586614173472079880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9739988966106397196292) (lf 98965375057944) (lf 999873891047030792) (lf 9739988966106397196292)) (node (lf 30239724199971) (lf 1035953267681312868) (lf 7453376409769309945894) (lf 30239724199971)) (node (lf 56630687899719) (lf 8486367063997741006900) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 139654083772502) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219409) (lf 1116978477548142603) (lf 7231799298206673846292) (lf 5436219409)) (node (lf 4228243495) (lf 1080962874132037656) (lf 972881980096708670) (lf 4228243495)) (node (lf 44535388872717) (lf 14631223350) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130743) (lf 108861583835156) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768341) (lf 1008906381149601846) (lf 7674755343157132083220) (lf 18143619768341)) (node (lf 170428463505430) (lf 139653278367768) (lf 170428463505430) (lf 170428463505430)) (node (lf 14698569923) (lf 139650862334016) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 5903588682303826657288) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 1026930675263766600) (lf 828750302701420570) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 1008926173768187932) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1843405) (lf 125358016593996) (lf 1843405) (lf 1843405)) (node (lf 3178833) (lf 8191075019440519381000) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 8781397851398063046664) (lf 1204357)) (node (lf 87046201075363972919787536) (lf 119860995194891) (lf 855785095008075808) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 131951865233436) (lf 5033746499) (lf 5033746499)) (node (lf 1144036915530023070) (lf 1026940576035799124) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 81000833945388945089052676) (lf 123154362794008) (lf 828747003226963980) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 16107044875) (lf 8191246174918057443370) (lf 12416508041)) (node (lf 48933703852103) (lf 1080962874132316212) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 8486529217773582450784) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403111059) (lf 102266662117428) (lf 6493974571253223391252) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 954873077803057176) (lf 972886378143219782) (lf 11216124835161333678096)) (node (lf 6375989319) (lf 14228602964) (lf 6375989319) (lf 6375989319)) (node (lf 140204243271902) (lf 91270202834976) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120409073885339) (lf 14631256075) (lf 7969732112650693017622) (lf 120409073885339)) (node (lf 12953526455) (lf 981883685282676764) (lf 12953526455) (lf 12953526455)) (node (lf 1540282755513507862) (lf 136352327729216) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3244331) (lf 7010429355525432049672) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 972878683709308936) (lf 1409359877)) (node (lf 11208532131) (lf 125353654517846) (lf 7969885240535582031904) (lf 11208532131)) (node (lf 55531042086981) (lf 1144026467081486380) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272273) (lf 131955623329876) (lf 15101272273) (lf 15101272273))) (node (node (lf 385055) (lf 810733703893778460) (lf 7969732107153134878732) (lf 385055)) (node (lf 783720904639398026) (lf 85767678558232) (lf 104465953521726) (lf 783720904639398026)) (node (lf 114912455614661) (lf 126455917625396) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773452463) (lf 136354743648356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83417800140907063963435012) (lf 119858848161844) (lf 7969741118750436147220) (lf 83417800140907063963435012)) (node (lf 8855301943827497320592) (lf 14227767320) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843418185) (lf 1035953271103864932) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178761) (lf 96768432144426) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305635348) (lf 17047175179) (lf 972878684648833046) (lf 1279039888305635348)) (node (lf 855786745484361882) (lf 8486367050803601473564) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426865737) (lf 139652608098376) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408183) (lf 7010438362724686807048) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 9059893259) (lf 8191246156226359771144) (lf 13221666949)) (node (lf 125906229436579) (lf 1785995) (lf 891802893152731172) (lf 125906229436579)) (node (lf 125908377247941) (lf 125355869110316) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 1117015860944044118) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695919) (lf 119857236639755) (lf 891789699013197836) (lf 1695919)) (node (lf 792728653582860428) (lf 1008900880973791256) (lf 999917876880851032) (lf 792728653582860428)) (node (lf 1663051) (lf 8486403093894271664182) (lf 1663051) (lf 1663051)) (node (lf 132507124760752) (lf 87970057289736) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 30238650343447) (lf 139650057461812) (lf 7453340371076686266388) (lf 30238650343447)) (node (lf 101716973740181) (lf 131956025983000) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353737) (lf 1144024269400375360) (lf 132506252353737) (lf 132506252353737)) (node (lf 3326223) (lf 15973417070) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 12886007872) (lf 8191246163922941165590) (lf 6375612447)) (node (lf 140200686117039) (lf 8265096193911231774748) (lf 140200686117039) (lf 140200686117039)) (node (lf 1117015867454554312) (lf 9150666034429723279432) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227975) (lf 693629116385280008) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205143287027277830) (lf 105562176487448) (lf 5903624713299868942348) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 1080989262411497483) (lf 891803992664358950) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 109963242962996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 1080987070501879904) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940557) (lf 819749699241558060) (lf 7969669061156398088212) (lf 14026940557)) (node (lf 12819243183) (lf 116560715481112) (lf 891820485338775620) (lf 12819243183)) (node (lf 114912724082885) (lf 136351656640566) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144050661371723958) (lf 90170020102166) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 48930482233367) (lf 1035927979182309430) (lf 7969930269934786052116) (lf 48930482233367)) (node (lf 105015777091751) (lf 139653412601880) (lf 105015777091751) (lf 105015777091751)) (node (lf 186922882998340) (lf 1080983770222166080) (lf 186922882998340) (lf 186922882998340)) (node (lf 3440925) (lf 6493884492663606050824) (lf 3440925) (lf 3440925))) (node (node (lf 14966841503) (lf 1080973870792310856) (lf 7969714100451206758426) (lf 14966841503)) (node (lf 35738356162593) (lf 1080983767806246940) (lf 35738356162593) (lf 35738356162593)) (node (lf 1679517) (lf 8855473095452583051340) (lf 1679517) (lf 1679517)) (node (lf 3375445) (lf 6272631650169745866760) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 8191093033839028895752) (lf 155653)) (node (lf 53328528793625) (lf 954875280248963148) (lf 891797395594592282) (lf 53328528793625)) (node (lf 106115691389089) (lf 123155772080156) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393488019486) (lf 9150666036628746534988) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1138699) (lf 112155286503435) (lf 7305577262904345001996) (lf 1138699)) (node (lf 15503515811) (lf 139653278367755) (lf 8191327237512327004198) (lf 15503515811)) (node (lf 127007486189767) (lf 1144026467618357300) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108012517094375590) (lf 1117018066544164964) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14027071633) (lf 1026915282100977708) (lf 6272586620770541846548) (lf 14027071633)) (node (lf 12819226791) (lf 136351925075992) (lf 972885278631592004) (lf 12819226791)) (node (lf 114912724033677) (lf 12886425664) (lf 114912724033677) (lf 114912724033677)) (node (lf 206716307046488) (lf 104463671476246) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 48930482233353) (lf 1116992772475125814) (lf 6051252714582900473878) (lf 48930482233353)) (node (lf 105015642742935) (lf 139654083772440) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530437) (lf 1144037463540105280) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244321) (lf 7969624018563054534664) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 3391845) (lf 8191120055436793167880) (lf 1335431)) (node (lf 123708011454609) (lf 14227767307) (lf 972878685319921696) (lf 123708011454609)) (node (lf 13624729795) (lf 98967589650476) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 8486511196778003169364) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552868493) (lf 126452897726488) (lf 7969687071156861091852) (lf 112711552868493)) (node (lf 828759099600830600) (lf 1117024658043895920) (lf 101166881767472) (lf 828759099600830600)) (node (lf 57729259986953) (lf 1117012566435889204) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860028488) (lf 8855473106447699329120) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 7748434236364146507923) (lf 900818890849321012) (lf 7674566191972782178324) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 1117002666804314136) (lf 999910174930747466) (lf 16174686383)) (node (lf 14966989007) (lf 131953878499414) (lf 14966989007) (lf 14966989007)) (node (lf 3187075) (lf 10738270240) (lf 3187075) (lf 3187075))) (node (node (lf 6862900449933387776138) (lf 126456320581734) (lf 7969741119849947774998) (lf 6862900449933387776138)) (node (lf 16711622837) (lf 9150395794262824747036) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882133) (lf 9150503904843137646664) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178801) (lf 7969660047360073564168) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 7969849198544423469064) (lf 4630618117)) (node (lf 12013887651) (lf 131950455947350) (lf 936836690403262496) (lf 12013887651)) (node (lf 112713432342723) (lf 1144030865128063020) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 123159932829782) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302673) (lf 864776899690758172) (lf 7969786150348663422988) (lf 1302673)) (node (lf 26941055131685) (lf 10469212184) (lf 936857586492899398) (lf 26941055131685)) (node (lf 119310502125705) (lf 17047126068) (lf 119310502125705) (lf 119310502125705)) (node (lf 9372026984762097385646) (lf 131956831289446) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 99516339626117) (lf 1035926877187244039) (lf 7969759133148945661972) (lf 99516339626117)) (node (lf 12550856883) (lf 123151745466392) (lf 12550856883) (lf 12550856883)) (node (lf 101553901283135817486237712) (lf 1080990366889279590) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326217) (lf 12349472816) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 954868683179196480) (lf 7969849206241004863510) (lf 88521223397517)) (node (lf 1432179870104207390) (lf 7822320292945868685340) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 66526963769369) (lf 125357748158536) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277119) (lf 7969669054559328321544) (lf 3277119) (lf 3277119)))) (node (node (node (lf 319495) (lf 136348502523915) (lf 8191264170624869285896) (lf 319495)) (node (lf 15369412773) (lf 17047437323) (lf 936849888703545382) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 981884786404933684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369535652) (lf 15435874390) (lf 15369535652) (lf 15369535652))) (node (node (lf 3288473613) (lf 1026906483658555403) (lf 5682272796012252938260) (lf 3288473613)) (node (lf 3288719403) (lf 900818886352863256) (lf 7674737351848366751806) (lf 3288719403)) (node (lf 981897982156300426) (lf 116560447045686) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023603) (lf 12349177868) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 900819990092513334) (lf 7969876226739257507860) (lf 84023517546408279781031942)) (node (lf 828761849185206420) (lf 1080987063388209176) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8265082710607389065360) (lf 8486457142587358347328) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293463) (lf 118761215164496) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 139650862735424) (lf 8191291199919214952470) (lf 6375596055)) (node (lf 140200551866543) (lf 9150539909450900865052) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245001371) (lf 139651667640396) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195211) (lf 828750301493461000) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3490135) (lf 7231871349203642138632) (lf 548875)) (node (lf 53330676293661) (lf 1026932874287022156) (lf 828753601639006240) (lf 53330676293661)) (node (lf 106115624272032) (lf 8486529180390187106332) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202833862815) (lf 1026937269984608340) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 614411) (lf 116557561364504) (lf 5903633720499123699724) (lf 614411)) (node (lf 127005875298467) (lf 15436177510) (lf 7305703380186586021930) (lf 127005875298467)) (node (lf 1035941177416278150) (lf 116560312827956) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755045) (lf 139653413552230) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 1116987274648551468) (lf 7305604288900155785236) (lf 1543675923)) (node (lf 35737416622125) (lf 119859652853784) (lf 8191264204709729747014) (lf 35737416622125)) (node (lf 1695823) (lf 139651400024136) (lf 1695823) (lf 1695823)) (node (lf 136905708208312) (lf 130851950936086) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10330573015638421438472) (lf 109963646132296) (lf 7010483406417541988374) (lf 10330573015638421438472)) (node (lf 9076653869361651925142) (lf 7822194192156302082076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295802005) (lf 9150611986836148224064) (lf 14295802005) (lf 14295802005)) (node (lf 3211559) (lf 5682263782215928414216) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3539301) (lf 7453277314084833198088) (lf 1597579)) (node (lf 8265006124671624773776) (lf 1117009263874179083) (lf 7969849211738563002400) (lf 8265006124671624773776)) (node (lf 15235375299) (lf 119859251085356) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401054597152) (lf 8486529211176512684116) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 6346382602072256233604) (lf 1138712) (lf 7305631306099873546252) (lf 6346382602072256233604)) (node (lf 101166882275464) (lf 139654620831864) (lf 7674737344151785357360) (lf 101166882275464)) (node (lf 57730333745221) (lf 123157382692916) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503521126143398363182) (lf 17047486560) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29139004497941) (lf 954862082686615563) (lf 828752501322055700) (lf 29139004497941)) (node (lf 16174686381) (lf 1117004865827602456) (lf 999917871512141912) (lf 16174686381)) (node (lf 16040714443) (lf 131956026589296) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 114360215797796) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 131953878687856) (lf 7969786155846221561878) (lf 1286173)) (node (lf 105015911276699) (lf 119859250954268) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348761) (lf 9150539933640156676168) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375413) (lf 5682272789415183171592) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 7969876220142187741192) (lf 10000343173)) (node (lf 55528894341157) (lf 136348770959446) (lf 1071944679627227168) (lf 55528894341157)) (node (lf 125907840311491) (lf 1116987273641639980) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 131956025983062) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433739) (lf 918820095219302428) (lf 7969849200743446724620) (lf 1433739)) (node (lf 1351106279510458404) (lf 810742494416699416) (lf 1071965575314260038) (lf 1351106279510458404)) (node (lf 119311039013001) (lf 1008908583326974006) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454063665) (lf 1144046262183395430) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954848892909928580) (lf 12080734260) (lf 882806691967041556) (lf 954848892909928580)) (node (lf 12550824083) (lf 131948912230424) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573321) (lf 2080954) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260685) (lf 12752191550) (lf 3260685) (lf 3260685))) (node (node (lf 10805813397) (lf 119859653435456) (lf 7305793441184017317910) (lf 10805813397)) (node (lf 106115691405495) (lf 1144024266984456220) (lf 106115691405495) (lf 106115691405495)) (node (lf 136903762026697) (lf 126457259802696) (lf 136903762026697) (lf 136903762026697)) (node (lf 3440961) (lf 5903651732698609958920) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1368199) (lf 94567060045848) (lf 936823496263729160) (lf 1368199)) (node (lf 125906229436549) (lf 15033171979) (lf 1071957877524906022) (lf 125906229436549)) (node (lf 1630279) (lf 12483723316) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 16643981398) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957257) (lf 10469212171) (lf 6272568606372032331796) (lf 5435957257)) (node (lf 3154468903) (lf 1026919677798285336) (lf 7969903271426765963326) (lf 3154468903)) (node (lf 44535388921925) (lf 1008926175513018422) (lf 44535388921925) (lf 44535388921925)) (node (lf 135255098540210) (lf 87970862596116) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 100065692762246) (lf 100064618528822) (lf 7969885233938512265236) (lf 100065692762246)) (node (lf 34638307581975) (lf 15301640216) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 119859653034048) (lf 14698586323) (lf 14698586323)) (node (lf 3522841) (lf 5460866824533992112136) (lf 3522841) (lf 3522841))) (node (node (lf 12819112095) (lf 119860190306376) (lf 999881587628425238) (lf 12819112095)) (node (lf 7084410014100092207262) (lf 1035913683047989276) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1794253) (lf 1117012568046501964) (lf 1794253) (lf 1794253)) (node (lf 3391821) (lf 7453205256490795139080) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7969741112153366380552) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 1117004866834595916) (lf 747685506053357600) (lf 53330676293649)) (node (lf 1597507) (lf 126454307012636) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 1117009263874195540) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1663115) (lf 14630838296) (lf 7969669056758351577100) (lf 1663115)) (node (lf 11208532105) (lf 139653412872294) (lf 101166479114282) (lf 11208532105)) (node (lf 48933166964805) (lf 119858847727668) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 1117024663613931632) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 819754097556504628) (lf 6051252713483388846100) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 1080969471201902616) (lf 8191291226307494019142) (lf 11215908654132681342992)) (node (lf 5302214727) (lf 1080976073238118476) (lf 5302214727) (lf 5302214727)) (node (lf 140204310388927) (lf 12349292570) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1270031589404983306) (lf 12483354710) (lf 8191075027137100775446) (lf 1270031589404983306)) (node (lf 106115288719541) (lf 9150359765465805717532) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106488855) (lf 9150620994035402981440) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326247) (lf 6272559592575707807752) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 882806691161735176) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 14630436875) (lf 882793494874718240) (lf 2617548835)) (node (lf 46734412161093) (lf 9150449846254446313516) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179345) (lf 126458065109076) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7527046286980775231620) (lf 17046757400) (lf 8191075021639542636556) (lf 7527046286980775231620)) (node (lf 102816082665643) (lf 864776894657298456) (lf 972874283515314224) (lf 102816082665643)) (node (lf 48933703852041) (lf 125356405981236) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735759) (lf 9150621013826612281444) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801155093) (lf 98965375336500) (lf 738671709728833556) (lf 46732801155093)) (node (lf 16174817457) (lf 1008922871206674456) (lf 16174817457) (lf 16174817457)) (node (lf 1712209) (lf 1035951072080609376) (lf 1712209) (lf 1712209)) (node (lf 3482023) (lf 104464745218086) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 136351925075979) (lf 882806692101259286) (lf 18143888187405)) (node (lf 104466155454618) (lf 7822284264148849655836) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287332425) (lf 14631370824) (lf 53332287332425) (lf 53332287332425)) (node (lf 3506485) (lf 6272568599774962565128) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 7453376393276635529224) (lf 11074117765)) (node (lf 12148056227) (lf 125358956118027) (lf 101166076461092) (lf 12148056227)) (node (lf 125908377215173) (lf 9150593961442522431532) (lf 125908377215173) (lf 125908377215173)) (node (lf 195720049893444) (lf 1035951066443415638) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 1695879) (lf 85770967367708) (lf 7674737324360576057356) (lf 1695879)) (node (lf 95119232770189) (lf 954857684640038936) (lf 999913478834339920) (lf 95119232770189)) (node (lf 972888033719779464) (lf 981890284097372214) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507191877809) (lf 17047683192) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954862087519248516) (lf 1116991672963498036) (lf 972878684514615316) (lf 954862087519248516)) (node (lf 20669964308) (lf 125358956118040) (lf 20669964308) (lf 20669964308)) (node (lf 132505178579145) (lf 8265042170506912530496) (lf 132505178579145) (lf 132505178579145)) (node (lf 3211535) (lf 14497022040) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 1026926277217255488) (lf 7453376400973216923670) (lf 2214846491)) (node (lf 106115691372719) (lf 1144026466007744540) (lf 106115691372719) (lf 106115691372719)) (node (lf 136354476007636) (lf 131954818023496) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195205) (lf 6493947543058389352456) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760533807327459983364) (lf 100064618266648) (lf 1071931485487693832) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 15301927012) (lf 7674737338654227218470) (lf 56628540137507)) (node (lf 56630687883331) (lf 105565196386356) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526567) (lf 1026943874973335648) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731940489) (lf 139648446816284) (lf 7305586274501646270484) (lf 9731940489)) (node (lf 7449468967) (lf 1116991671687872536) (lf 7674737355146901635140) (lf 7449468967)) (node (lf 1495239061920104516) (lf 1080983769551077430) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17114783975) (lf 114359142055956) (lf 17114783975) (lf 17114783975))) (node (node (lf 13745439023113) (lf 1026920779659116598) (lf 8191264177221939052564) (lf 13745439023113)) (node (lf 170427993604118) (lf 15435874328) (lf 170427993604118) (lf 170427993604118)) (node (lf 14698569875) (lf 1008926176184107072) (lf 14698569875) (lf 14698569875)) (node (lf 3293467) (lf 6051162634893771505672) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 1035937874518523976) (lf 7231844337501482516506) (lf 14966579355)) (node (lf 9371810785588483047582) (lf 1026940572277702684) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1843357) (lf 8855464088253328293964) (lf 1843357) (lf 1843357)) (node (lf 3244369) (lf 720650714149552136) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 6494019600652427411464) (lf 1335429)) (node (lf 106113677910173) (lf 1008922873824018516) (lf 882806692772347936) (lf 106113677910173)) (node (lf 13356277955) (lf 136349911810076) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 14631469140) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 123151744958475) (lf 7231817308207136849932) (lf 81000834017446539126980612)) (node (lf 12416589989) (lf 16644104312) (lf 909820590197129258) (lf 12416589989)) (node (lf 57729796874311) (lf 1026940573888315444) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 125359358771296) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013723795) (lf 864790093561856052) (lf 828750302298767380) (lf 12013723795)) (node (lf 11216124835161333661712) (lf 109956934729752) (lf 999907975907491910) (lf 11216124835161333661712)) (node (lf 7449731143) (lf 1080980471284629588) (lf 7449731143) (lf 7449731143)) (node (lf 140204243271870) (lf 96767761055776) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 102815008776339) (lf 14631256203) (lf 738672809240461334) (lf 102815008776339)) (node (lf 136902151184567) (lf 8412526031313100505116) (lf 136902151184567) (lf 136902151184567)) (node (lf 1540279456911376406) (lf 17047224384) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3309867) (lf 7231790284410349322248) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 999900281473581064) (lf 2483101701)) (node (lf 11476967587) (lf 126452897726550) (lf 8191246169420499304480) (lf 11476967587)) (node (lf 55531042021381) (lf 981901278542725164) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101272225) (lf 136353669906516) (lf 15101272225) (lf 15101272225))) (node (node (lf 647215) (lf 810733704162213916) (lf 738667311682322444) (lf 647215)) (node (lf 837765199746654346) (lf 119857236639768) (lf 891820490707484740) (lf 837765199746654346)) (node (lf 119310502125765) (lf 8855473082258443518004) (lf 119310502125765) (lf 119310502125765)) (node (lf 1144046262788341966) (lf 17047519332) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 83418980732527781374738436) (lf 1008905281637974068) (lf 8191102047635353419796) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 1080980466318344216) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 15302344804) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211529) (lf 12349423658) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635340) (lf 17047175307) (lf 999900282413105174) (lf 1279039888305635340)) (node (lf 1564735) (lf 105563585773596) (lf 1564735) (lf 1564735)) (node (lf 48933972287513) (lf 123158724870216) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424567) (lf 7231799291609604079624) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 85770966892555) (lf 891787499989942280) (lf 13221798021)) (node (lf 12148121765) (lf 131956026204272) (lf 972867686445547556) (lf 12148121765)) (node (lf 125907840311429) (lf 8855473077860397006892) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369781444) (lf 139653009899606) (lf 15369781444) (lf 15369781444))) (node (node (lf 7600842271574581133446) (lf 119857237549084) (lf 8191264172823892541452) (lf 7600842271574581133446)) (node (lf 96768634470540) (lf 1035922479140667416) (lf 118759604682840) (lf 96768634470540)) (node (lf 12175202411205714526218) (lf 109963377180726) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132507124760752) (lf 108860778528776) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 47832447000599) (lf 102266796302390) (lf 7969849205141493235732) (lf 47832447000599)) (node (lf 99517816152213) (lf 17047437336) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085524113) (lf 112163071557696) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195157) (lf 114361960628286) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 12885426187) (lf 891795196571336726) (lf 2080595991)) (node (lf 140200686117023) (lf 8412670146501176623132) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070875) (lf 981901280690208844) (lf 14967070875) (lf 14967070875)) (node (lf 3260743) (lf 6051252706886319079432) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9731907717) (lf 105557411430411) (lf 6124985642184786214924) (lf 9731907717)) (node (lf 10847144912192639614982) (lf 1117018060974129252) (lf 909818391173873702) (lf 10847144912192639614982)) (node (lf 98531217821735768226848774) (lf 8855337974269622157364) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 139653010899040) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715081) (lf 819749699509993516) (lf 8191029990041315360788) (lf 10805715081)) (node (lf 16040468655) (lf 14631256088) (lf 7969930296323065118788) (lf 16040468655)) (node (lf 14027432139) (lf 17047142454) (lf 14027432139) (lf 14027432139)) (node (lf 2039929) (lf 91269531746326) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346057) (lf 12214919222) (lf 936830093333495828) (lf 48929945346057)) (node (lf 105015777091735) (lf 16107044888) (lf 105015777091735) (lf 105015777091735)) (node (lf 186922882998292) (lf 8486511185782886891584) (lf 186922882998292) (lf 186922882998292)) (node (lf 3490077) (lf 7231754255613330292744) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627843104918) (lf 1117002667811340360) (lf 972878684917268506) (lf 8191210140627843104918)) (node (lf 175926223028272) (lf 1117012564825276444) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008926177527169180) (lf 9150621000632472748108) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3391829) (lf 6493992579054663139336) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 6272640657369000624136) (lf 286725)) (node (lf 53330676293663) (lf 112155958018059) (lf 972862188887408666) (lf 53330676293663)) (node (lf 106115691323553) (lf 8855446047466539712540) (lf 106115691323553) (lf 106115691323553)) (node (lf 1576312102153994270) (lf 1144050658485141580) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 106507) (lf 112159514787864) (lf 7453151215494289850380) (lf 106507)) (node (lf 12282355879) (lf 139653278687332) (lf 972868785957175334) (lf 12282355879)) (node (lf 927851487757353094) (lf 981901279079596084) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1108016365720617126) (lf 139653279334500) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14027202705) (lf 1026915282369413164) (lf 828747003763834900) (lf 14027202705)) (node (lf 16040452263) (lf 17047175192) (lf 999906876395864132) (lf 16040452263)) (node (lf 14027432077) (lf 1026930678686318664) (lf 14027432077) (lf 14027432077)) (node (lf 136905775325369) (lf 114359276273686) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330573015638421454868) (lf 139650190983175) (lf 6125039690877872898070) (lf 10330573015638421454868)) (node (lf 135802505322663) (lf 139654620708888) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368581) (lf 8486529200181396406336) (lf 14564368581) (lf 14564368581)) (node (lf 3277089) (lf 8190984947447971807240) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3424613) (lf 8781415865796572561416) (lf 1597575)) (node (lf 864779649745649808) (lf 14228217940) (lf 999900283084193824) (lf 864779649745649808)) (node (lf 14161600707) (lf 9150395803058917769260) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315920) (lf 123159530176596) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293049477) (lf 126453166161944) (lf 6272613637970259607564) (lf 95118293049477)) (node (lf 101166882275492) (lf 1117024658312331376) (lf 7305766433879904206896) (lf 101166882275492)) (node (lf 48933703852101) (lf 139652607934516) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 1144040764222521440) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 918833289090400308) (lf 7969714097152671875092) (lf 1220629)) (node (lf 132504104607919) (lf 139651399090200) (lf 1071967769371410506) (lf 132504104607919)) (node (lf 16040730831) (lf 17047175254) (lf 16040730831) (lf 16040730831)) (node (lf 3195139) (lf 130852622024736) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 1523847) (lf 8191102048734865047574) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 1144013271868014620) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603545) (lf 954873077937373256) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211569) (lf 8191020976244990836744) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 8191210127429340741640) (lf 2483200005)) (node (lf 15235113123) (lf 131950724382806) (lf 8191327234213792120864) (lf 15235113123)) (node (lf 117111478853827) (lf 119858310856748) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 125358956118102) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433745) (lf 900805696441352220) (lf 891813890684928012) (lf 1433745)) (node (lf 26941055131661) (lf 1080949679992307736) (lf 972886383511928902) (lf 26941055131661)) (node (lf 119311039013061) (lf 1144046258827952180) (lf 119311039013061) (lf 119311039013061)) (node (lf 1144045712428351662) (lf 136354877866086) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117110136348821) (lf 1035926879402246196) (lf 828759098391920660) (lf 117110136348821)) (node (lf 12282388643) (lf 125351037157400) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461298454544) (lf 139653413290086) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178765) (lf 104465416306736) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 954868683447631936) (lf 8191210135125922136086) (lf 86322065875085)) (node (lf 1432179870104141854) (lf 8265042150715703230492) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 66526426767385) (lf 8855464086054305038408) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309887) (lf 8191029983444245594120) (lf 3309887) (lf 3309887)))) (node (node (node (lf 581639) (lf 17046757387) (lf 909801898499457032) (lf 581639)) (node (lf 15369281669) (lf 1026943869403299936) (lf 972878685722574886) (lf 15369281669)) (node (lf 8412670170696942895236) (lf 100067638165556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1080990361923141718) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 1026906486276390940) (lf 5903633724897170210836) (lf 5435957261)) (node (lf 3288719399) (lf 98961818288152) (lf 7969885257028256448574) (lf 3288719399)) (node (lf 981896882577490058) (lf 1144030865799151670) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 118756651761676) (lf 1859795) (lf 1859795))) (node (node (lf 100615985488019) (lf 918834388602028086) (lf 882786897804951572) (lf 100615985488019)) (node (lf 99517749035156) (lf 1117015860944044056) (lf 99517749035156) (lf 99517749035156)) (node (lf 8855446076609906966672) (lf 116561118134336) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3326231) (lf 13959495760) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 918844284206678088) (lf 936831192845123606) (lf 6375858207)) (node (lf 140200551866527) (lf 1144030864054321180) (lf 140200551866527) (lf 140200551866527)) (node (lf 999919527894007962) (lf 1008926176989413452) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244363) (lf 7010483398720960593928) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3539287) (lf 7305658325498614562824) (lf 286739)) (node (lf 35736342700049) (lf 1026932874555457612) (lf 7305658338692754096160) (lf 35736342700049)) (node (lf 106115624206496) (lf 125354795368476) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202699612367) (lf 1035944469373567060) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1155211) (lf 9060401176) (lf 6493929530858903093260) (lf 1155211)) (node (lf 8486322024707295297670) (lf 1080990363466727526) (lf 7969786166841337839658) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 8855392017465150701620) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273498697) (lf 16107913328) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 7453178241490100633620) (lf 1812111379)) (node (lf 62126769446959) (lf 1008911876090232856) (lf 909835983359918150) (lf 62126769446959)) (node (lf 5436465223) (lf 954875283671515212) (lf 5436465223) (lf 5436465223)) (node (lf 136905708208312) (lf 90170288537626) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1269787) (lf 109963646165064) (lf 7305631311597431685142) (lf 1269787)) (node (lf 9076626847213796245654) (lf 981879287236100124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 972894631594852500) (lf 1144039662563393600) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227943) (lf 5903624711100845686792) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3457383) (lf 7674638242969750470664) (lf 1335443)) (node (lf 1008911880453079184) (lf 139652204912724) (lf 7305793446681575456800) (lf 1008911880453079184)) (node (lf 8338874188302428700867) (lf 12483657772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321433) (lf 125358553464916) (lf 15101321433) (lf 15101321433))) (node (node (lf 7526974222789667537028) (lf 131950455947288) (lf 7453205258689818394636) (lf 7526974222789667537028)) (node (lf 101166882259080) (lf 139654620708875) (lf 7969885249331675054128) (lf 101166882259080)) (node (lf 48933166948361) (lf 8855446060660679245876) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203907735783) (lf 9150666047623862812768) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46731190542357) (lf 954862086377865268) (lf 7453223277486374420500) (lf 46731190542357)) (node (lf 132504104607917) (lf 139651667558424) (lf 1071975465952804952) (lf 132504104607917)) (node (lf 14966972615) (lf 136354073100408) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 130852890460196) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 131953878499339) (lf 8191147084731138834454) (lf 18143888236565)) (node (lf 105015911211163) (lf 12483526684) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882121) (lf 1008916274136924232) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391797) (lf 5903633718300100444168) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 8191237149027105013768) (lf 11074084997)) (node (lf 55528894275589) (lf 17046757462) (lf 7969759141945038684196) (lf 55528894275589)) (node (lf 125908377182403) (lf 1008926174841929772) (lf 125908377182403) (lf 125908377182403)) (node (lf 1035953273856082082) (lf 136354072559702) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1695883) (lf 954848891969896476) (lf 7305793435686459179020) (lf 1695883)) (node (lf 1351106279510409228) (lf 864785690750451736) (lf 972888582535184458) (lf 1351106279510409228)) (node (lf 972891882211819716) (lf 1026922981836488758) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1657386792662138960) (lf 1144050660229972070) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 954862087519248530) (lf 1080962875944468532) (lf 891813891221798932) (lf 954862087519248530)) (node (lf 6863008549520194945170) (lf 136347495612440) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178595529) (lf 1117024661466447984) (lf 132505178595529) (lf 132505178595529)) (node (lf 3293453) (lf 13154844740) (lf 3293453) (lf 3293453))) (node (node (lf 10805813389) (lf 119859652853771) (lf 7674728322658879438870) (lf 10805813389)) (node (lf 106115691405487) (lf 7822338307344378200092) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904298930377) (lf 8855473093253559795784) (lf 136904298930377) (lf 136904298930377)) (node (lf 3506497) (lf 6051225685288554807304) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1630343) (lf 94567328481304) (lf 8191327221019652587528) (lf 1630343)) (node (lf 8412526040113556504708) (lf 1117015861950873696) (lf 7969849215037097885734) (lf 8412526040113556504708)) (node (lf 47833655337027) (lf 1080966177230815284) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808136231) (lf 2080854) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 1080949681536499740) (lf 6493929535256949604372) (lf 3288604689)) (node (lf 4228243499) (lf 1035926877187244056) (lf 936853183077679166) (lf 4228243499)) (node (lf 44535388921869) (lf 1026940574022533174) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114800375) (lf 90169885884436) (lf 17114800375) (lf 17114800375))) (node (node (lf 100066162565254) (lf 119858982346806) (lf 8191246162823429537812) (lf 100066162565254)) (node (lf 1396149973036613654) (lf 1080989262411497496) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 14295916739) (lf 12885606464) (lf 14295916739) (lf 14295916739)) (node (lf 3162395) (lf 5534653800828964536328) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 119860190339144) (lf 1071939182069088278) (lf 14966595743)) (node (lf 9371810785588751548590) (lf 10469687324) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1794205) (lf 9150593979034708475980) (lf 1794205) (lf 1794205)) (node (lf 3440973) (lf 7674566185375712411656) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 8191102041038283653128) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 116557292945492) (lf 7305676353091263610912) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 8855473069064303984668) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479582) (lf 139652204511316) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 42334217805837) (lf 14629928971) (lf 675616916899020812) (lf 42334217805837)) (node (lf 12416589991) (lf 139653412905062) (lf 7305793452179133595690) (lf 12416589991)) (node (lf 57729259987013) (lf 1008905279020646452) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 139654084640880) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013707411) (lf 102266662084660) (lf 6125039689778361270292) (lf 12013707411)) (node (lf 11216124835161333678124) (lf 1116998268757737496) (lf 936857581124190278) (lf 11216124835161333678124)) (node (lf 6375989323) (lf 1008922877246570580) (lf 6375989323) (lf 6375989323)) (node (lf 140204310257855) (lf 114359544709146) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 102815008792731) (lf 12483387478) (lf 720658410730946582) (lf 102815008792731)) (node (lf 12416639157) (lf 1144008873821437980) (lf 12416639157) (lf 12416639157)) (node (lf 52232641372183) (lf 1144040762075037760) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162411) (lf 6493920521460625080328) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3342697) (lf 891813890416492552) (lf 1089541)) (node (lf 2885984291) (lf 123154362794070) (lf 7453376406470775062560) (lf 2885984291)) (node (lf 55530505183301) (lf 9150485875051465343020) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025179297) (lf 8855473099850629562452) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 385035) (lf 17046790168) (lf 7231862344203410636812) (lf 385035)) (node (lf 102815948431523) (lf 900805692213133336) (lf 936853188446388286) (lf 102815948431523)) (node (lf 57729796874249) (lf 8855464075059188760628) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203907735727) (lf 1144040764490956900) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801187861) (lf 119858848129076) (lf 828753600833699860) (lf 46732801187861)) (node (lf 16174686353) (lf 1026937269984591896) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412365) (lf 15033909344) (lf 53331750412365) (lf 53331750412365)) (node (lf 3514795) (lf 114360350015526) (lf 3514795) (lf 3514795))) (node (node (lf 10477894764999764770828) (lf 136351925231736) (lf 891813891356016662) (lf 10477894764999764770828)) (node (lf 104466155389082) (lf 864776896133988380) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769429) (lf 1080983770759037000) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522869) (lf 6493929528659879837704) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 7674737322161552801800) (lf 13221601413)) (node (lf 15369281699) (lf 125358956437604) (lf 7674737337554715590692) (lf 15369281699)) (node (lf 117111478853765) (lf 1144037462197927980) (lf 117111478853765) (lf 117111478853765)) (node (lf 195720049893412) (lf 15033172054) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 1433759) (lf 85771235803164) (lf 7969885229540465754124) (lf 1433759)) (node (lf 97318390243469) (lf 94563771711512) (lf 114361558171728) (lf 97318390243469)) (node (lf 972891882211819656) (lf 105565330604086) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16175186128) (lf 1144050660901060720) (lf 16175186128) (lf 16175186128))) (node (node (lf 1237015) (lf 139650057429044) (lf 999900282278887444) (lf 1237015)) (node (lf 169328347742228) (lf 126458467762200) (lf 169328347742228) (lf 169328347742228)) (node (lf 114912724066449) (lf 8412616123096857378880) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244303) (lf 14899675230) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 1035933476472012864) (lf 7674737329858134196246) (lf 2214846487)) (node (lf 106115691372703) (lf 954848888681562140) (lf 106115691372703) (lf 106115691372703)) (node (lf 136354006204616) (lf 136352864600136) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162439) (lf 7305604282303086018568) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205138888510980100) (lf 12483354648) (lf 5534689831825006821388) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 15301640203) (lf 7969885243834116915238) (lf 56628540203047)) (node (lf 56630687948871) (lf 7822320306140008218676) (lf 56630687948871) (lf 56630687948871)) (node (lf 127008828350631) (lf 1035951074228093024) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715085) (lf 139648445939723) (lf 7453160227091591118868) (lf 10805715085)) (node (lf 7449600047) (lf 139650056749080) (lf 7969885260326791331908) (lf 7449600047)) (node (lf 1495239061920104460) (lf 125356540198966) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 17114783927) (lf 118757188632596) (lf 17114783927) (lf 17114783927))) (node (node (lf 48929945346069) (lf 1026920779927552054) (lf 909808495569223700) (lf 48929945346069)) (node (lf 101717107957927) (lf 1080990361923141656) (lf 101717107957927) (lf 101717107957927)) (node (lf 981901281160872082) (lf 1026940574693621824) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326235) (lf 6124949611188743929864) (lf 3326235) (lf 3326235))) (node (node (lf 12819095703) (lf 13422878792) (lf 7305631313796454940698) (lf 12819095703)) (node (lf 9371806279240076607646) (lf 1035947771532460060) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1745101) (lf 9150611993433217990732) (lf 1745101) (lf 1745101)) (node (lf 3293521) (lf 8781370829800298774536) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 7231889363602151653384) (lf 1597573)) (node (lf 123708011454623) (lf 1026937272333533268) (lf 891813892027105312) (lf 123708011454623)) (node (lf 13624713411) (lf 17046929436) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1080983771564343380) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 86321394720901) (lf 123154631229464) (lf 7305604284502109274124) (lf 86321394720901)) (node (lf 11879620745) (lf 16644137080) (lf 972870984980430890) (lf 11879620745)) (node (lf 44535120453641) (lf 1035947773143072820) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196226605860044900) (lf 8855464099248444571744) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14161207443) (lf 864790088797028363) (lf 7231844334202947633172) (lf 14161207443)) (node (lf 11879702701) (lf 119860189790232) (lf 8781650087062056714310) (lf 11879702701)) (node (lf 7449862223) (lf 139652205330516) (lf 7449862223) (lf 7449862223)) (node (lf 140204243140798) (lf 12349341728) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 120407194820755) (lf 123157785698400) (lf 828753600967917590) (lf 120407194820755)) (node (lf 16711622839) (lf 8486313007608072929308) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 9150666030031676768320) (lf 1777753) (lf 1777753)) (node (lf 3391789) (lf 7305577260705321746440) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 101164197412872) (lf 4630585349)) (node (lf 12013838499) (lf 126453166162006) (lf 891800694129475616) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 8265096202707324796972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101206689) (lf 17047388244) (lf 15101206689) (lf 15101206689))) (node (node (lf 81605370723245044590002182) (lf 819740903148535836) (lf 7969741114352389636108) (lf 81605370723245044590002182)) (node (lf 837764100167843978) (lf 1008892084880637976) (lf 936856486981271620) (lf 837764100167843978)) (node (lf 110514274869385) (lf 1144040761269731380) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144046262788341934) (lf 9150666049822886068324) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 99516339626131) (lf 1008905281906409524) (lf 747678908983590932) (lf 99516339626131)) (node (lf 12550840499) (lf 1117009263874179096) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192777) (lf 1080989267377651812) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227913) (lf 104465013653546) (lf 3227913) (lf 3227913))) (node (node (lf 1279038238836817932) (lf 900825487650652224) (lf 101165136936982) (lf 1279038238836817932)) (node (lf 35738356211759) (lf 8855301932278463594524) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526426865689) (lf 9150593976835685220424) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522871) (lf 7305586267904576503816) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 100064618266635) (lf 8781541966586139164680) (lf 1105927)) (node (lf 11611185285) (lf 136354072559627) (lf 999889284209819684) (lf 11611185285)) (node (lf 125908377182341) (lf 136350985551916) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369781412) (lf 1035953265466703958) (lf 15369781412) (lf 15369781412))) (node (node (lf 1187857) (lf 1008892087498440732) (lf 909804097522712588) (lf 1187857)) (node (lf 95119165653132) (lf 11543085080) (lf 1071975470918910040) (lf 95119165653132)) (node (lf 1486230763019452426) (lf 112162400469046) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16174940336) (lf 9127657480) (lf 16174940336) (lf 16174940336))) (node (node (lf 47832446984211) (lf 102266796335158) (lf 7305793440084505690132) (lf 47832446984211)) (node (lf 101716973625493) (lf 1026943867054456856) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178546321) (lf 9150503900445091135552) (lf 132505178546321) (lf 132505178546321)) (node (lf 3162391) (lf 130854635290686) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 1080969472745799744) (lf 8781541974282720559126) (lf 4228112411)) (node (lf 105015911309487) (lf 8486457122796149047324) (lf 105015911309487) (lf 105015911309487)) (node (lf 14698569931) (lf 116561923440716) (lf 14698569931) (lf 14698569931)) (node (lf 3293511) (lf 6125039683181291503624) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13490004101) (lf 105562444922904) (lf 6272559594774731063308) (lf 13490004101)) (node (lf 10847144912193109417990) (lf 1117018061242564708) (lf 8781559997477323096102) (lf 10847144912193109417990)) (node (lf 98531217821735768159698950) (lf 9150485879449511854132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 1035953273251348580) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11879456905) (lf 102266125246508) (lf 675621314945531924) (lf 11879456905)) (node (lf 11745452199) (lf 125356808634392) (lf 8191291225207982391364) (lf 11745452199)) (node (lf 114912724082829) (lf 119859653853248) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307046488) (lf 93468555034646) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 18143619751945) (lf 1080963975456096310) (lf 972858890352525332) (lf 18143619751945)) (node (lf 101717107859607) (lf 16643981336) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531272257522401300) (lf 123158187999296) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3522845) (lf 7305541231908302716936) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 139651399090183) (lf 101165405372442) (lf 1318945)) (node (lf 175926223028256) (lf 139652607737884) (lf 175926223028256) (lf 175926223028256)) (node (lf 1826911) (lf 131955086458956) (lf 1826911) (lf 1826911)) (node (lf 3424597) (lf 7305649318299359805448) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 6494001586253917896712) (lf 548869)) (node (lf 35736342732825) (lf 112159514869836) (lf 7305649331493499338784) (lf 35736342732825)) (node (lf 106115288670369) (lf 9150593952646429409308) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862875) (lf 119860995211348) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 221195) (lf 116557292929048) (lf 7674512144379207122956) (lf 221195)) (node (lf 15503581351) (lf 15436144742) (lf 999890383721447462) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 8412670159695316156468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 15436824678) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7674638256168252833928) (lf 1035922481624170540) (lf 7010456383720266088468) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 954868679756480536) (lf 7674755370644922777670) (lf 16040583343)) (node (lf 13758931085) (lf 13423296584) (lf 13758931085) (lf 13758931085)) (node (lf 16712122584) (lf 118757322850326) (lf 16712122584) (lf 16712122584))) (node (node (lf 10330573011789929414664) (lf 139650191646774) (lf 6493974572352735019030) (lf 10330573011789929414664)) (node (lf 7010591510958326464662) (lf 6641602571436743295004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368533) (lf 125357211287616) (lf 14564368533) (lf 14564368533)) (node (lf 3309861) (lf 630578721601978376) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3457381) (lf 7231916385199915925512) (lf 1204363)) (node (lf 1008894837821505680) (lf 1080980467862077524) (lf 101165808025632) (lf 1008894837821505680)) (node (lf 15235342531) (lf 1144013272941756460) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315872) (lf 8855446078252865290324) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112711552835717) (lf 1105944) (lf 828750301761896460) (lf 112711552835717)) (node (lf 96768164659336) (lf 139654083960944) (lf 7969849220534656024624) (lf 96768164659336)) (node (lf 57729796874309) (lf 8412724202890844700724) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856897103) (lf 131956428636256) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46730922074131) (lf 918833289358835764) (lf 8191075026037589147668) (lf 46730922074131)) (node (lf 12953460909) (lf 112155958018072) (lf 972891875701358672) (lf 12953460909)) (node (lf 13893198023) (lf 126458468450406) (lf 13893198023) (lf 13893198023)) (node (lf 3219847) (lf 12349374500) (lf 3219847) (lf 3219847))) (node (node (lf 8043618172539944263818) (lf 1523723) (lf 747680008495218710) (lf 8043618172539944263818)) (node (lf 1116998273120780468) (lf 100066027552796) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332287348809) (lf 8265096218100487585864) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244337) (lf 666607518621007880) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 7305793433487435923464) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 136348502523990) (lf 972865487422292000) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 1008900880974135340) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 126458467762262) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695889) (lf 918820094950866972) (lf 972878683977744396) (lf 1695889)) (node (lf 24741897609229) (lf 1116978477548142616) (lf 999907981276201030) (lf 24741897609229)) (node (lf 114912455598217) (lf 918836590779400246) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974385) (lf 17047535718) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 12080701492) (lf 7969786154746709934100) (lf 117110136283269)) (node (lf 12282388627) (lf 126450683002904) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 16107651184) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195149) (lf 108863462883376) (lf 3195149) (lf 3195149))) (node (node (lf 10537361557) (lf 105562176667712) (lf 855766399552307222) (lf 10537361557)) (node (lf 11732417495893667069982) (lf 109961632350236) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709622493385) (lf 9150611991234194735176) (lf 123709622493385) (lf 123709622493385)) (node (lf 3350935) (lf 675614717875765256) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 85770966892568) (lf 7969930263337716285448) (lf 1122439)) (node (lf 125906229502117) (lf 1035951068658057312) (lf 999900283486847014) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 119859251150900) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616135) (lf 139653412601942) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731785) (lf 1035913685262712860) (lf 6051207677487115059220) (lf 2214731785)) (node (lf 4228259887) (lf 119858847449112) (lf 8191246185913173721150) (lf 4228259887)) (node (lf 981897982089117834) (lf 12214517814) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 82473304375316) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 918834388870463542) (lf 7453376399873705295892) (lf 819742003734659206)) (node (lf 101167217803412) (lf 139653009899544) (lf 101167217803412) (lf 101167217803412)) (node (lf 8855446076609906933904) (lf 9150539929242110165056) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3408153) (lf 130855843250256) (lf 3408153) (lf 3408153))) (node (node (lf 10805829787) (lf 954873081225707592) (lf 8191327228716233981974) (lf 10805829787)) (node (lf 140200551833775) (lf 119857237114908) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843419) (lf 14631403596) (lf 1843419) (lf 1843419)) (node (lf 3260747) (lf 7231844327605877866504) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548883) (lf 3162463) (lf 7453232278088559411208) (lf 548883)) (node (lf 53328528744465) (lf 13690830859) (lf 7969741125347505913888) (lf 53328528744465)) (node (lf 869299194036617376) (lf 8855464061865049227292) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202699612319) (lf 14227783764) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1269899) (lf 5771558923) (lf 828744804203675660) (lf 1269899)) (node (lf 11879637157) (lf 1117019160485757030) (lf 891813892698193962) (lf 11879637157)) (node (lf 1646665) (lf 9150539922645040398388) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 16644784248) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812127763) (lf 139649520590892) (lf 7674539170375017906196) (lf 1812127763)) (node (lf 35737416605713) (lf 1035933474257109016) (lf 8781560015069509140550) (lf 35737416605713)) (node (lf 6376005711) (lf 119860459159628) (lf 6376005711) (lf 6376005711)) (node (lf 16711876792) (lf 93468823470106) (lf 16711876792) (lf 16711876792))) (node (node (lf 10404098780955983101962) (lf 116560715481099) (lf 7674566193072293806102) (lf 10404098780955983101962)) (node (lf 9076653869361651826838) (lf 8264916049926136627228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721031) (lf 126456722931776) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260711) (lf 6051198663690790535176) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3178857) (lf 7969786148149640167432) (lf 1597587)) (node (lf 1008911880453062800) (lf 139652204494859) (lf 7674728328156437577760) (lf 1008911880453062800)) (node (lf 1613893) (lf 1116994973712973868) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 9150611997831264501844) (lf 15101321425) (lf 15101321425))) (node (node (lf 7527046280383705464964) (lf 131950724382744) (lf 7674566187574735667212) (lf 7527046280383705464964)) (node (lf 10994466657705893576714) (lf 139654620864632) (lf 8191246178216592326704) (lf 10994466657705893576714)) (node (lf 57729259970569) (lf 1144037462734798900) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192058063) (lf 126459138850916) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29138736029701) (lf 98965106901044) (lf 7674584206371291693076) (lf 29138736029701)) (node (lf 132503030833297) (lf 116554004594712) (lf 1071978764487688286) (lf 132503030833297)) (node (lf 16040714439) (lf 17047437498) (lf 16040714439) (lf 16040714439)) (node (lf 3326211) (lf 96768163708966) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236557) (lf 131953878720624) (lf 792716004769005590) (lf 18143888236557)) (node (lf 102816351084699) (lf 139650460254236) (lf 102816351084699) (lf 102816351084699)) (node (lf 48934106505241) (lf 13422477384) (lf 48934106505241) (lf 48934106505241)) (node (lf 3424565) (lf 6051207670890045292552) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 882780300735184904) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 123159932829707) (lf 7969786163542802956324) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 14631141420) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 17047437398) (lf 1876069) (lf 1876069))) (node (node (lf 1302663) (lf 954848888546885643) (lf 882782499758440460) (lf 1302663)) (node (lf 97318390292645) (lf 900814488306286616) (lf 111063023288394) (lf 97318390292645)) (node (lf 7969930299079227113608) (lf 12483739702) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1657386792662138928) (lf 136355548954736) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 954862087049461892) (lf 1116991672695062580) (lf 909828289731313684) (lf 954862087049461892)) (node (lf 1482805) (lf 17046355992) (lf 1482805) (lf 1482805)) (node (lf 132506252353743) (lf 139654084378736) (lf 132506252353743) (lf 132506252353743)) (node (lf 3326221) (lf 13289062470) (lf 3326221) (lf 3326221))) (node (node (lf 10537312397) (lf 119859653468224) (lf 8191237156723686408214) (lf 10537312397)) (node (lf 106115691405471) (lf 8265060165114212745244) (lf 106115691405471) (lf 106115691405471)) (node (lf 1117015867454554312) (lf 9150620998433449492552) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522881) (lf 6125012661583527231496) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 98965106622488) (lf 972852293282758664) (lf 1122313)) (node (lf 1368103) (lf 1117015860944044043) (lf 882796793409601574) (lf 1368103)) (node (lf 47834058006599) (lf 981890283963154484) (lf 47834058006599) (lf 47834058006599)) (node (lf 1612349146718330950) (lf 1117024657037197398) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 5436088337) (lf 1116978478555529244) (lf 828744804740546580) (lf 5436088337)) (node (lf 7449468971) (lf 12080021528) (lf 8191327250706466537534) (lf 7449468971)) (node (lf 42336231399437) (lf 1035947773277290550) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 12349243412) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 119858981683211) (lf 891794097059708948) (lf 819742003734659206)) (node (lf 170428463505446) (lf 1117018059967332376) (lf 170428463505446) (lf 170428463505446)) (node (lf 14295916691) (lf 1116998268757917760) (lf 14295916691) (lf 14295916691)) (node (lf 3195163) (lf 5682227753418909384712) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 1008916276754251848) (lf 6272613645666841002010) (lf 10671579287)) (node (lf 9371810785588751548574) (lf 139648446414876) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1843413) (lf 8486529206778466173004) (lf 1843413) (lf 1843413)) (node (lf 3457357) (lf 7969714090555602108424) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 747672311913824264) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 119860995612756) (lf 7969786161343779700768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 1144040759659118620) (lf 5033730115) (lf 5033730115)) (node (lf 1144037465621381278) (lf 1008926177526284372) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 80999653353768227677749252) (lf 14630871064) (lf 6272586616372495335436) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 16107233392) (lf 7674737340853250474026) (lf 11879637129)) (node (lf 40136939708425) (lf 12080300084) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 139654621511800) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161191059) (lf 102266661404683) (lf 6272613642368306118676) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 139650862153752) (lf 8191327255104513048646) (lf 11216124826914795126800)) (node (lf 7449731147) (lf 1035944475010842708) (lf 7449731147) (lf 7449731147)) (node (lf 140203773386943) (lf 130852219371546) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102814874558611) (lf 14631256199) (lf 8781370837496880168982) (lf 102814874558611)) (node (lf 136901614297269) (lf 7379508363183486566428) (lf 136901614297269) (lf 136901614297269)) (node (lf 1540282755513507910) (lf 131954281152576) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3195179) (lf 828743704423596040) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3285391) (lf 936849886690279432) (lf 872488965)) (node (lf 2886000675) (lf 125353386082390) (lf 7674737335355692335136) (lf 2886000675)) (node (lf 55531042054213) (lf 112161729380396) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025113761) (lf 1144040763417215060) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 385031) (lf 774704907143184412) (lf 7305649320498383061004) (lf 385031)) (node (lf 6862972516324592599178) (lf 954848888546885656) (lf 972881985465417790) (lf 6862972516324592599178)) (node (lf 57730333745161) (lf 1144039661758087220) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773452495) (lf 131956697071716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801122309) (lf 119858847449099) (lf 7305658332095684329492) (lf 46732801122309)) (node (lf 132504104607889) (lf 1035944469373550616) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750395977) (lf 1080987068354396256) (lf 53331750395977) (lf 53331750395977)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567))) (node (node (lf 10477894764999764770828) (lf 17047175303) (lf 936849887629803542) (lf 10477894764999764770828)) (node (lf 102816283967642) (lf 981890282352541724) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287332377) (lf 1117012567778066504) (lf 53332287332377) (lf 53332287332377)) (node (lf 3359031) (lf 828744803935240200) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 7969885227341442498568) (lf 11074183301)) (node (lf 125905692565667) (lf 1785867) (lf 8191246171619522560036) (lf 125905692565667)) (node (lf 125907571875973) (lf 8486529189186280128556) (lf 125907571875973) (lf 125907571875973)) (node (lf 195719848296484) (lf 1080987063388209238) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1695903) (lf 119857237516316) (lf 8191246158425383026700) (lf 1695903)) (node (lf 96768634470564) (lf 119858310512664) (lf 1071971072872398928) (lf 96768634470564)) (node (lf 972891882211803272) (lf 9150449851752004452406) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16175186096) (lf 82472499068936) (lf 16175186096) (lf 16175186096))) (node (node (lf 47830433718291) (lf 139650056749067) (lf 101165002719252) (lf 47830433718291)) (node (lf 169328347742228) (lf 1785880) (lf 169328347742228) (lf 169328347742228)) (node (lf 132505178579089) (lf 109964048269376) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293455) (lf 1507432) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 1035933476740448320) (lf 7969885235038023893014) (lf 4228128799)) (node (lf 140200686117047) (lf 981901277468983324) (lf 140200686117047) (lf 140200686117047)) (node (lf 136354476007624) (lf 17047289928) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211591) (lf 7453178234893030866952) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205143286557491204) (lf 12483387416) (lf 5682263784414951669772) (lf 9740205143286557491204)) (node (lf 10846928735012479320070) (lf 1080989263955099748) (lf 8191246172719034187814) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 8486403092794760036404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 15034171488) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456909) (lf 139648446849052) (lf 7674521155976508391444) (lf 11879456909)) (node (lf 11879702699) (lf 12214255640) (lf 8191246189211708604484) (lf 11879702699)) (node (lf 1495237412451287052) (lf 1144039661892304950) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577781943) (lf 87970996813846) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 1035927978913873974) (lf 8781559987581718446100) (lf 18143619768329)) (node (lf 101717107957911) (lf 1117019159478976536) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 14631305280) (lf 1744981) (lf 1744981)) (node (lf 3391773) (lf 6272523563778688778248) (lf 3391773) (lf 3391773))) (node (node (lf 14966579351) (lf 13422911560) (lf 7674566195271317061658) (lf 14966579351)) (node (lf 1581121) (lf 14631010332) (lf 1581121) (lf 1581121)) (node (lf 1745053) (lf 126457528238156) (lf 1745053) (lf 1745053)) (node (lf 3342673) (lf 6125057697579801018376) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 7305676339897124077576) (lf 1138823)) (node (lf 106113677893777) (lf 1026937269984591883) (lf 909828290536620064) (lf 106113677893777)) (node (lf 14161584323) (lf 1144050655263916060) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 1117012568583372884) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95118293082253) (lf 125353386082328) (lf 7453178237092054122508) (lf 95118293082253)) (node (lf 12416491657) (lf 2080903) (lf 891813893100847152) (lf 12416491657)) (node (lf 57730333745223) (lf 14631206964) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 1144039664710877280) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013756563) (lf 864790093830291508) (lf 7305631310497920057364) (lf 12013756563)) (node (lf 132503030849709) (lf 1008916274136809496) (lf 8191291228506517274698) (lf 132503030849709)) (node (lf 14027448523) (lf 125356808634454) (lf 14027448523) (lf 14027448523)) (node (lf 140203706269886) (lf 108862389141536) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120409073901723) (lf 125356808921188) (lf 7010510428015306260502) (lf 120409073901723)) (node (lf 12953526453) (lf 98966515908636) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348821) (lf 981896882375196744) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457325) (lf 7453151213295266594824) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1071957875511640072) (lf 1409392645)) (node (lf 15235063971) (lf 1106006) (lf 7969903254934091546656) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 116559775957036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 9150666041026793046100) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1187979) (lf 819740903416971292) (lf 8191102043237306908684) (lf 1187979)) (node (lf 837765199679471754) (lf 1026906483658555416) (lf 972885284000301124) (lf 837765199679471754)) (node (lf 119311039013063) (lf 131953475846196) (lf 119311039013063) (lf 119311039013063)) (node (lf 1080995317645164718) (lf 1144046262049177700) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117108525670547) (lf 1026919677798285323) (lf 828755799856988180) (lf 117108525670547)) (node (lf 12148170915) (lf 139652204494872) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192721) (lf 139653279072356) (lf 62128917192721) (lf 62128917192721)) (node (lf 3260681) (lf 114360618450986) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305586188) (lf 900825487919087680) (lf 1071957876451164182) (lf 1279039888305586188)) (node (lf 35738356211743) (lf 9150449837458353291292) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526963769417) (lf 1144037464076976200) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162431) (lf 7453160220494521352200) (lf 3162431) (lf 3162431)))) (node (node (node (lf 73735) (lf 116557292929035) (lf 7674755336560062316552) (lf 73735)) (node (lf 15369347237) (lf 136354072715384) (lf 828755801064947750) (lf 15369347237)) (node (lf 8412670172896167502018) (lf 17047060524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909249589412) (lf 15301640278) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1140957193) (lf 1008892084880637963) (lf 972854492306014220) (lf 1140957193)) (node (lf 96768634421388) (lf 1116987273641295896) (lf 122058139566174) (lf 96768634421388)) (node (lf 8043708269824413548682) (lf 1144026467752575030) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 81373255860236) (lf 2023651) (lf 2023651))) (node (node (lf 84022336846697872777953286) (lf 864791193073483830) (lf 7453367392674450538516) (lf 84022336846697872777953286)) (node (lf 101167217918116) (lf 1035951066443415576) (lf 101167217918116) (lf 101167217918116)) (node (lf 132506252353681) (lf 954868679890862144) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227927) (lf 13288407110) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 1116998269764829248) (lf 8191264178321450680342) (lf 6375596059)) (node (lf 105015911309471) (lf 116558702215196) (lf 105015911309471) (lf 105015911309471)) (node (lf 14698504347) (lf 9150539935839179931724) (lf 14698504347) (lf 14698504347)) (node (lf 3342663) (lf 6272613635771236352008) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490069641) (lf 109960223064088) (lf 828743704692031500) (lf 13490069641)) (node (lf 88859811120685952352403462) (lf 139653278367751) (lf 8191291208715307974694) (lf 88859811120685952352403462)) (node (lf 113812943986883) (lf 1144024268595068980) (lf 113812943986883) (lf 113812943986883)) (node (lf 1108016365720846502) (lf 15302606948) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14026940553) (lf 864785695783780396) (lf 5903651739295679725588) (lf 14026940553)) (node (lf 12819226795) (lf 1523736) (lf 936856481612562500) (lf 12819226795)) (node (lf 13758980237) (lf 1026926280639807552) (lf 13758980237) (lf 13758980237)) (node (lf 25233924200) (lf 96767089967126) (lf 25233924200) (lf 25233924200))) (node (node (lf 48930482233365) (lf 1116992772206690358) (lf 999880488116797460) (lf 48930482233365)) (node (lf 135802102669463) (lf 2080792) (lf 135802102669463) (lf 135802102669463)) (node (lf 186922681532436) (lf 8855446067257749012544) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178785) (lf 7453115184498247565320) (lf 3178785) (lf 3178785))) (node (node (lf 53328528793629) (lf 139651399606344) (lf 7305793443383040573466) (lf 53328528793629)) (node (lf 175926222913568) (lf 8412724189696705167388) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690001999) (lf 136353133035596) (lf 53332690001999) (lf 53332690001999)) (node (lf 3473749) (lf 7453223270889304653832) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p34182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51ac0d781ad210951ae85681b1224151a603481e902d950a60ee806306d650a2a33c63f04511236036848ca8cb4dcc30b47c590261f123c6c78d10821f023f4c7c70fd11db6428876ca8c7042c0b8815ea8c300bc23353f989364fe29a1c09126854d2e027934aa8bf0c04362545d8a5a1a1a13cc06304f1516e082852101b5516608294578a46036aa2ac32101b5514e19180daa8a31f5439c54478ede1f5aa11c05f288d4f96a118218817b4f9405e53c985d64f22a26c7d70fc7214c3f147d981220bdc06d44e38126138a197c32f01b51d5608082268ea302f43a8875510a2210439c87d9289a11daa27c38307e9139e04984e6a89b001c03a544b8a461862a24c36b0ec55116a2284e68f331cf43cc544786324ddc9e4472b81d21464335872a8fe31fc42a15445804a036a3acc7590179510e05e875110a21ce403a544180be05dc0b0472b8946017c395542582ee5092a1fc75101794f369e68278a877017ca1d543d8e7a1e9a03cc05f00f150ee01d8070a87305dc07382e50ec54fae02f93c2a7b30fe418c47918c4215123b1c05f0ec6204c3c88277001a00149ec476380be1d043b193eaa7cb4f9413e47c3906e1f0a9efc013017a4f7c392479b90261e6aa1bc2fb0d8950d603481f702d11f7e3e387de8ea71d4c05e543385f61b52a18c03900be039c0d680730eb604e2a17d42107fd50b6a058214a8571cf43a45429821e057aa13c2f907e10abe04482aea84b017c07381d5042a057ca11c75f0f051d3e3fb87c70e9d1d363cd88130e994ff604680f705aa4ff2a10c8470f95507ea0e8aef191604b45cf541da83a04ac0998bdea83b2ce409a8ac28e6b1cd4400541b8ad2189a423c849108d1d5e3ab80bc8ff721543fd541981f21b72a0bc68b1a7550561478388a8271a2c99f475b8eb6214c39d54118a4a036aa07c30905551cb6079872c82cf01a40fa837b02cd1e564288794a81b21043c6540b8f061cf6420873ca7ff018c9ff5409820618fc116540781ae0fd2a02c66d0b2a398aa01c351276f4edc37f540180964dba9ffc03900e11d1e4298746a78b4f1418b53fd80a602aa3cbc8530f2d4f969f2878ca7e3088420853e380c64fc23c4c0e305920c5a396c08d009202aa391c7890f221c8c39687390fba4f8a9fdc75501791cae05e87510eaa1c8c39587390fb24f8e9f18074a7f302f423c875527ef21043ec53f583ea01a41bd816ca7e71e4440987dca7e308dc13c53ef8832165423e53ed81b6009c0b453eb80e2000c0af53e9812e0c4c9f3c74710a61e923afc8410ebd4f9642087548f531cb43d453e3800e11e23aec8510eb91c9e0308726a78701c405e93c30e711dc641b8770a7ab4f543c453e190a21e223b7c8530edd1f5642887d4a7bf214c3a9477f8efe085a9eec0ed042a02f49e1877e834f023c0d34727821e02f43a987270ede06429edc11102cd1d863b088370f1d4f660af807127af1d749eac8510e714f4e429875aa7a303b49e353cb81224f2a9b2c09326c94f3e3968790a79b1e4405e872d0ead4f2e17f82ba8353023c0d453c9846e09da0d4c11903514f1e18993c5817a1e8c9e1c8510ea14f0606283f4907b16240a747338e6620f28eec2631be50fbe04781a887db0fbc06a83ec8f7b1ab438d47378e6e1ef28d0d1dd234219a48ed53bf8dda4ef61d28708a777172c38347358e6a21329dcc2090c4d4ede42287ad90aa1eb2398c8470e621f2c1fd53b586120fea9d9c10304554ec62388596a75f0cec1b053ad8de20e6c38553ab903a1cd43e683fc90af08441fe47b790ae1eda9d4c7fb10aa20629d3c20b07f91ebe3d783fd0e621f2a9d2c15b06e14e8e3bc87fd90921ff29d0c6ed0e354e7e08184108ed31cd43b4539d8ff2201642b8804a7370ecc1da834905714e669c886eaa72f1de49cac8490f5d4e4e19b832501b54e46016802f0c994e3e122830105714e362d5815b0b314e2e17f82b6a7130bf415c53878dbe4e162e48706a70718942b4c8471092206a2b0c561018e15a29c0c5a10af14dfe00c802f08c14df61d983b7012208ec17f82b8a6f70f441d94dfb8bde08a411381eb0811137e21184de9bf3024c293842309cd37ce1cf835e9bdf37bc6f986890d2a37ea6f9ce030d1637e26f7cdf51be61a3c6f75379a6f2419c24d9056a6f34dc4835849f20a90006002800105ca09e418b93778f1221443d153758186031c30947bf90a21efa9b9c0c701ae089a9b8c4b10932416a242c06d09094dbe03380fb01014db63ed936b906e1d829b4c33d06bd08fe06680d3006508f611e823f0dd54d9e036852709094d9629484e6a6c701b438386ef09194d8636a86dd05f64d7e29880daa6bb07b4309470d8dde1c329adc0fb00ce1324040480f90a2203a117c111029508a611780c304514d662e6870ea6af1bb4385535581aa08aa9a9c10106714d4617d86c289bf024c29384dea69f098c331534d83da18c41135349812610749a446158a4201b425c841b090d184630a80d70c214d2e03380ff098e02029a4c4f90a3e137a9a3c26b04b200ca9a2c5c30e014d0e18082baa683090415b533f8dfe4cf632a884510472154411533b8a96156c06d53398b621c02090c12103494cde99b8e270b46395a99bc5a90b6a384299ac56d0ade00ca999c3110da14cc612082fd051937b629c853d1bd9) (ReplayFast.packedGroup 6 0x10dc5055557887210cc4f8508189da13ac84055558d9e1ccc42554dba9b611daaa9c057029d52c633c828ca85750ac04b54ab81be00dca5586370ac606aca58555181220bfc06d554f81d201c2aa6c7250e75552e11b82aeaa930b1418b554780b600caaa2c235058e0abaaa1c6f70dd50e3e176823706d60e3c13f554185c608d416182aeaa7f4f9c18b553d83de04640b7553b83e20eb417f83eaaa730eb49c5553781ee02baa9ad3950f9554ce0e5840aaa630f2c1a183b0aa5f167c2bd552d90461952a95c327082154a61d2870eaa4f096c1af55258de21c220a9c113034505360a980190299548e217857888d30bfc1f9445f88be0074234552181f202baa8fc41d08c1547638386df0cb9546e3da8350aa331b9c3305517867a0edaa8ac8230ca5544e21c84f6aa230ccc36b550f84c60d9a20fc6e50cba196c02d841f08c1541ea83857aaa1b0884205550b8c5615a4380550988a6196aa83c8012a0b2134380550386661042a80c2110c5553fe2178652a9fb191c3228032a9f716a4380432f863e0cbaa7cc6b501b553de3809421a8420ff2a7ac59d0e0153ce09a81bca9e30c04a77c23b057153b6045808529cd53ae1938408a9d3538c3bc54e78a7613d2a72c087010a06ee10581baa9c7211c38053cf8a46157c06d400980c61f749fb93cf27f6002413c54e1883612ec24254df80aa02b2a55c10329551f5e3a387d6a8af1064251945188f2514403a536d83da040ca2b416380c21654424936d02c5537601f806101c2537441c875d0e8953760d980968087038c27780430135536ea288072a9b353647f580df2159536607380e11efd535e2f385f1034a006405654d5809202b2a69c2fb0da6149435f54d1811e182430380db00420692a67c1ef0232068aa66c5e102411e0604b8781042d532e08f833d034553261fc81d72859531e0f0836b02bd531608981e70382068aa61c0e5008613c404d54c18e7201d2a4ec1f502d14c7e01d8074a617148c30b5307a616143c28c9306a6174c7c286930a8c9b1934375542983be5272212c427084a1baa3b0c36b28521d8413b54bf8a0a073405654bd88421182a3ac5f7029d1f0e3e19474a9771acc38c53d5846650ec9ea827688f711ec13d54b986760d7aa5bc7390a1e1f82a5ac06903ea036aa59c637045951fe175947e8fef1d0c3fb85448eff1d743bf54b189d20262a57c2ef27f552b606c8562a95718dc11554a983f20faaa53c3f3294b0d0c1db54a3879e036aa2cc2f903f251629afc1f926bd52860a58153022a0d7aa4fc41508ed527628c88548f031d1c3c0549b806e06bca1654998a5a12329afc30726bd4fce296848a88f74fcc23d5497a816085aa4ac521291d1d36162874ca9270d443d687c907f5524607c81cf0a0a02b2a47c41b0909523620d84608fe31f843f8548b827a094c019547da8fa0faaa44c41b091951fe11b947e8f331e64157548783ea05b2a42d3d52791520e39e8074a90314bc20d8486a8ff1e54158547d860e1c62a3dc52109194f6e0fa93daa8f3156436e54778aa61b72a31c717060e0fcaa2dc02d02360d8413643c1821e074c1e08744a8831cf4038543f81f2140c057474d812e1d3415754398206089aa18d3d700e1508e2f8822a8843108420f86eaa7df0b946fdc0e300820b246fd53e98206158a9ecc11102d14f3624785d687831db40c8438f87821e3a1c3c3870dc60e3a9b8d3f308f10f063e183c08e4f077c3934dfb810a4fa242ac063279902f603180bc8e570b94395485385ca508a391c0650e451e46287879090a30b9c9ec48498a2a4fba420c10d286120fe2fb8dfa90730754a31483780da516a41ac1d5288120ce0ea9438906312cc9b8407580be01d2038c05f00e101de02f807680e7017c039427780c609da04dc0850135064604381908327021c0c9447980ca11e204bc085012d11de032847688fb019423e447b80ca11ea13dc06304f509fe031827e84fb018c13e416380c2058a0b0c06102c1057e030815e89b7022c26d4099810a0262158c0890561137604584dc9013212440447bb90921eea412c84910491fae42a87ea8f3b21543ce477790aa1dda394c8410e51207e42088308fc32144a1f472190a21c823e8c8510fc11f3e3e887ce8f6b1f443da477d8fa21df23b5c7d10ed5207640f881c9017207c4054801903e20023bdc81f0ef520b641f882c8fdf20fc3f74827907e209a3e3c7c7106920563e388148fef1f1c3fb4813902620e23e9c81310651e1e40987868f0b20dc3c2472590a61c92397c8530fa5004e39780128e531ca400947258e4a004a390c721002550b6073805f285951d60ee82ed07814f2603193c8831f074c0c754738dde4eea9c7c091271d4e260489388a71702449c540b3811a02ca057c08d015d138604984e089cb024c272428d80d60a3215fc091057d0ade04882b68573024415c42bb81220aea9a0c09126810af604882bc890f01b4243416f80d205ba040c067010102b604680ac8157023405540b1811a02c20b4c06902d104860478120834b023c0d241a3811e068a244c06d0911122e036848aa8e31bbc383536788464d9a9adc04f26b54cc60359330a8df060c10b542da85a01c29edc06927b5063e043810d035a063aa36c11102d701a40b5479f907e1e7a9ffc0e927fd05b6034816ca8d7)) (q (ReplayFast.packedGroup 6 0x5448d89c313aa27740a795ff13a6581a4eec06d00d2019c2e589c7137a056cb0449d380da019c0108015029e57fc0998f9d0cd63e9a4e1d5f307461bb49de891b073a0574102812900da01ac0338021002a1a14afb875b13a6270c0a795ff02663e947c88717102d270e4ee80d3018201a42e589c7137a159c0ad869723c9205e0348067004200540a795ff02663e241b58f98840b25c4108895e82bb04a406780c10dda57cc9de822d073a0e8c2ce80d300da01ac0338fdd1fe63fb47f48ff10cd6057440b89770eb6159c2e58204902f1bb4af9839d019e03049de822d0252019c7f8815d00da3fa47f9806b1fba19ac0348fad06d6056c7f287170d0a28ea0aec06700da3fa47f9806b1fba19ac0348fad10e6228c1b586850e2e3f92094d5f30dda4ef41d1859d00d6019c094815d113221e440b886e82bb1674af983a30dda4ef41ce815d0252081610289c2a0eb1eb41a949c380d6019c4948a1b1386205e314881910421eb43e7835107fe092427ec309054d08160108015029e033c060822d040a0ef60998eea840b24bc49d89110c52205c9c64129ac2a008400a95f3074605740a780cf01821bb49de822d073a1674069806d00d2039caff96170252584c3ad88a702ee05f487b90f321f643f426285650c2643c4274803d28ae01d487a873b0bc613f43a390752b0e0262094c0e700ba586444c885910f221cc437888d00f2081439c86251032206c3d687fb0f7620241a983510af2165c01c8129082a11d439083bd0fc15866036806b00d205dc0be90e921e619ac87e561793de21fc10889bcac2b057424785d0a1ef05dc0be90f6ac27299c45189d5128a288410881330c520d4cb08d3951035057606086ed2be64ef41ce80d30b960574b07c5f50ac5583651a8211138d4bb60ad9281a30a4654335918c8eb701b403586ad0d09057606780c1045a01a43ad815d13de21fc4de896313d208440ad918e8eb701b4035806926524a0498a91e5248605dc43995fd06d61a1438b92ec82bb15dc06780c1045a01b403484a3095e475491b92f301ce05dc2c4889910f221cc44691690416057401c813b0eb601c2b05d5f708c958262388fbcac0f04cc7c8560587a21032ae8d5cf2ba1580e40e8628ac0301ac03483e106860e42affc887143608444e1539d8b324e742bc521d80da01a403391b5206a05dc90e55fd914621fc238888cabf7099ca8c835eabf301ac034833b07190ef61de836eabef01b403595f58c861a0aaf9c6ed0e11205e4028816abe301ac03483d7070d57be0959586abdb57ac9ce938cabd704cca9747db8e7e1f6c24e8477000e01caaf4c2e510a9579e3918278abcb0afcaf1c3430765578617982788a831504a4187f2abbf01240798080abbb0074012802b00624cd42c6544f8606513aaedc10d03620642aecc6f50e351dce16287730322000c006874c8ee71dcc3b8879b0e960abc00280968e9b0b8c3a6427f85d609faaebc11d02dd5756a108702aba72f6c3754c878ffa1f2a5edc52b085613825cdc16907212bae5758abf97362afc0998bda973704ac09a8b3495d72bac5cd812d190d57464338887026a21baae7d5cf117204cc46655cf825a04ac49453ed80d24fb2ae6d5151089572e3768706ab931ab4ae3c6f30e3151ee269947b09ad5716378839d0e15570e2be88032b831ed41aa55bf8dea0f5c38e55bd8d2a56f44138654ab7b1ec41aa55bb8c86196aa8fc65d0cb6016ca8f55b9868205041b255b7888e115c019546180325182adac055016556ce412883aaa37546c41555b18f5a0d52ad7c08d0122099c16e55ad84b60d9aad5c45309a53b8e47e808d01223b8c7a182c51e7556a694990c9058a4a8aad3c7090dda26eaad2c7f9100a1662ad1c12d2b091ef637987bcab430eec38d549b83a6526aacfc6ef0e1156760ad91baab37092c1aa55998bfa1a9438f55978872194aacac4390af1564e19986dca20b184c38f507fa23644140d7907eab2316f4ac7c1332b1524060ad8900ab1b04d4ac5c3532b131ed49a2c84f0e01429634a933ea12f097c16c499b811a024419682da902704ac1a94757874a26d41cf887712321d5c460812b06a61ecc4008813132217a44cd4813ab0a26523abc91910ee47bc110899d268a21143d68353026617dc4c846ab8d56204c3ab507d84964cfa496c091212e24b40d781b1222d24b684b808d012241f40d690a491a323444968871026a222a496c12d025624b2468c869117604cc4685587a1c641d40d790e4ab0b16942bd547586a61ed440151ef811a009c00b808f28ea0742881c15506e1425e0468091011e425c8f781b32205560e01b94578a26515a39bc3710e021cdc42755818e6a15ea850c1b3035a428299ed33d0df955fe0d890b0a7af4f5c0af557d80aa02ba121c243048a1baaabdc6eb048a0edaabcc08905c61d5aabbd44d09b955d608285648e43018c1198720aae7022c28a87e0aae3038c0768f708c47187c3119068875b07c41d681a2aadf0404ab6c1eb01b555ae08081ed01b555a695f84a925a1559e8a884a9229555962c4863f0ba1558e297848aaac30bdc167955f84760adaaaed0c9007e455aa71d4e30f95556e02680809b9b1a6434a8dcc9b8b1a3c349868b1b89556699692850cda4c62aabc25b054d282eaa880db011e0eda4f2d55713ca) (ReplayFast.packedGroup 6 0x4e00987df08f9469606780c1045a4a224b8c06d00ce40d424d903c877b01b40338fa709363e72102c8a7265e58241de927702b608142e58963102f0e74a924205877a229c93b815b040a05cc0bb80cf102e0304116932f0b3a04a4299806d00ce008400a85d109a210bc4b891a52c4a25a24b8c021002a58944b85277840a229c1de817302ee5824997859d025214cc036806713d228d42e584d1142a10bc8d2c6270e474ea42c043bd840a582406788170182229c116932f0b3a04a4299806d00ce0ef4b0b817d0b961344aff842f2c1a56942be43bd81d6034c067806d00d601a48c99195231a461430b850d0cd61c8c8cb83bd04f1465e008800528a10ef617982f1232e1c5c8c54205840a01a40338ed6840b582406788170182229c116932f0b3a04a4299806d00d6019c102836902b627a44e38a352c1a172c268961b1fe63f747f4842f234a19ac1b5939d24ee3f92102d609019e205c06088a7045a4cbc0338021002a08147f891a50e120e8c1ce891112c6172c4b4814f07790816b0480cf102e0304453822d265e008400a9617040a172cb12d43d029e0e749445609819e205c06088a7045a04a4b1291a50e1258acb04960d2c5a056c1ce8204ac5b01b403480671f8e126c7de562b80da01a425a849d23b605dc91e560980da019c7f9849b1fd12776af988b2902f0e944ee87090dde4694451881700d658249335629865a1042b13c06d2c4e1274254915cac4f01b40338f9d09223e6a944c06900ce4a22b0ac7390faa11da4eed32f025214cc03680672c4658542e584d1085e0e94997859d0e121bbc8d2881713ba58249cec977144228ec0ad939cac471bc41cd8708ac2b58541d29622ac4b01b40339621263612d482c56238252019c38491a5102e588624e849b20e158564b1961500d24ef41d291a52375581e0998580a65f581c094932f2c4201b4033906d093a4c5ab10d1a50e0d587e0368069093a475c0bb9238a65f04a4299959d2c0e033c060806910fe4cbc1d2839d045a585c4b191912c2b056c4f45613a8761ce413a87e0ac0f04a429991e32b3b01b403384d4a87b1bc41cb95f893df27bc2cf85b313d127be4f785a114694a0ea8d8654862f50f418b412982524694b095277a8c61a12922c06b00d2019c80991a302ee483a8f1d1e3248a28d42e089e8a48b16ac2d789eea3c7226443f85a71119469606980cf2b3904a6b0383a5025201ac8d2928300d2479cb0a961d2c0e034406780c1045a49140bb839d10e60dacb0f92eea34b04a4b0a806924ee478cb10961d00d201b48ec84a1019e0304116919301ce060cb0b88990b3e221c034806d23b201ac8d286fb01a60304033807909a647ac3a0844f0cd61f4c2b286c70d4158861d29606a4ef581c1d296150b2604a4b0e817b2c0e0e7403680cf00d649dc068887306d64b9cb0fd5cb07e55876036806900ce41b47e2859320b1586e06780c100ce08441168ff0ac331b043425615949a1bb4b09c1290e0d581e094960700d201b403592d9258e46ec93385930e161bbc51d96098cd64b7ab03c0d3019e581a997c0d3019e01a4997960902f6581c8dd560981a6033c96c96078e1656763768616a65f034c06780670e161bb430b903a82bb40e40bc8fb68253034c06781290c2e0572944d0f125123e5c0348067263b05c47db528980d243c40338fe2a1e343c40bb817d21dd43c688d8173231141162fc88e693a73f040b88fa0927705cc8db415d819e0304944904502ba24ec878928913a6161c4e149d3a63a0e944e9531d80da05dc924923b094627a40ad92d3873a258a944d0f11276034c060960f25a549fe0bb9224a1e324ec2e849d380da01a48f591d92326128cb0b49c380d2019c7e290f11fe124ee0ae812901a6033c06085cb0c2e24ec4e989c3208b0e9411649d3819e034c30b8021002a41140a783a1072e274a822c06900ce41147e290f182e23e92822c06921e205f487d49d3819e034c30b89dd01a201a4010801507e608144e990f102fa405487d49d380d2019c7e2836b2089270e03480671fe243c48c9493b93a605742e580cf0252034c30b89dd00da01ac03395252b3e49fc49d89c30da60aaa93fc0cf01a6185c034928893a70574067812901a6185c03489d324fe5494acf928992ee567451d527f8252033c069861702ba172c03380c100d2008400a927f1f8a478c2b283a5045a464c0be90fb250f17e40a5527f8252033c069861702ba172c0338021002a43c493f839b0742261c0a7815b1f4a2854099892ea4ff033c06986170182019c0108015045a3fc40b890151f4943c606780c1004200540b98177074a08b489390158746053a4eec0cf018201ac03480670042005480a91a502e605dc933913b2422053c1d0822c93a7034c068806d00d6199436189c3250e49dc33392889387270c98d86692639270e335866d265d24ee036806b26524c4c335927e902f01b4963415d916604a637693bd02ba04a444c88790416219c2f688928253057409495f3073a1bb49de83a30b3a01b403580670042005410289c3042224ec4ee90f1029e57fc4e988170266584c7d287170d0943c637680d3018201b403480670b9628d44f7815b1f823ef42b384710eb6299a4eec06b00d2019c7d8815b1469270e37695f3277a0e740ae820502520e8c03580670042))) (q (q (ReplayFast.packedGroup 6 0x47542c585911429594606780c10396089ab25c021002a17cc2f7814aac7b475c25b91daa55b4ab425b92b0ac73127c2559046ac6f01b4b1b963922d612cc8b45639894212748bc563780da019cb1b8f9cac1f01b403396592c794c0698092f5096e4be2980c4ad2c1d495e24b84a309424c0a8e7c5951469188e2fe806d00d2019c7f490570c463ef42c88a3494cb01b40338a651062473cb259054a39f127c250906a94cb2994b2b964a94cb01b4033937920dd0ef624783bd14ca473c92b9651093a125c2509639260218bc97d565b846e2152aa2c2eb2a8959662509657894612749935651a39e495c036868514ca473c92b862f2ca14f8e17593e2acab2a8c18889deaca301b498b84b72635592e0368684ac870784a245257a39e01b4033925726f2416c03680672c7b4de4837806d00ce4de424c906aac73009400a858b2c4b17c4230525794ca473c3179256ac1301acb215601a0b6124c82755e3a0ae412c24a906ea89b503413c53b787d64102943d3b706a5495e036806720da416424f9070a39f29941de848f00da019c0128015239e4a1c319905920e2125492b904ca5ef1624b205287a39e0ef4033928725ee41c43168a64a5fb0664af14a1d93ca280c21a8a1ca5ef123c0338025002a126c24a925720914a1e8e783bd091e01b40338025002a415494384a724ae411a94fc6f52c014a1e8e7806700da416a8e7c59d14ca0ef4a26806d00d2473c25484af092e4a1c2e4929f2626475431a923702ee22c4b04888ca53f01b494f5287892e12bc254842f00da4a1c94fc63326354a1e03680690042005494f931323aa18d40a7814b246e0d740d580e702ee07549179254a39f0ef4532944d0c5a473a918c4b525f1473e2478025002a473c943849d24ae4bf431f9230a50f01b4012801525ee495e2c49286a39f473c036806900420054073962525ee4b1c8ec858903aa053c0a5835d035648bc92b5625891e128cb1285892609589698295a5804a0054943d64108c148bea4b943aa39f123c0128021002a473c2c4928708c1473e0368069239e127497b91cb0c6a58928e7d1cf25fa473431a8177245d473e319863f239e05dc9184a65ab4a2992b0ed03d092a40ca532ca65289a5874a28c49d09465144b1c8a66ac3b51341028a6d00ce587453386932c9641bab0ec20514da123c06980cf018201b40338a352c3a16b430b906f0eb6159c9bc545188e228d2997d6510e052996a26820514da01b40338a65265e286c2dc945120ae4bd4b07c4af26314cbead2806d00ce4cbcb259056a65f299424780d3018201b4b2592f50952583c9884a65a89a081453683bd00da5954b1e8a650a660814536806d00ce286c2dc932f2cad58f6a26820514da123cb2c8a1b0b72173c247820514da01b498c963d0d26299ab2cd44d077a0814536965500da29962c4845914ca1a6498c964ba89a0814b258a6cacab123c06980c100da019c01280150ac611842c496592caa1a1482a5659891e034c0608563004a0054230858900da019cb2bc68520ad5956036806710611a1634284b3096a4c62342d311096e4c521dec06d00ce0ef47ce868522d2594e25a916eaca321143fd85808d0b0ef4a268684ac9716b451a468580ce01b47ce916d091e034c06780c122de12dc8b58633040a29b42b386930d0a299a1dec48f01a603041de849d092e128c250917d22f645948bf86332c750ef60338fa5091e0ef410291e30bae3e8a1dec06700d23e24b258f8d2c9e0ef47d1564f82f259362c9888cac9718d431b96379f4612647d043bd8c660ef2b18c7350df90ef61de8fa0a89b123c06980c100ce186c9e69637040a58c4a268fa11f46158c2fa85cea89b58c430d82052c6e123c0368067289a175c82b56318c3658c24eac6a500da01ac333868111460844a8889d4a0e712548245051a0e6125482856498e0222c2a26d6372899591e321865ca89b123ca26964581a603042b185f52c81590e03382a6ac83008400a9286ac1b23bc10589dea89b4f341028067289a5834833544d80ce4f342478205289a412424a906aac7f0bc4a245639891e034c06084a1264e4cacb1c8566ac7b034c06780c100da4c5c98886850acd58deb1b93cd091e034c060806d2c7a590425b84af2c7e4bd4b1d9310ac7f0814b1f5641891e0814b06806d040a4c64b1fc5870bb158f62478205092e128c250963d0bae4c0ab1ec4a1094658dc9e6848f040a034c060944d2c764c9ab1bd3cd091e034c0609637092e128c8bd91652c7714042b1563981a6033c342563780da3bc2342c75b0c2d1a0634286df0d0158d606780c1045958ce01b93c2ac630814b06562bac5612dc25092c8ac5f46cc0bb921aac574b1425192daa57b4af4257849725914af695d84a325814a7e961849725794a3e94782c5253d58263818843100a165a84ed09d23ea06c4855509d836606b484e53cdac1212d425993cd091e081403685d7263158960bb922cac375734381560d8b7e169c5235609a79a3b6e033806d1db5569624795a4abff100c11655a5840a175aa28c48f040a173a9e6c205279951362c485d8a79b019c24d849d09324f34837475b8de61d6a9d4d41b0e054e76a2684daa65f123c2e752778832136a7e5c8450f5a0d427b5c7df1f1a3dac0d78f8a8fbf1f7c7b881b11f951f7e0d981ad1edd) (ReplayFast.packedGroup 6 0x46e493292031072075408592cd0a2610641d6446d801201a442c87390eba1cec168849d007201ac02e9221236e498c41c81d502160584236846f075b0eb43924129801201a4247873b0e8e0b4424e80390942034c06086390ac622642748503202a202c2fe81292706592280ad189077a423a405c00910b21ce43ae82d10216202c9128edb83c616540b0480b8012042c39c875d0e7600e4168806b00ba20d441c81d508da1654237872524ce0eb613887e085a301b476d83ad257a202c76d806d075a0b4424780d301824b2425a92c314cf18fcb1d480b9db601b4b1583ad85a23b6c0368a67075a4ab41d691cb05a2002476d902700da123c06980c110164052813d1ff021605cc074848f01a6033c060806d00d6017434290d52406409c25b9279261a0b949ff87390e761d743a394c725d2100ca5592012635409e0b980e901a6033c060806d00d6017493a902726120b949ff84030e721cec3a394ab24024c5a901c025002a13e49a485e908c1435686c84b721a948060f19572a3ff01b4034963c875b123c0048edb05a2434c1d6476383c6057a1d6ca6701a2033c060806d00d60eb40b9810b10b247fc2019635044a18d40d59203096a49cc955931305ca03a49ff81e30e721d8c3b6836907d6064444981992401480e0b9806d00d6017493c931525624c6c17280eb27fe078ca5b51ff875a01b403591ff24f24c5495892e905ca03acb2151ff80da01ac25a927325564b8c17280e92c850eb603680690759472e1688edb00da123c98090d31f35457618883fea1a7034c06780c10c7e414611385f90ac5409e074806d00d601a48eb927525ca0b94b214f9ba2ba12a4257931494cf01b424780d30182299c7cd90158d0a18f42b14fa1853619727cdc4070c7658d2533c407019e03042fc942290171a1428193008f330784b1f42d185a201b478f43ada3aa12d48ed42d1875a188c76d84b505a20024073803910161e62311c61b0c451e66036806923b50f060ea942c875b0b441e08edb001201a403691d503aa042c0be80e70072123c5328071292e1cec30d93d3027615dc2e842d187823b6c004817d01ce0304036806b00d200540d581b3035a299c93991d521a648040ea80ab05820eb49fe82d124aa4a5ca1d823305d61e621d6c02100d201b48ea806b24e64aac7cd93ff28921ce49718795075a552c94b4a67801206ac76d84b514ce06cc03690d90182005405680cf004217ac0d24f9b80da008417282f105d64a941d6928a94cf06b4036920290170754a4b45978b2e202ca8248dd8c46237240ac1d501ce525a1e0c3c103aa01a403681d923b23b6c004862f00d201b40be80e70072123c06980c10ac613a48ed84af239601c4281873b21221d1c1de43c19db6002401c848f01a6033c060806d004220542b184e914ce17e42f58501034a42741e084af1f361d241de90d89f3705f4073803928810f060368069219a472c8ff83c10779299e06980c1091e14142b148159db600240be80e7007220544ead4410f05205630d8edb001205f40738217019e06ac010806d0012205484e85e7034920560d580c1002a17c405646238c424f321dec1b301c20262005c025002a17bcb124009891e01b403383bd0c46205480a8fa12cae00247ce85870ba1002624780d30182159c036806b00d2019c28c92bb1f36402c7dd904f2ca2078c2ca866b1fce002481386d30d0241444ea8a66801319ac17280ed001211f400580112bd14aee24780d30182158c033849525763e9ab25c06d00ce592ab2bc815202a01b4033965d2cae411ab2ed073209e12448355657a0aa129c82d564bac3a40d27d0d015102a188c01080150c7217bc2f9814b1f41589e03480671f7612447e05073893641ca50ec48f14393e8603396271f413b760338edcac6f3eec24a8fc6a02b188cb2b86392cae123c80a84af2c6e188c036916f01a60304b255657a02a12bc254963700da4c52b29c36b1065525e0bb9231a92e01c204dc2c901354056b1b881500da40548aed23125e5405603688152c6e188c8ae848f01a6030480a964b8ac64aee2c39640a02b01b440a96372576188c8ae80692396008400a863f245a05dcb2596531162172480a56538d261a6445195bb113d592e40a963700da4be2b1bc4a3093a125c40a92ff0c46594c31f964b0946125c40a963702ee48cab29d64b0946125c40a806922ca594c0bb91d0aca75944919564b877a205424b84a32c6e59162ca888cac6f01a48e848158c4620542478025002a4bde2c28460902b188c97b8814ab4b3e2425190fc902b58dc1de95a5102a128c280917a902b019c274851900d601a402e8fa11f123e4427c8f9f083220547d35637ab4a019c24e849b1f4d569603680672c6e56948b496531f395696311848f2b4958de31186392c6d56962c495a4ac6f123c9cec0d3018258ea8f1c177223d2056335939d10911d967cb914d093a4542301c765102a180a311c48f004a008400a86230be217cc2f7846123c6052cb1b561f8e6a15e28f1c021002a052c036806723c63e74256915ca3c712842498f9a8c47188c24780d30182158c280961f23c658de03680671f4645ac24b9162ac3f123cb22862293df082c3154623877a01b4b1b964b2ca2583c31189ef262248e4b0f8621113127be247806d00d227bc25684b325e6)) (q (ReplayFast.packedGroup 6 0x38c3a6438f81ce51ba0f0c1e1071d4c06262956482c7078c0b152f783e653423b0c2f10ec1214e0748852a5c71b9c1d94dc58a66371204dc041013541ce2519072a4af495c98052bd83be064a6e6c68b1b994aee17c956ea55b17cca6b42af85da0aba3c8c0ef0f21214607688508a2f145c26e484980ca2122420c17d10810ef601f83bca55707a40b452a583ea513a94bc0e92ae14a2e3448654a4ef0c14a58527583f2518a939c39f2a1d499e07a94bea4ab0cf41d8523183e65332901c0512921480617e9340a3ff014c13651f985421b6a8e7c66d1db547369cb8352a39714ec31251978dc60ec2895d05121ab1cd499c50d3908e1bfa851c7090e0e19fc33e852d29c20a4432f506d86860e22828c1332b09411637793bca04f0f5caec50158dce1a0a809c0e91db5404619e83b29dbb03e40584edba32e579a13fc23704fd34e634a868f1a713ace34a868f1d5d180e301957f23f1040608281010c81373e34b86910d363aca6e2c49d1f353706321867c94cf1a149bc48318d0a41ac418906e8d0b59643424a658d121a5c34a8dce946b371c6e28dc090b300dc42c4a1b84660bc413b497181e65352117c04b045d24ee325803291bb0edc1fa489984824e2242cc0df285601c241cc11902cd1f4601c954e8d7b07d41f9423984720a3235dc6bb01b21af23cdd1451f2e0a74895475f810e043c0ed93de8c4716942d585b11c5111b600e8484875b0eb450d85a914290eb62da85a314690b463458129ab9a1bfa005c66d2bc1002603482d10016002409484a1094647a2094c06900ce3f0c24f8fc6801301a4033800b05a2123c00481291f5a434c3af4129891e128c034846d21a64652004c62300160b440048497093a128c0948069075a14048e843ad80d24792094c48f0946127403480d30182158c8f240098c46002c168848f01a6030401280150012158c97b812880130024005806900ce0eb47b681b30c460b442fc88dd1f821404b1b43ad80ce002c03482d10ebe019c034848f075a58da311c00b05a20024311879b094618cc31f80690fa220e40ec91ea907301a48ca47d1894618fc03491950946125c24780690fa2474403483ad21291f460be80e70072186c0d992308f37019c00580691dad188e03480670016188c3afd62d1f81188e168800b08db01a424e84a323c904a60349627092e12748e6400b85a21d7c24b849d094604a497f800b091e434c004875f02e60b44005848f0f3600243af817305a2128c24b80390252002c085848f0c3618cc91980e70c4611b23afc12900160024168875f02e21f42405c1c301591f4624780672cba14cc869880b092a3f9a3afc00b05a2123c3af879b9072175a3afc12900160b44033965d111a18cc2ca904d092a41c2094c75f091e002c09482d100121f443cd81730b0a009400a846508c22164afb87050ba92166035806710162164335901121a63f7242cca21025a4112405c06720d6434c7f9479b80160b443cd880b0b9220e2405c12900161e6c382848f05a2009400a880a8fa3002c24787d10c36175c3e8861b001205c41688839ac8a08123e8c00902e2002c09482d1091e009400a88990fa21c142e4880bac1657f23e8c00902e21e6e247800b116217543cd875f00161674168848f00da01ac22c95fd113e1a0434c86a50dfa212c39988b30eb61b34456479b85a2123c012801508c657f4afb86f311651d7e168849b093a3b723a4c4190e411ca6157879b2af111b60ea810b08da1d7c3c182170366433a311c0e7075a50c4236cedb260909c62ba86ea80170b44b0782d104e2002400581732c8a18bc2364603836606b4851446d85a2128c250932a84e30024005817305a25914138800b001205cc10288b084e30b4413891cf28a2002a138c48f01a60304532856309d20b4400584a1001205cc251849d00d60174381884d103a495c9429203075a4c8486f8513083209c4315400b8012002c0ba964d05a1002e168846d001611bc446400b88da019c00486031fde01ac80982d1091e034c060805d001641bc24a904b24060eb48308f83083209c40d984e910ce17cc2b1400b80ce3fbc168848f20ce1244311904b00162262301c2d12c1e11b41688009091e180c394474587fe18ac40e87cc8c07042c033861b0c6e41b40f185190b2a180c76d446d80ce0b44004848f02e23fbc236904b0922419c31e872981a6033c060905088db0b44247960f00164e72094c00900ce04a4236872902e605d481c472988da0b4403480671f6e12848dc446d80120494094928900ce0b4424780690e523edc24b849d236611b449d4729801204a40b9964b00ce04a40048173024a4a24247872908db034c0608a668253019c094846d0e5325c481b446d80ce04a4168961d0a0211b2138c03f010a042c0ea83bd01c21d243a2875f0e521f84138815e88db04a4168848f01a60304033856308da18fc31b90392076163c446446d80ce01a40948fb705a23f8cb27888d20721654319903a875b034c06085030016158a094c2d1091e034c060806d093a128c09480df01ce4af4b1592d52192489c281863f0ac504a6004803900e20b44251849d091e034c060806d0e721f4495e962b25aa04a431f856309d213e4967851324ed04a639c875d0e76002401c82d10942123c035806900ba216423681292446) (q (ReplayFast.packedGroup 6 0x59741db56a587a21c7c8cb852b0d6a5a9427356ab826615eaa6ac64729a95aa62d984370af15a9e1959504aa2b10e4a8a53ff85124ffab52c03105715a8e18f8e90ad23531cb4884e6ad43167426a4af5825a2bd2b4fc6e30dce19f2a53c1a5294e0ed2b4ec5590db51f763e987dcad2b5a54414569388e21a4c2d69692863f17ac18f569b85361b72b49c701109620b4337568d8b3a572ab3fc24b282532a62da8ca8acdb0ccc204551b903e4feaa19d4330db950dea1b86dca92f3e84384546f8dee0e32a29c33328ed3bb67e5870098bf0cd406d47efa8ea41423d8c3010db11e7e401876b030913de19a945289eb154c36a431f8bda566c27b831f17bd13663768718863f0c7cacd84f709b2317c61f8ddd1c5a092c04a83510f621e7c3f782cd0bba13d262fd59b191613de18f85ed09ee20945e88b91181a10e462cc24b2a36195a412c5ed173d13de62f831f09ee04d44129497104a06ac61b824b2d221384018802f003a09b40a88eec904b06ac62c8df1012a5a44270802f003a02cc0a88ede8fdb173438344f7ab9213646408c23196632e421c809509ee1fb441287fd0ca61a2c660946f2b95317e62f8e3cac17014c0594c5f8bda307462f959ba98e5a4a62fc31f18bd541e2ac86d4a9571a9434045dd8612177262fccc3026a3aec70084392ae2566c62f5497887259daa0cc34307960eca9ffc6f720d913ce9ff82b88857014c056431f812617ac2f6842b063e13cc2ef83b5076e0d0ca4b94ab2aca1384012832f01b6506416d54ab863e5a341f954978186035c270801d015a59b2279c4f30bda10aca4b91972cfe0eec2f394aaa92f38f4279c5ed085613cc8cb967f0776179ca4b9507026a306c5dd962b0e02211442787ad0f9e0d441fd824906120b5aa83d5072c163aa2a83d62b2a0d525ea4b8cc0ad331a2c37e44f38bda13cc60e85e71d5232ac09a96272a0d13ce2f585ed08565a34279431f818a036418f84e105b60074056568d865a5a32b4bc32b09fd13ce21585ed1da630746cd85b509e6330ab46c2d705b61b7412e968181f202b2279d681061213ccb46569590021602279c24905ad10ae2f5842b09e55a2e09a83fb2a3f41d43e4549799562e7ca4b8c7288570cac15a950509c20094017842b2d16547ab49c4e12d23147cb47c52b0da95a3609a8354ad17024cadb865b0cc610ac1348032ad1309241a85687855a5a164b882dead07531c27056818b6a082ca1755058a3e5412b0fd61f0e0159fe1e8871d0bbe59e6371937aaceb147c27056718d161bfa2eec5330db913ce2f585ed09e61774ae4967f2cea59c471d8e330d16507637f88450f5a50741a95671acf210e4b388c1b026a59de1a99571aae21ecab38d6772ce159e66ff96772cf159d6ae4967f2cea38b2b3fcc8b2ba733046598c81197210e416845dd8dda4e5c38c83a90bba574ab3ec3e12cf71bd438e5679ace237fa279ce3d198617ac2f684d90bce13cc736859f1d5513ce75d8c1d026a380421c85810ffe1fbc2798533268159de2f3962aace31c04b388844aceb3ae472f9491181959ce211852709c159c63fd857b0af204d4606843917a113fe12f82d6885310a427f966ca94f0694a535197a32e1c72b37c5a317d159b619582daacbb030cb2e566b826a06f49d1952eab132df42d78dd4aad355a437e4355ab120d52b05cc1b1b32082cb05566981ae0fcab33c20b1585598eb319665ac9e36ec2e18b20acc73754b30cea90b4e39aab2fc20b17ed59760d280c7005e139ab2cc6950d2e3752b2bc399070d594629e862aac9f16fc2d68e54ac9b00244ff564b801227eab24c02d07dd591609283528aab155406d563d804a58f2a17d42f0e0110a62fc8428ac870cac16f563f85121a02b1ec0d309cd10a62f584291a5157864008828a98f10acaf053ff85ee4ffa122c245298d58ee2d185b91b5d58de2da962d8b7236eab15c5b52c4f168c72a562588a256eab0ec1ef02320692b07c1030acd582e1dd87af8f5e0d4aaf0c41d0cb510a621485eb2bc157f634a86ceabcf14ac36055e18be2327c70d8bf71cee04d474785b52b15573673b8c87990e16d4380884f0f9e4e9c5fb55b188a25102abfc135182555e6321954eaae7082c0df5571900215fa214c5eb08523a42ab7c32728610b3e15582cf0551553e377867c88531bb438c852b09ce10a4215954eaad356c442255658dda52ea533c32b0db520c65338830956704d40998ab2aa6b0d4ca9a83feaa9f1bb437583a90e39552e8e681beaa1f55a481c44fb89f61b72a82c52b0db1538e2da8580a9af18ac2b4c5690e05535611d8660a70310dc9c054d1864e0b7aa63c23b0cb952fe09a8c1ca96f16cc2cf8daea96351d4a9754ab9c4a2f7c6b28e3b1c1e4e9c2d494e2990f366460d8e6b041604d41fe8c872a5d525e10585b529ed52462d1958ca91716d4ac6546f8b3a15e2a31c1e701b5516e19686d8a8a31a4c74c544f826604d455e544980122482a20c25f0cc550ee42286fca863097c16f542b801223124fac00913e9508e00489e6a7ff0c0436b42fd84820bf415f53cd826a082c892539d897e1a029cbc6ed0e394e262d985b50b3e36c29bcd4750b014d262d48b2ea6830cac36e532b86520b7a2a0c0eb0a811dce17387728f0303843c0531784c2522a984c11128b51f6e07587da8e9b) (ReplayFast.packedGroup 6 0x4ac2a5bc5370c5535beadc8365067e00ca122c245057d357e6af8d6e87f34adc95083f92445169ea5b85a6af2f1be4375579580b211840a7833b08415e4e0fb8386822b045408b86eaaf23031c06b822caf1f0d1c1c454a38a6e528a6cfc53d1b6a367aa51c4330b664bea1e6c3cd294507060e0835e9adf35bc6b34d5f9abe168c6af85bd16115e2600a802500ce01b423384d2ab135624735563bac765e22bc3c5b11675357e6af85b1160d16862d097869adf35bc2d28b14af1b375c2d68e6caf1717145a457899c1e16c459c563b8b4616f45a450a5849642922ddd63b1b5216b470745a18b762d242d08b208b7716ec2d28daeaf0f383c59c85af1b515e1671d8b7d0b76375266accd51622056c6b657838d161a5465d57818be65bdabbfc2b906020bdc36d577d84920a8aa22c41b091114ae2959444aef70aacaad82a49d931a3476457798ab21352bbbc39f2a055dd60ad91b885f30be41f94c5fab921ef462f83e3279d317eae486ad0f7a182436d83e318bd5dceba7835eaee30eeca7b576f885e0b42bb1c4392ec55db637883970e115dae1d0840aaed31bbc3f65767818e1862bb2c3e5032a0ecabb1c4371b455b6e1f196db07615d863768e8e9ca316c4728575f8b52170c5a2575d82b63c02badd393082124ee324893aaeb306641d957578b622d9abaac3992cd95d4e2f48e8eaea308440ad9188adef17dcb7b574f84a60984019574d8dee0a2432484810d0507069be81c106c15d061f9830706061a02b7bd6f72e8217b473f574b824a54baba4c6ad2b921b5ca2c86d4ae8f0cf41b281252b035604381472985c61ca2ba2c3350aba1b6aba1c24b187d5d062f68e770bda17e462c8e8f1c3616d4b0f973f8872379a62ccc590bda39dab48c3bb274941b61a1969120d95cf63fd9584ae77172cae55739a72e1554309544581265112b9bc13306a55cce2cf9594ae63577c1534c598bda3164748557baaf65a2aa8fd51f10ad51d63d6876698b317e462c4555a74214c49cb45478a8e155262cd6f728ea31642fb8e2c98b351d4b8997312e665cd4b9b84350bda316462757379bba17a46f357358bda327ab99c5f71b515cc6a3a95cb0b9617b470d5475ae2615dc2f69475193d5c4e1d195f2ad371b7414e84d09b5b10942464da58e121c1c597c65b0cba1314b4d45a78b4e36942d58b18963f2cbc6d685a5163d5bde2f696f6aa0314eca8056f7adee5c4c64f56fb81ae158ab7bc33d2df6071cb7b50a38c86428ab97c103045a035c2b2572d8a52138ab95c2630cbd5ca628f84e2ae4f08443134b2f8b4216ec5a145a78b4e17045975725828609ac1b2572387461c22b90c5d10e1d5c4e2f697130bee51d670d8e4916ae04cca3a95eaae3f1744ae54ee782663b9ab8ec5ed1d215c6eadb865aae331b8c3844469876e11a41d9571786221b3ab8ac4570cbd5c4e2fb8e251caa2d843f7c1330fdd5c46217932eae1f031c30b539b87a24e6ab86c52909c15c2e29985fd0c495c263528718ae0f1acc2a686d4ae0b17f438e5383a7061c02b81c01b00621182b80c6b30c255bfe02782a6aa87190caa156fd84ca198ab16c00910fd4e261a483b09c5338a49c496ad167a188c7094e299c5258b4b7e4e299c1238a42d68da6adfb36f42d08e58adf75a2c12283b6adf314a429584d8adef098c1b256f38d0619f414386c0ade3019c03680c101a65bc264ac4810d012ba6b798ae90b623252b7ac40b05361032b79c5c30b522b92b78c56509a131de34d8c76addf32fc34d8c78addb0ecc1da809106915bae047809107695ba6298935cadcf07f4b1e434986920d2c019539b876a0ecc04886e3273559e6b3c96d2adcb0f442055655acaa242a999c53d26655b8e2d485c316915b8618883faadbf0bdc15c56dd84ca197a9cdc3d127360ed4b6dc3010e355b6630985310e355b5e06c8612adab0ec49c786eaada70f4438e441d883a1382b68c2910e1136d629d85371b695b3e2e59528ad9b087c20656cb8dee0a24321867e97370f2c1a18b9aad931a0c33f852f09095b1e092958aad8b0d0c1f083b2ad870d0c1f083b0ad833aec21c8e00ad7f04d41a956bd826a2f1ab5dd52f1ad95ade1889534ad4f190c32f44e5883a1392b52d6a50d2a1a6c6e156a59d6e1a646e9565d83820692a53c4590cb50c7eb5b96bb09c65a9cb5b831f2d4a3a4218fd6bb2d6e139401884e301b20ae401780d7063e17dc0d2965d294d5aee2fa831ead73082c31356b78bd20c7ab5ac51f2d055abe125868d25055ab62d485bf1b5d5a8e108963cad2322641d8568b876e0ecc17f82b8acbb52ec37183b6a94f139401884e301b20ae401780d7294d127e25884ab093e4bcab1ed41b0e01473609591cd0379574e04a81baab9b191c12a865c84af191c12b865c885316a4707431f863e10a470d54d5a9aa0ae2643c7310dfd13ee1a183b888530c7cb4896a3063e58f40498429272e55941f183e509c613ec06d4429aba617c4b5196ad063e35dc18f96a32d5a574c2148c9f0bf2321c273965d00621ad415c919707765732643c52b2a0a1c7c18483bb190e5a2c60155d3ad46572418f96af2ba639fc74796b12d671a2c74356b1a0fa313ab57d6a709c55ab618f83d12d4a1c7c214852b09c513ee19a84faacbb139c018963d01261c7c38c83e307ca1b8c15c80db0bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x7fe035806d295501de03b8a6d128a03bc38080cf01a6184c2f688450f5a498a03bc077134903be3798a690b52265c51d4077928a29b453480cf004259e403b81a501de17dc50b40ef8b6a1c0442287fb146241444494077acf21bd403b894514d229b42f685e90bd6177c1d68701108a21343d687fb103a286c31280ef0a6a5afc46940ef8c4e23340ff80ee8a6b005406080ad2a5e15e409a88c709e213ac86d40ef8c4a189c0778015018202b4035806710c223344b48a0327720d4c0d985351dda42fc9178f8480ef25145348a6d00ee1e341e14a1b8de617b42f488e72d7e2882430c8610bd2217a42dc5ed10b5265e00489e900da019c2ce83ad09a600244f4842f08a60b4451b478d932e16a43c649978e0221143d68a1b132e498e1a985e92ba13c0e446881111a5265e37180cf004206949bd899694371bd42f6896d0bda28c40ad889287870f0c52648118b8660521e1ca6d14d216a453089450bda23ccac5812b116501de4a28a6914da01dc53083c311661f162d48701109a1da4408812b0f8920460c282090f8b17b447943c3949a01de5348a6d00ee0f0c3c6c5c311190f0e37a896b0de628ec2fe83f70e021cdc4258843077620b43db871f06e61a941e1827503ca146430283c50f8a20421e1c00913d21b7c036806923ae46d4337868b0d1e28dc5978a4280ef1bd4379894514d229b42d4860100ee25dc3808737108a210c3d687b706e60fdc1788351078a08cca2687c080ef29a43008a6d0b5225141fb806900ce1c04421884d0f6e201440e859b08e20f0c1b9873704ea3b5cac583c500721f0439e807700ea05f4075862a878716a43808843100a166c42287ad07ee611c034866d308a01a4781835107861e3450d4945925e29a44aa8a6d0b521c0442187b724c6251437a83731221251640285a9128a166a931c6f51222056c43749458de62514335983694db29b44a786ed12a929b693193df2d9e1bd44bf8215948e29b4514806900420054458814f0ba6056c09990f880e7039c10a940b00e5611e03580691df561163898f0ab08719ac8f456cfa4c64f7c55544cf885e14cc26753df819e030401080150dda54a43828a61029e22cc94485ed044d4b5e24b92fea4c7002493186ed2d9e27fa95ac47308ea4f7a931ca4724c60e644bf88b102b647262fb88b114d2033c0608069004200544778149044e082409590e4a33f01b403580692392467c33691c0a4c7610455585f50dea25fc3798a8f154629a406980c100da01ac0348a130aca14ec9619263236e0dac33692b50e264b5ac20c06b00ce0ccc155583f910e16d4b1e583d82e605c47f9583b8dce1b7c1c654c180761c84a60583980d2019c7e3583780d23c22aa6d54d00e9003e2ca800eb06b0cb436b5833815a0b7ac18c06d00d601a437b97e3305f1b9c1c856138dee57e2a6dc06d00d61a029b8c42f0a6613429b5c4532b7529b61d68a290b3e29b20b0c17102c14c1e2fe93068137038c04d522f80c6584a393c0870e4d428e073922e8fb71bbc851400b8cda4dc4005416183aa0582007c1770fb612749b58835001e000ca6d582d8656096c156582b8c921212c14c25f2c8d609e0258080b04b18cc38358238de61ae438d5821a9a61c7ac0fd7490f79434e32d95cd2b6d20ee869883ab03b1a94366581b80b21182a08c1032821606638d83012db60ed408f81a4b02f088cc0758158256562aa7cc6b329f1604e2f38cf0b0231024ab5c2fb2ad5603e1ed83d901b550dea1b86d4adbb0d1c1a286f72bee190cba695b72dba5e62b1bd6371b5216fc712580da2a640e40b991b8b017015402c81d0b013035406b86c0a7df4a8492890c727de4992af1d2572bc5601e1c5829107216016149838cb0070c8c35886dab0031b843718122afff116cb7e57fd8656198c32e82df0dce1b7c02a85f729795fee37b82892d9103ce07980aeaff31914226865a8ee7038c3b957f78cc619743228460afeb431c96692c52b07037cac157f382fa05c47da57f188ba5bf2bf7c387051e1974bf6c6e70dbe0e2abf5c76f0e755fa606486168cef19dc37557e7802a009423057e5ac8e190c14497e304ca5232bf1c6f70d055f8614683a705515f7e02c814eafbb0d1c1f757db83d60742becc6470cb95f5e01981972dd95f5692990c9058e4a4a98ed0f11fc64c747cb4c7f997a1a4c63f5649811e02441db528dac920ada927d29125420b14863524daf3a1b6a860c1f9076542e685c928d21860b1c92750b9a1720b0c16490c0a17342e4162924cafa70bdc15d57d185ee0adab7dc0c32df55f3ebce86d6af9b5e74bcd57cb83de05a2be4c05b0cb55f1e11d82bcaf8b0cf41b057c383e20fbabe0d7bd224a3e8c0bb90f882c3042c0b057bf865a0b7abded7bb1f8605f48c857bb82e205cc7f753078a2a4c1abdcc2ff057d52761c6949d07115d9e0619766af6f0c1c3624833a48e41bc95991e910664a12bdac1f702455ece37195f706915ec60e78364af371b74bcd86d6af5f1bdcbcc86eaaf5b0e34bd5c11d0dd55ea606280c307e15e9e950925105864a42994d31b2c424ca2bd2c49b096a40d2bd1c65d0dce191432383652f4304f4019579f867e0d040195799868a5e62a1fc055287d5e7606280c70d895e6e2928562af330d1c01955b98a46158a958cfc70b2a416a8d7d1af0b2a) (ReplayFast.packedGroup 6 0x468c0338fc300da475c0228a6923d201cc38e91e70776100430091ab0e6e218c395407380da019c10184d50a6618a41b4806923720e9c1fb8fc3041e002453480d3019e008400a85fd0c2617a40a7821521f21cdc3dc8887307e04dc09a81d700e51ee6be0933903fa580c426420f840618a41b481bb008a29a4034886f0b56056c8dc95cb129e083c1d342038c5206ec0228203040a17f438e83bb10ba1ee449a8915008a29a4b69891b0bda08443e688c68f7321740ad8045040a17f438e83bb14d200241b887b90f761eb43fd87cb2bd624944c596d310ae26f2492c5cb142e0d4c2f695ce90bb011410285fd001221fc50185cb10ba5b4c43a485d94d2224c06780c100da01a411688790bda219cae8820b223e165487242038406229a3b6c3bb0e3a17f42cc42038ba618a40dd804514d2080c3b6894f041f4ce44218805041e5b4c48a47c187765c123b6c6290ba6056c3b691c88f1b17e4b78476d8c5206ec0ad859d008a29a499c873710860eec402871d041f17f49c6420382b616741b4800914d2033c060806b00d2019c11683a7251246247db919d0b120844101820f2366277c01e873705e20f14a4187c08c5300240dd8a69019e0304035806900ce1db42fe82050f1a08b44ad859d0ba6286c4bd891110ba0e9c4af897f251248741089339024a16248c48fe3241618a41aa921b02ae24924bdca1b019e1db42fe820514d206ec3c680c1045a256c94f89890b3a08444bd894f28364ce24bdc06b00ce26c4108859d26722114a1787ad0612216c1a8495b93c616ac4ad929f136216ac99c884d103a5c9c4c4495b874e257c10892228f1b06ec4bd83992be11db60dd804512b606ec50d8a690eda08443c6476d83761db43c6c95f253e26223b6c78d0182033c1168a3114d206ec50d89cb0b561804004806d00ce008400a8a6d0b2a055c7f4921d02e6447c0a4814f0b1248b401e8b9b074e4a7c3b680e9285e26c23b6c1ab00da019c7f480d1004601d439c873b0eda4f843a38191279247d490a81c5056e42ac16080969737280c9694a6d8182033c11680691ded28c6036806b00d246142ca920c8f9b51242d5806d00ce1f243e587cd0ff6211c40e9339129e172c494857926e218aa4e5c0451396256eb6995bf12b5272e53485ab019e030403480670042005411697c1029e28c410885e9139528c603680692322165491c4a1b93c606ea3c6c1bb0f1a278e439929f10e91e3610281bb0f1a26964bf87c5a53e26c23c6c7c514d216ac0228701134a1e34b69895a8f1b081453480cf01820e9c4af822d0f19269642287ad019e0304adf822d2c8a270a492c41529811f16488929f122906ee4aa81bb134a29340228a1b0f8a16745348701109e1f3c0358069130e22cc1cc89e310ae0eec49283908f8b269452688b30f8a29a250dca69143622cc3e2c15b0f8a298250dc59d1436033c0358021130e2e6c4db4a1bab1604948d288b29407008400a85cb029d26965268955140622cc0dd8069134a056c0048aab13fe172c7738a2c934b280c4598045134a2aaa4e1c0691386286c893817721f5286e0b9817d232526964c389a5073a46924d2c39b1349280e0dd8021002a053c55585cb2c9926960358069071a24961a189b683770114534806900ce06ec49289a5140622cc2d5980c94071c2c52349a580d2019c4d2888d0b8660324d2c06900ce16a4c0688b2924b06ec4aa8a4d14d2033c060806900ce22cc2d597c1045a0e945558701108a1fecaf58925145906ee0dd89258bd229820ddc021002a053a077d2d90b264b1a022ca69008a03bc37688b30b562932077ca69008a06ec2d480ef149906ee0228a4714d201de2d588b0808b011403b8a470dda293203bc077008a06ec53480cf018201a44928aab0dea25fc458822d074e5d424cbc5951e0125160368069258a16548dc492580ee01140dd86f114d21bb44c380cf018201a411688b30422056c8c48705232106ee4ef86ed13c5011603b804510f2246c37d89e30dea0e9cb6391a4808b01144498045124a29a40dd8701109e1f3c37d807700d6019c10883ff06120e9c8d281252efa0d52492c6f514c10f0e2e997c0808b011453482110416177a022c3c3037601dc022485b84920a9a022ca690e02213c3e783fd07fe0b9c0f288450eee216c426881d0012019c02e862b0a1e03c43f087391dda562c02280752c6a3b6242dd4e510b506ee5348701108a213442787770ff620743e78935128a0eec48a85ed1172082c3158997031a06ec2f485eb125224942788578932f1b8c1d949458bda231e9d388b88c53213c3e7884d103a084c31480f107fd13f627e83fa8a6b46ec93f903a87871bec03b83c30a6a0e9c46391a51119231e1e18861824a562c49745358dea29321e1c0770182033c1168a6901a601b4035806900ce0f0c37b86f51526278c30b895510ca22cc10880092326484491d8ff1285e055c335847302e603a4a60956887870f0c03b80c1019e08b437d8a6901a60e9c29a89e30c2e22cc3c6c211244914d653480770e02213440e80c1019e08b429a88792d72177e2f688668a6b1bec3808843100a0e9c3718021002a4a240a48f550e2a4e34bac895a8017146c119800a878701dc0678a690df6034c30983c30dea0e9c7aa43c393c65a8c459407780ee0f0a1d6c00913d1)) (q (ReplayFast.packedGroup 6 0x1e5e049808d1efe032407294d920be100ca0447619eee3fe4164901a855f033405f802b002e179c2f485eb0aca119c268421384260abc54e4727819a032430c42af8dde1c243778091203e023482283a3073a0abc14a82910e4e40a416c8ffd058621b2157c665011e024480f80cb0192005c014900d0d0608dc9f186e70f161e5c3b08ffd04da0b041db82af276d1d86048901f011a55147be47278192009c1ce816f1f7a024480f808d052a0a4481482d91ffa0b0c48088fa8427032c06480bf0056009c00b802912f22a74ab58a39114222bc34683a507460e740b7828d1f7a4034334905d04261c9c7f4822d0be244042314727804e005c0b881791f3a20f482b42138122407c11b82eb0192009c0b78fbd011e3f540468f7d0126414c05f88810ec221f48809041045a227493a8fe920b2084c0d785150e4d22be4ba956a914355ac0648027114255ac06480270d120e740b788af12fa3ef40ad8a449473023400b80910052411c4ba86511ffa0e8c14d82db04d925d6064802711430e74450816f147225d40ad8fbca20300ac00b85590be2135488084d0aad757cc38480cd019600a437886c5051a28f682e8669201925e654880c9004e205c4bc88a502de3ef40ad8a3caad3033406595cb28e21b12a90ca9d2af22a2aa5cd4b9056a4e22a5cc03303425bb2a55c2dd01ee02b2a4ac25b05ad520e07d955a84f708cc13d545b83325062a26d45b2ded510e1959476a507092c94145038a06537aa0dce230b862cdaa05c5b50b7a2d7a5d1cbe302662e8a9f2c6b50dad4f7e191828505554e862de8b44a64b157436e530f8d621b5a969c6f7072149fe36a90ed0dad49f6b7c9682a4f749a48de836b257149c60f38754a4c70e7cb36521b83da079cb3c455587a215549cb921b27410ebe1d792312da9486ec0896e4813f027c16f521587c25b14908c119072147d61f48168a3e7045401951e787120e340fa97ad02d1473e1eb94eaa3930f4420451ab87f61a94ad0413f80a200cc09f80b2a333092499f519184ce591a7b2c5611ec945fe12f865ca24f03ec11347db8fb6136288ec5390da14446298956aa2130e9c15250c183e64302880c4670b8e118a87dc05f00c201947de50ed89b251649d040f38bce17cc0d24049809203ca86dc0532a413e162988ee69e07436c7818f84a1c70e54a5c50db83663e1285fc2f104f9146e28d91ce986f0b1c2778c36a153037c03a46bb8d761afc298871ca1370c0415f50998a42122a844c39921070a24152507bb01e1c7281dd03b24f64c343369324a07740ec938866724f940ee3358669261d404e80981b1035a42a2809d09b036647ca7cacf9521053e2e7c5907aa003422488881af22493fc688481af22393e5688f81af22153e2e88081af22293e1685381ad21313c0e0d891f0907720ec3684a7d94fa24341258952920b239448282c712593b9e18386c082bb05740c181772371360e6c1818302ee46aa6c1cee71f69107627c841c81df360c0c180ee9dcf05e48174d83a00205e47d74c3d806e025a604c17721f92f0687e8bb5a2fe16548b749d5858a0b8c189421993aa08625cdc3a10e1d29b63358eda94630bc43f04a1b8972525228fc4190a2611e220ec51f0839285e0fb816c80ef01dcbf98f949407438c0bb8f8a869b00c4017834d0841057e0ea93e502bd278e171831893bf300456082111771046608c97ca9397012c0a749c781f608b24dec16d02d6030c00c80808847149c211848c936326c4108820b157126c658482091769264e4c98d83162e08245e04993932630241038b66932708441058ac88a231474288862493130184031837292f704cc83a47d9879a49543ec8408862f03a418b807492bf0924776495b80b609b24a2c3a304c624d6b8c835e924b600c1f5491b8d0213041554915885e587a463c695267921e60a293ae90c3200c3fd87cf10320ffc2eec5dd0c55216e42d8ad90b6a2b4a42ecc4118a616dc56f485b8b8616f461e47cdab66194a3dcc3d5081d18a6b378bd88c3f0ed420681e72821177e1c993ae88ef0e4ca5c4401865a10321c7c66d0cd24b2205bc2e5202502d615996f6802702ec05b80b50025085602f9442840b144c20c84768407187c0ec838e80ef05f40bb90ec80e70c24bbe404580e601dc523888d125e06ec0228a69019e03040358067040608144e3822d234a084490e8125244e482c3358a3b0eb657dc1548a43146e0924ade4205840601cc44681bb008a034c06780c1040a4a2411389932da617b43094203819e034c0dd8203008a01cc03b8a69148e22342e182150e3a184c49785ed1e050856523892f00d6019c200820f90b63bb2102ca6900e6223403b8a470b862182101c07300ee06ec1d3929f132501de039892f001227a444681bb008a29a410285fd0e3a080c50185cb142a04ccaf980771dd617f410889c72da6264a101d5cb037503be0bb919880e706ec10195cb00e501de06780c12bfd01ce314800903760114534807700e6592c43f933902b6210c39b88050ed901ce53480770c52080c0dd804500da019c039815b11621c04426881d01de21d426a970b2da503be534862902b601dc101836901a6033c060806d045a0e9c43c9223128a03bc10585df0c2504de932836b256d01de2d4807680e706ec314836900d2080c8dc83a700d6) (ReplayFast.packedGroup 6 0x275c17782a711fe09241a887ab0f6e0dbc335901f1efa0b14814476182c608d406580c90122023c1f988dd05870abc37193bd1521058e11a800d02c621b41778761058621de3f38ed2858726a41e889e111fe57cc14882c290db032c0648091011e57d435086f311b91d8632182930cb9058e0068643046a032c06483f707e61bcc34187610532058a3b0c00d046a032c06483f707e6190c379867d0d5a0bbc1f5801307761f9c43642c3811a02443b088771ee60b0c7bc4877858a0b1c7fd486d811a02444a98aa5121a0c4480d8f79058e524a41eca95055f032c06686c500520a3451e866b055d1f9e32186ef0d065b44b234793817e005c3c947e585321a0a3c9c29f010254743afc4c90cc50bbe0468091212d0036006821305de2a723abc3d113511a86371901485df0bbc06680cb017e005c04086a107465c4c384870f0dc61bbc26586c50db60a741af46a185de005c05f8081019a1a84af987090e1e1bbc26594368d430bbc01382a1074a1a843ab87598bee272a3abc017017e0204064808d011e0744a3c89c68d430244150808d053e0b641d2829905de005c05f8081091e1b1c0648027044a052435088d10b964eec370858d2ad2131c8fc46a1802e009c0a480c902de1a8445f88e5117622dc43488d50496056c87346a1811a023c4968f8b1f2a19ac9f186a10f8e1e4a23ec017004e0524064816f011a023c4b38a0711962214493815b2bdd0bbe06480bf0126023401380170122023c17786ed2b9657cc04093bd05420a7c1d187ed0b96132c26482d9138e272c28481d111a21c9c23e84dd1422270450488cb110a249c36582092a691c9e046808f03a2024c896915f0ca2241484244dd811a420423ec093011a142404884dc85df11f437782ee88fb1c2438393bd019a032c06480bf011a009c00b8091011e0a8414f83a305320b6404087270d821fb42e584cb0992271c4e581d111a22a54049808d0a12024481d847d210213768979141210e30dc8b04213902e084a177c2ef151511f6506868914210bbe55486891509084e5578213021f0244047847c801b0244047800d021e0bbc23ec3e109f50bbe0068213902e26d2087c2ef001b00340878212855f032c06686c5019600a414690190cce2a2a087c10f0cd62a2a087c0270192032c014828d021e05bc7d8410f819600a41468093201e1064289808f1f9e043c0ed81930eea1fa426e400d81960324048808f001a08d415786e30dee2372157c235001a032c0648091011e0abc39387570cfa1b9c23e4757801a0abc06680cb0d811c9e06680cb2c310abe11a800d01960324048808f055e1b9c46e82ef902e2aba157c72705de0abc11a800d0426032c064801700521a0c3ab83812e820fd44cd8013208a29f41368a4b0b2a400a3abc0910d0608d400680cb0192023c23e4727846a003406580c90126024404787570e4e17923abc00d0ebd1c9e37086e50dd21a0c23ec28911b90abe00680cd01920abc3ab82ef801a1c9a157c23501220abc1778fb2855f0abc11a82ef8192009c0b78093011e1bdc1bd83832fc61b942f2870914bd0abe3328213012602340158017011e3eac7b68fc51f7e14640ef84190eb20bbc1718fc91f6a0abc26d87e50fce4fdc3b8847d08f2576c2c7848f092a3e247e18fbb0f2f162423242af81263efc0468f6d0056005c27484ed09de3f047dd86d3107a118c1578a5e8eb3024c7df8419011e3eac28c808d1eda199404184dd03be14643cb8fc100ca1f943f387e927ee1dc43ac847d08f2576c070858f092a3e247d68fc326023eea41ec6ef01263efc0468f6d0056005c27484ef1f76118c9dd84668f2f019407293f88ebf033406487578bce185a3a6c0cd2fd108d6b7589a8801b003411a8a9d272e57cc3de8091011e0ed41ce85fd134221dc4ae89af0d2e2634bb49473133a2654af68990846b1ef454e95f307460e9406480bf004e25044a6891f0d2e248cbb4839d045a24f40b7893310e2244c108815b1f5900360068163abe62a72009c091011e545a006c213153a00341e88756801b1d3437986650196032404680270122023c3af8013073a0fac0b18291052a0b640b7800d0e2e553c37286e72af50036006808f107a08d47e690030f2e3eba41ec091011e3f447d990230f2f2124a2392bc8ebf572c0b182950e53032404687291ef24a5c07894091f011ca607180e501c240b4a048fe082c71bcc3cb40138e9a10642898065019202340138091011e1ca47e88f7702c6004c38b8681204a0a447fc8295008205bc80d8fb305d21d7a009c0910e9a1ca40478fd102c602347bb84190a261bcc33280650192009c811879705223fe4020816f1f66043c2ca80130ebd058e332836906f20dec3408fb30e2e043c0b190228e531d3420c85130de6199439487978d061b9c06580c90122023c1ce83b707d51ca603280cb019202340138091011e0de414883eb052a05bc16c87291fa63de47fd8fb500820b1c087875f10da23ec0ad80128e53023439482c505863dca394c0c9004e05bc05f886d11fe23ec3949781040205641128fac8e9b572c06580c9017e024c04680911efe40843cb883d06f20a447ff9045052a010411a82c707d60b64815886d11fe1d341039781044a3faa41ec091012640840478fd70cca020c807868105d608dc38b942920c5))) (q (q (ReplayFast.packedGroup 6 0x24e2048c6032001003604985e9112e0244095800d0126562c2f4800d112e170c2f78a5081230d3c014800d012247bc43485b111a9024604985e900520234047809103a2236a048c1250121024e049800d144a16f44554093801a00a41a78017004e053c046808f03a22344ac54091ab160032014ca59019202fc2f685e7044d007e2f48027002e17b40a5400d953a0034066802b091a0034066802b090a411400f87df28e6007c43b80c9017e08b400b8027029e023404781d111a2023404781d11dd23b7c77581af1181007e37780cb01920234048808f003e00a448481632dd60edc1f986e72be619fc14a829105b100a600f801310ee032405f808d004e005c04794710b9608b40a781d111a200a400980cd0196024c048808f2dd60edc36083bb0e2e1ba42f28939139e2944a8f889680531ab4394890e803f004c0068877019a032405f8093011a009c00b8029011e0b0400f867128e212fc2e594e1045a053c28481d111a2196c136872709ba28344e088851196249c1258756803f0b0443b800d0196032400f80bf0056005c0478c590456058cb76847d07e612fcae5447d80261bbc06680cb0192007c049808d0056009c00b8091011e058c1db96ed0dce0fcc33f95f32b961f6c14885cb29c20524468850908fa13743934877801a03340158a9d090a5da4246486d819a00ac35686d50ab21212394c32b0e5100360068013136a1f7e1d195a68f27004c4d442c3806e1a8c85480838f8e1d0a006c00d01062a720b7d21902ee46c2041c7df0586205c448886d0192009c0b780cb017e023400b808f0292089404183f30dda572c3c988690ec2128c44087ed0b962274468820b21fd1e4e03787931115020e00b8027029203240b7808f0106234443b88b50f2705cc0be91808107024c0468083011e1e4c83b910d220e442c87f80df006e0bb40eb84a30a260852448c0c9004e205c0b782c30fbe01bc436887d123e032405f8027002e023c0a48225118604ac445ca0321fd0b0e161886d90da47ba43bd5cb04264e5a436c7df019202fc42ac5f3045920f62518f9a85871f7c06480bf044a0b0a3efc0cb019202440479623277a08d437186ed11b90b0e00b80270292033406580c9017e20f446893ed0bd2023404788550b961f7c43482c311011f7e0b9817d0fbe463242ac06f10aa0604bde483d802e009c0a4883d2b96215447b80c9011a009c047900102f6060cac3911b073a05ba42ad5cb116920f600b80270292024c046808f10aa1d84a3584a3107a21c444085cb0b9a224444594b1113920f6064808d004e023c41e8169126643c4ac3839d02b6244a41ec83d094603240468027011e21b44df85cb0b9a05a44e489c513a243c4ac385952bda0e744b0486d81960234014820720f2446c06f8037073a515c332866b051a445242ac017004e052445d88c1102e21a406480270122023c0b788bf0f260d4c3d587b710aa0eec1da485580de024c42a886d01ce05dc1b690f521e6569417585131db521b6049808d223e41e4ac1912090ab0dbc1b8866b23c520f606480272c460e940b790f08fbf128c4f64793812224b488b90eb02ee21a23abc2070256444a187c6390db90b0e25187608427033406485e90b92184a006c21300190abe335905c82c7024404794a4801b00340b182af0c8645fc4d4830f0586591c147886c861f190c06680cb0192024404796eb07a2237437183332de50b0e06580bf06721ef443b42af82c60034065808d012200a4146830f0f260b0c15787570536268c47f87df107a0b1c47e483d9ffa19ac7fb47dfa03e19ac80242af801a058c18780cd01961b141579520858700340b18091011e0b0c54e83b90dc61b9ca4b42c3801a02fc065879302c60b0cbc08013061e00a414680c9011a009c00b808f07e61d5c14d8149044a20f44eb88e9114a1f7c1038f8c907b0234048808f11fe2154335901f1ffa20f47ce4855811a024404790051fee3e4441ec2c70fbe22da3abc00d02c60c3c0658029051a57cc54890090cd640d2161c00d02c60c3c048808f046a26a43ab82c3076d1e4e0068163061e033406580c9011a0244047956f22fe0cac37386df0d7e0edc1f5871b10790c3e14e82a10cba1b9c36f96490e1226d20b1c00d01960324048808f046a058c4d4830f0f260f4446e86e3277a2a723c9c9a90e52004c1dd80cb01920fcc42a87932be521560658029051a0234048898312a62434548910904920a7c1a887ab0f6e0dbc335928f21891d8684e8f948e53023404882da861f003411a81631352228400980cb00520a341dd82ef054e0924394898312a62434548835111f61eac18787b722062392394c00d05de08d40b189a90ec20f4445080cb00520a3406480930106009c048808f2b9605bc39488e5120e240445790292056406c7e990071f6a144c175823703b62152457d0fb001a193c04980830122023c18582c5062222bc7e890211f661a740ed85132a352406049808d010602440478f771efe3df47b78f791eea3db411b851303b657a2472c08d11f6239447fcf7d0cd63dd247dd0290cd6401a472d0fb019a032c04980830122023c45786670cd640148078fcf1f62406416282e30a26076c35f86c7278922be048901f058a2422450c0cb0052058c146823507760034046809100261d841e88961123e) (ReplayFast.packedGroup 6 0xcdc9924ff99296251c7fc8cb32e6a3fec35986b50666573436e89cf28a64c9400c980f015a55bc15c861f18d53fee4a58947303e32e464b86a518f24efcb498cc09ff33fe47e8cfd1192d3fe66618ff91982325c7b98cab2e6a2e7c7fd95c919725a6442287fb193e17a4645952f200304b45774fff9ee632acb9a8b9f04122bba7fdcff919823dcc6558947129617f464f8c6b0c1e18341e893932dce10326d3d8351b4e272a7fccfc527793f8e7f18aee9fef1bbc7fb4fe39fc6325a7fbd647052257d27f1cfe30bfa330c7eb904518e53f8e7b98cab0b6e3f8c6599625190214ec31288190ff615e421795ba9fc73dcc65585b7208a31cc7e688190ff65614aca812d190217e45cf4fd7a72e0eec7b98cab04220ff463587cb2cfa1eec9d28c649fab15747e9c4d7291213527d9ccbf0d2a3eccb774fd19ee632ac2d58aee9f9f07b4a324fcd842216dc3134fc58dda330a7e1d5550dfd3e5665f89590d2a3e527e0c2892cad3eee37786432c8e5b44b644fb5825a56027d9d62519653ebe8ae8c229f570f4463544db8a4a136a7cdc5b12ee93e56c148cb2901b166c0c4876b10193e2ebf295ba9f0310e4aca8f77abc2194a7bac12d21aa00a27b9c5e7193d3dbeae58cc292c3258498844ff864e13fa7b6ce2126620ec20b7c16f20613c0e91491bf02ee40fa774c08500be037cb194edb8dea0e248fa838c9c13174c2ac85d49b4f1494b3695030206136a599c4510cb52c7e70a85bd169d169e2d38b1f1b4e2ccc2d78e088f2f01643cb4ec9872a053275ec15b14713ac6905919d02ee4022710c3030519384e0f883f29bd30e841af86e30e15376614786d693470f5c4d14dcf95961c726e6c3d115965b4a6dac24b2a59367e030805f031135be9c9840c98b30cc42084c378b6227a2610c7170a625eda5d9c17702f23e0a1e0c17707812e963738347068a5c6a5d0c12b02662eca5c3c6f30c121adc38c4af588a2198a565c40b0812444438d4aaf884a1212554c01b005a052a552c30329512a560a1813d127522064408a95025a04d45764a95966e04ac6444a9181ea02c2273c5eb09ce1422545c6f30e392a16a3e871c92330bc448c47878f0e1434b0a4a7d80be0b949e14a65817e0324115426784ce35ba52fc113034929460289680949703d4522c051015928f61a0816a947304ac0c2947506a528d62128488942317a4748493384ce24cca8c8364941b15cc2b893469413264c1149222940f367c6da8de8928325046e78a070d321a4c7584a079b9e3af43278dcf1d91280e0fc87bc8cbf53f432f49ed8a761b324f0c25d2c85275e0a1827693a30c8c9f249cfa1a65734a7e95b72df9272e19686dc938b54648ee49c18c865c524dfc329054d26d638181850ed221324d7c25b21c5268e19d84770726505420449a1854e092499e499d91324b4a4cac02f003a05224c8c991025a04cc5d0499197c204ac646498393062f5c0958c84930704b40998b988c47188c4c185bd0b8638224c6d40b2835260e3118e590c4616dc709497da36e45440b9903692eb25d45b28b3d0b3e2d324bcc3432fb90606c06897921de06047db497982f605d47cb497592ea589c59949758b6a4d224b3c32d0811258646a84a920ad25761058f2092b332e43478cbe91f70bac47d48b782ba22da499c44d08ba162c6b747e9a50a0dac8f447758b4656523b8c1f90c2d079e0f3928d2f8a044cb2e474b8dce1b7c1c444db860e55b20c8c0ed1265001e28780e509da06443ba87710fd21d2c26d80070131254e0f897da929b0bec3698338928328d46e68a651bb11d467149152801f039c0074277867a0d92002c05f0fc24fec10a87510e725034002807902b609da3fbc03b00ea1ce43ca95408f0f12743ee461d896618743fb87dc849f08cc01d87dd049e1e1c3a0493385d24fea319c5230c66184a33bc3b3057d19d633a867b0dd519ce3398676925b007404049278922527a491c243057d24660758214922714bc246490f860a14bc35f490da6ee4f22484c6fb0bad241e08d97aa920b019c07e80da9203075c17387e091ff022417693fa91fb1084aa347dd81d601d223cc7dd08f1151607886cb0a8909e633582788fbb1f7434f48fb8112596a47bd37704f923a606d94f92976148c36c48e5866a1b7407f82ac91bb1bd41f0906c91ab2354825849d25f52356248849720cd232e1af93af00ae052a461c5bd0b863882460c32b292922fe781907e917708e415648b7a44622d67f1817b231121760bd81810306439242dc85b10b922be0d18b3e914b22944578b8b02662e1a457c12b025a3082452cad3156204d456548a1ac5e40ca277d08122c113ae275917109de421a275c4f109d6421244ec6092975224602d846682a301640a8474f83ee07cc09145438e9e150a445c19f202122161db81f1076122065608bdd02662e7243bc1f30bb6069a438c4a30585068ea5f8af51749047e08f81a290db04aca9a486981fa013c04047df893a124482747db894e4c423abd06909464c4a394c6430d5a1bcc436867c8e4f591c14682a68ce30ccc15644dd85120aaa23ec0951dbd024e29d862a8053168c2bd401f825a15ea006c029011a023c00681d1003e2962006c029001a024c2f487931176234423e891f12320034b7583d112b111f600f8871040e3baa049c793001a)) (q (ReplayFast.packedGroup 6 0x8942fb8072a1d71ba41b0407383fa508c2de8072a1cf01ac034898baee20e1a039c0090e0201cc42294490ff6262cbe289e921cb049401448a180d2019c45050d5a81e54d2039c701108a1eb4035806706a201cca174a1d8b9a01124f3d52521a927964f28a1d13cd43564ec80d1019e0304035806900ce57cc1f990d326b229a44c388b3045a0844758816f06d64622869d5f32c9942be036806b2ab142a603680670b3a16d426a855914d1427e1dd806b00d249ea84ec5d7116d425e81891c2a10f1a24329456b82661344217857c824315ac0904dcd87a25bac6e64dc5b01e373a3efc7df20d64b5c98a42ff85fe32023efcdc50fbe416a842c20d285e03a40c55081942e521c9cb507f8dbe542283cc12d005106c601780211fa24c5c871400fa5be4b2428c92c9244e4b548de800f207906be0fc95c707d906b60d681b1035e448a0d6cedf035a42ba83bc2fd05ad41b6b528eb92cb23b3a834c08f28c5417e2f38e9083bb06bc0ee505da19206cc91350458bda0fbe0e896f707dd410638c83f48fb712543ed503fa6064c64248932692eb0214045909e8c47188c4ba50338b2616449575031a06216542c892e4a0634b9c2c992eea05b40b48e9851523b140b628c851323bd40960d38122a0471bac2b8c5730ae200ca364d2dd0d924a82810d0091cd139be925923d0cda484a2cfd3371d5a39bc2cf8e3ea03711c43b050158b1205320c7c18f2fd636f2807d2b120e100e603a8c2300723b7a804c5a32f0d249e0d0857302451f5e49387d729850eae0f883ab023d000617280e900020c5a28dc0df0a35401e1e883b0a00307640f191949dab019c02591f29d9b3b7c8a182c5228d2b164c88ac5026a2bc2760cecd1daa1a247604fff8e36444438e4ff98e3a2c120d4c1a903a13f8e0e885ed2f8536f601c80e702fa01c20d4c5ed0351159e0828566964759946de85ab16453f5e07380df21552b2eadf83d707262b2a134c26904ae56da7e8c395275d396621c96952b2d36c6b328b4d1b62170472c4fc58b1e16448e04fb38dc61b9c33f46278f5a189a7d7c1f3034d1e2629d86d081370b9c04d93e70f113eae38e881d0bfa5ae2313c8190f92084431388569f2b1a64b1896a88c4f1f043134f858d36535a7b9c25f1edf0cac33186dd0a060b7a6f2c1791f1133064b882d884d309a432d48af834622bc5f2812b192109a6a7e82690cc5323e4a092da84bb094412e8032974706c40ee4151a6fe05424c1c983166204d45734af395e62e8c096812b191d2bce59e8ac7026a2bca65fd129307a465265ccc1d1d56522c71e4cb38f661da440e818b096a18aa655c01f175a04d468c4c9785e20bb492f4c8b8c4a35f4601820716c12f165b18b1304162b125d8cbb104222f12640c6e30dd2248a63cc6e70dc61ba412182fd213619fa29cc53d0a72379226dc10309b50f1e0f283c6938b098c4e247df89361f7a4eac0e313a92a960f694b28ee72a943de41dd83ba1dca493c50d124d243e33c890e929b04144a64c738e2e3e12632c399239d30f619682d6984700dc8544a4b8392292a0d4c1ef0351140e07c8502973f4dfcbca4aef87c660620e0c33d03812a963ad974892c30064984495982ea5eea4a5c5bb2f0922ee45d82aa91ab03d4a6f480b81ea202a412c5e9029920861628c3c878f0bd41e3409781c654fc04b46ab83ca1aaa250c82111aa128424c8493209120864108825095a129482a4825a5e612cc823482192c24bd240dc6df0dce28d2354d5c9154a1ef2312c625041208445dd4625acce2c422eec4390b6a586a00fcaef0e8a32fc7ff801f19823dcc655862518e6170c64b9339109a20742ee942e861b0c3435486ce8e8b007c66087451ee632ac40d8c8b0b6a560437e884d103a327c4108093190217e48008b9e904318946398f731956082c4124745803e33047b98cab1036322c2da86c70c4a31cc7ca8fb318463204188853b18d65bdc5cf820b0e8914deb9986892bc2565a00fcf731956007c64088210a6e31e47b797351295208640d8c8b1ee632ac00f8c811fa218946398aef192e084431588190ff65ccc2bc857b196610bc0968b9f18d65104b7b481b8bd2327a00fc5f91fa23dcc655862518e62e7c105801f197e206c4ac8c790a7a18ac41087cf1f5e3f4463285f51ee618941148aef18e632ac5cf820b19160534096912498cb3dcc2e88459288125667e2894b0e0d206e7b986250452007c65f8b9f103632ca4a5cf730c4a08a45778c7319562e7c10585cb191605344a3c12d1dd5206e3128c731ee632ac105881b1e461a5c3448c791972172c7f18c8a903718946398f731956082c7e88f20803f2e7c5778c971986007c2fe86251fae31ca00fc9471296607c65c8fc51ee632ac7e8862518e65ae440c881b0ff620249d88c792776007c64546259986256466086ed193e31acb6985fd200e2bbc7b98cab1ff232fc29d8fd10c4a206c40489591982325cb11938d18c925664ac8c9e8bc31ba437096d30bc24dea4accf731956325c2d48ff920123eac4ac900f0bfa4e0a807c6f32da631aa7d5d009192e3dcc65585a91ff232fc37e884b109a1ccc40e86250bfa60747d550099ff232fc7b98cab0a76401e2f58c80a00b0e646e749b582b626d27d5cfab0e3d3ece7d98958a0070cc410f84109ff3330c7fc95109ff7) (q (ReplayFast.packedGroup 6 0x19cc1883a700460efe456889f2bfa0c44184955710d5008e2ce80230b8e29a4b8296a313b1008e2ce87011086201437d85d30e3a17f4303859902b625b2000c1bb0002008c1dd98310b3a2764380884d0ed2034c06780c100da01ac03488b310ca261c0ad83bf0ad628b42e38a69045a185c1088189230a46348c9872b285d15ae4598701108a1fec83c88f307e717b453040238376167438088430f6e21143fd86fb1166008c9d28986804722cc035806d0d02167403980d301a2019c1ca89a512aa1b04704856b14590006035806d0d021a844ec8665037601cc00480d301a2019c01080150d821b1c01188b312220fcc1ca9543134a25540a78a81145a41f40998c871f4e000489e43f381a2033c03483f3130e056c8e3402381a2034c035806d0d021b0403986fb00460eecc1883a7136e495415c825b10a906ee0368067037613544fa41bb8f9a01b403585a503761f1437995f70d021a9454b8a3f114e14cc99c884b0e661b3434a8a728f9b16940dd87c52b962a6a3e2c0d100da01ac34080d30d8116962d28a868377169400489d900da019c3e2875b2b9627cc4518a8f09aa06ec2998a690422170ca8547c58b4a01cc004806d00ce1f144ff8a931166134c26a81bb29b61b4c20e80cf018208b453485a50012276410887cd0b8616ac52347cd80da019c9228fef247248fc90b8513016d1f1600494710f9a27ca2d2c07300121f14ae585a513fe1f360dd83a3008916963e295cb0b4a2a043e295cb11661f14ae580d10cca034c36187cd2b9601ac03490af105220ac8d3866d23d920ae2c98a4c905301b4035806900ce416c0bd91a08f9b1a2455347c58b4a279400489d901a20304034806713f622c453d87c51052084453481bb067259546c147c580ce01b4039800913f6135429984d3085e199403587cd054e096c1d387c515551f36184832b154625f43e686d09053019c036800913f6135406880cf018201ac41482a706721b4c0dd822d1cde3c943338f1e905329ec485806700da01cc00489fb09aa14cc269842f1162276406780c1004609244ad835d0cae20a4415881d0f9e457455181bb14d208b4315817580d2019c42e8fad02ea3e322d2c9e500da019c51384d308a62a7c5238a29116201cc01085a5154a056c4bf8395129e5f7c0998ef4954b01b403580692346610c8eb4a9fab962a7a513c9e50012592cae589fe93cb27d44f28aa5144e1a3c37f884b0e6601b403384d50a66229c7cd86cd0d4a42bc2d88a369f3727945528a27114e1a3c036806709a6114c33280d301a21afc38a90ae954b27940368067154a21143808f9b09a642a40dd8a690b86227c22988869f372a9442280092c5a4ce44f44aa593ca00243d687fb154a3e6cb1689f10cc643d49a78249289217bc1ab813328452a964f2842f154a58b444f81bb08a629a444385b50af12a964ec80cf018201b455290ff037629a411685c30422435492250ffa84617bc87ac009019e0304036806b14d2585c11685c3241e435691c866b248d2a962178577154a06ec2f897e6954b16f406780c100d2019c534822d2f7a538a513c00900da019c45689f914ee134c2178453144e16f4b0f49e58d1659c44228823154a5dbc4f250318b62081c4da49e58c9e3e6c4f582d1019e03040348067284627942de85f92c820894be049eb801217a44f54f9b80da019c2694aa580da019cb1694ff09a529c681891c493cf1a3c538497d8d2a1a2454749118dca1b84036806b0d0521561959608907702a416f44cf8d1e01b403382d1099e20ea29ac06d00d6019c26a82a70aa2097cbc441bb80da019cbbc415d84c60aa2039c073114d04be0ec821680e7279c4ec806d00d2019c01080150a6a01cc2bb814f03024c748d28635025e253c523813321de45342ca9154825f01a40338015004215dc0a781810b3a04bcac7806700d200540108577029e4c740fe806b122104be0348067002a00842bb814f0302167438088450f5a5cdcbae892e80e714d4039848f13b2033c036806b00d2019c010801503760574494814f10be060498e81fd281225f450a9339108a213c3d687cf07fa0eec1c3896906a6056c1df812f236a3edc8ce850d123105760dd853500e627640348067134a06040ae812510aa2a947cd892e954b2764035806721a921560348067030204940ae806b00d22154488c911125e0e1c99c83bb284121561a9806b00d21ed43d6884f0f924ce41fe896b07760e1a0ddc1bb0a6a01cc4f38a2910aa26962e3804490ab279c52389a5018201a403388b700e601b40ad91b52372163c8dd8aa509a906ee29a807300d2019c5168855116e171c0dd50e7826e46e242ac0cf018217bc116453593ce14d442a8021002a4a240a5806900ce22dc4c5c5f30ba522d60c2973d0ecd215606780c110aa089238ac5bd0b62285229ac073019e030403480670a6a08b411285c7028a060229ac07313ce276406980cf00d601a403388b7251248742e3814514d208448c488b5148e056c2ca897f0a6a0e1cafc87150c2d22d60348a690422462403388b70b3a48740358eb121fe262c380884d103a25ac45e8595277101ce4f389d900d601a403380092c9601cc87a85f7285658b41038eb1231222d4873896321ff0daca7b50f580d2019cb1690f18baa22da039c9e72c96276406780c12c5a) (ReplayFast.packedGroup 6 0x2ac067806b00d2019c5348227116e3ac490e8589138a228420a85a504124624853818b0c56056c01b87868b4b049c0008333061223b447095fd0d4a19b4a6d88e68ad717bc2ea45418b6226d229ac00100d2019c0c084072f8113f6036806709aa134c2809788841f098c000833309fa083c4f384fd8d161a54546420f80020ccc1318a76824f01ac03382ab153600041cc820f08c6049c29a859d134a011431f870110861edc2a08a15110e25a427e93a48a83083c23189a50b3a17cc38088450ff657442bd4535808a019c06780c100d2008400a85510bde053c29a80af0be618f405697c110ce03cc048420f88c601ac03382a70492592ca2483bf1dd9049e2318541024e083c2b588450ff656744d2886f0ba62694494892f20f217cc45c420f824e150403580672b3a1674107456b80da019cb5087008a83049c231894f116201b403384d509a226942178a29059b04ccb3b4127859a592c23183bf00020024b16944913d2049c4b183992be227fa093c70110861edc004800102b64e9409384fd87761032231c00100d6019c1cf82aa877f0efc2e285ad11190efe61b887e859b0004166839f00890b361df82cd00da01a40338025002a175c022818106ce21fc13184a10bea118a1dfd64b14d20b340358067001227a415185a904920efc7768920877f033c060806900ce0514113909d10fd0b36b2582cd072700040049423073e58b4490912b13d10b360358067055509d68e589ed0bfa5c22139c8b11f8622b20ddc15903ca1cda0bac5ef2ba1055e03680672b5504c604a82cc824f00040fe82211472231205bc001072657c2056c715111a168c443407390ba37940ba405d867a401a002cfe1230e05ec90b4001800a17cc00086fb000a06ec2fb85d280471cc4380400193ea00040dd807313b2033c060806d00d601a405b8023116201742e389a514d208b4523839504224bb44bf405d80e606ec00089f5016e008c45889d9019e0304036806b00ce02b451481330262049c4a7839512fe055c02e822d04e605cc7f48fdd0cd660f2139c06d00d601a4940405d837627d40398001016e008c45880ad145204cc4a7839512fe01ac0348a4702b63bec03981bb000227d405b8023116228a40568133129e0e544bf8a4702b6186c4ec8131024e055c431859d0012033c036806900ba09cc13a918d101a166ca048635100e47548ec87fb01d6143c2a0954d086215e213ac073037600044fa80b7004622c451480ad0266253c1ca897f04e6056c4ec8131024e055c4318009019e01a402e84730cd61c9439d98390fba4654a0491e482af218c036806b00d2019c02e817d02e208341008fbd1f6209cc13a92b5148d008e4fa81bb004601ca05bc023151d02b64fa81bb00e6008c4ec80ad1162084453485f3000902b64fa81bb0b3a02b453485cd116228a452380b712fe056c45a40b7837602b453480b70c6a01cc4fa85cd148e28a4458859d00da01ac0108015072a053c4a781570ece06141df91370b2a44ea1dfc06d1de219ac5da41578ff6414205bc9f5037602b453485cd148e22c4039806d00d6008400a80b712fe0e540a79115223e19ac89440b780da01ac03492ec800b27d40dd8073016e001401188ee800b02dc43388d30002239c00280cf01820894039806d00d601a41df95d102ae0e5497688bc877f02dc4698867267221143fd80052b0a23320abc86700d2019c0be81711dad02de0108015000a052c4fa8001037616740568a690b9a02dc45888a3111a221c38088450ff600a4ae8887504ee09241319413113d02de00289f50376033c0608225015a29a42e689d9000201b40358069040e02dc5108a29142a4a044ec9339109a1da40008a2110be008400a814b019e030411281bb0b3a01cc004806d00d6019c0ad815712d20e5449495d106aa42147c69115223e11cca6040b793b2081c00280cf0182089401080150296251a056c1bb00e6186c02283a30ba5001606780c1044a27d400081bb0b3a01cc00489d900da01ac03480670b96171c4d28a69072a00144bb88a314762a3c0ad8211230a3eb48c6942f2c7a17fc05b4005837627d42e38a69134a172c06780c1044a01cc036806b00d20e54002897f1162291cb0692ec800b06ec4fa89d90b8e29a406780c1044a167400480d300da019c01080150e022114426884f0eee20743e785870bea17a405681a50c260efc46b94e504161d841fe942f0c5614340f282e7252e00121dfc0cf018208944ec96b91386219a002c06d00d601a40338f191e3e3bdc0028ed8875b02bc0e8400193ea01cc00081bb1536008e1d18a1c800300040dd80230eb62932011ca4d0de657dc51b859d075a01ac03686810d4a290c34a8703108a212c411873309f900060dd859d001201b403580670e02212c39986810d4a00044ff875b0de627e4afb89f12bfa1a5418489a0800301ac03686810d4a06ec2ce870110961ccc422882300021d6c37995f700460efc94f899f135613f603680670d2a194c9b886cc877f0eec2ce89d90e02213c3e7884b0e660344067806b00ce0fac1df84fd00e61bec1d389d904b615ac53b96e1120515ae03986fb074e096c12489d9267a5e0434a88ed040e53da1dfc0730df60e9c4ec806b00ce0efa011c06b00da1bccafb875b0d021a94039859d13b21c0442587330df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ba7434980020d222f1c0012dd916de00095b68b4b0004aa845678002282a2aac00125750cbe000832e8a6b00049e7451f80024db228dc001262d13f6000935e899f00049c9446380024d8206dc00101b5113e000933a80670004019443d80024cd220ac6f507c259f497e97010e35101e09a812d15c50fce08c838a84e71bd413943bf8d4a17f4ae3439b80021bcc5c3907a872716f40ab427380020f5c802415d873e0c9c12d815c841f341434a8d0883ff1bd44d140a981520b720e4c0010dea5764a2c871882eb000437a8aca82bb56b415694010821055ea8a943a80db01b46eb4127826a5602068c12504ed01b6093806d1b6603440ab939681a3034400f81271b5236bc3f78b2082af181cb8f406d824e37542dd800113ee01b40ab981f1b95055e6ea81271b5236cc6838701108a1fec2bd812502ae370c2f68bc7026a007c131827682af04946839413049209dc2f680c1ad7a007a036cdd5024e36a46d9815701821bcc6d7806d0bfa05742cb846b1b8105760938db300da181c2e785fd1b5e36a406086651baa341c38b859702ba3d842f19011003e5644590415d8832147c289957680db03040368a8a818337540938dd31b961a3c06085e71b65055e6ea8dc320da1bf442295150bd636820a1c1352ae104de6d597631b8d03062e78f6880db01b468383e101a20e9c6d980c1024e179c2e741278bd236ca060cf531b66049c30380c0824f3d4c68383e507c236cc7aa8daf0b22163c7808f4f2a7a575c9b385e481a30344b898dd481a30eec0368d5701a236ca069c6070e31034659080d107fa081c2f68bc681a31f2c42393391b5d033e0009772815b153c36a406d815a01b43038db280db01b46d940c1964636c2036c0c1015a183c2fe8d071b76033c6ea96ad275207f403696e4819f000468383d12dd615541cd8b211b5e336c0b6815b1e11030600080ad0c1e341c06086f31b9a01b66d783a50732336c2eb816d164601b2060d3bf1baa0004056860f0c1a17f468383d12dd603049c9840d03fa36ecb56963c8183372c3478dd2815b36cc2f38d072cfa59e4a9e83d1272e36ec6d78dd52d5a336c2eb806d9642056c783406b82b63bda034c1330b6e189c1a94067a75618aa022ca4b039200962fa814c804316543eb40158002050cbd04009920e05a2000c00100120e9401280150012011450e971314990056004870f002a00242e589ea802b00240008025002a2874a9440158042005403380692512052c1f995f3001101a64ee800880cf002403480672e2622ca034c009287a5c4c4c340678012056cb8980090002567c06980d1152661044a28463154e1b0c54084050d12427c8cf4045953e0022012d0d30011002e2ce952880130024036801500d200940228001002a01a4010800b029e0e7c035806702b9002e0008009024e0c9c06780c10042005400580ad015e17cc82240ad8bf20022022c5f908cd002e034800b00020024110804524e6174c27e404580020024110804480db002c0008009024e0ccc3c685f3001101a62fb8008801700242fb964b0012049c000806900ce0e4c00585d900da22dc0c084052a6501b600585d9024e034c00083330ace0024036806710fe12842fc97e6801758b4004964b07260004110806900ce43c2004c06900120054010800b029202b49448067030218ec02240b78d4a3f0a056c0b70016049c0008327066622b4435886f008a58b409b859d015a055c852889e801302dc0058045001204dc05685e9112504de43781752b15002605b8001024e101c00a802100160524004804480e716c4c0a400980d2019c00488d3125e60540958072801300242d88535026e22e4462912b0b8e233209bd339108a1fec2d8981520f224a44d29448816f0054010800b02920114060812700020c9c05588b1121623bc4a7812b1dbe02542f88a128017049c000833300da01ac034839f0016177c93983610d4202dc4588aa3148e25fc53d928902b625f4202909f238d02de0938001073e002c1b3806b00da0d8435082492f8a49cc2ef820f016e101495c909f267e25ca05bd28910e9002e000839f024e0ccc06980d1001611dc05b96130d862aac10792e10016000403580692cae0e7c0938477080a584c05b820f002a03040938001064e02ac459806703fe002490e90c9026e40f20ffc06b00d2019c758413785e6146a005c021002a052c2bb8001073e03040938327015601b403480670012002c458890b11de291c4bf964b02b646d47db908f006e308c04a873b14261cbc22791b3082a10f2005c021002a052c000839f024e0ccc184800b0b3a0efc09b88ad02ae227c2678695114607fc1394137877e16740938001066601ac03480670b6222dc4b58a43080a055c51b869524f5002e0048021002a052c000839f0182049c19380ab0e02212c421884d0e661edc3b4881d001621cc4b188bd11f225ac09b85c72b3a431c2a8809512c904de06780c100d229a411393b9132e4872005c009004200540a58001073e049c199830900da01ac09b88ad1ea616244e2889f1e9e3cc47a695fd118e10540054137804200540a5812500020e7c09385a50c2e0024000806b03fa10140c2815b13d2171c09b4617800200240348067116e102c2e383bb274a27a22d2c009004200540a5812500020e7c0608127064e) (ReplayFast.packedGroup 6 0x409a05ec0230d3201b4011869513ba167c05e8e570456268469b422b8d2a2d8c34c8d7f2672081c426884f285e1da43e783fd07760b9c4d18395195a04ac1aa818b049a092c18b40bd80461a542cf80bd13d21a545a5820913ba06ac114981519320e5478e40bd80461a5405e89a112fe353a05ec59f09860a24011869513ba06ac37b8369045202f4459833b072a26bc433838d045627144b08eda916717a465040bd8d2a1a2c05e8601b02a2c4a05ec20b0e0250bcb1e8845109a213c30085ff0eee20743e794e50c564e9c07882e7017a3c62261c59f00461a542618e571c4e3dd45b144c380461a542cf81ab098638445a58209025a22cc4f4c9a11a4522ce37d85d313ba08a48928ec92445130eba6828900461a5437b800d09860e644d0897f0bbe331434a8d1b0d2a22cc58044c38df6174c14480230d2a27742cf81ab0dee003411489e913d60cec1ca8867071a08ac08c89c509863b6c26e811127fa02424f5cc8d1eea2bc24f4c1ab069e05344f48b3b0412264489249e991664f3458949e78b5227962bc86511dd915f6328857c8b3f008c2cf86951831167e2fb859e93bb277472b85b116c527762e185a916952716144800d09860aa22cfc6fb00461a542cf81b105121bdc4e28e4113b30c1c68d49c585121bdc4e2830718d6273eac78b7a938b3314ac88b829387050401949bf86860f84b3e83910c1604640b483b9005a57924dbc3cb0815265e2d885a3166923a614486f706760e54423c389071a07d40b48111275d008e01187358bce39fa28dc34324220eca183c3432429008e0118e9a841f0f8497e41b18dee0cec00681b1072a0a24a4e4023804623a469e820f2d8a3afa107c1991d01008e47480230d1e1a6c0068fd121c6049428d8145041e38ac72e868f16d21cd4ac2420f872a219cba6820e83130f540b440238046211c00682731a7d008e4238d39108e265c67f869b2ebe01b41838289108e00340c483bb07d20f9c06d8c6b00fe3bb412482a70612008a0c4d75f108e31ac34d806d136e347c57e94fb109a1da4ba68289001a0844a178309054e01bc03e81890d86055496949b78492347c7e594fa93573bb463549a385120e1c37b83892f1e0034ba686c302d201f406a80c309ba0aa412e8338932f34fc423c8e9108e0f2c34789a1132d211e474868f134623a41a1869b001a0a24423806d060e5b0cb6297652e9a26da423c8e90d3626fc144834316e226ac10883fd0f96211ca7d8e60937f0a241a1800d1aaa5d346c683072d865b14bb289b7adee02d40cb825d01b626d603f89be93570eec1d989a582324b4a4d1c99707c23ad24cbd2fd1cf9261ebaf8b71042253da474cd3b11d23a743478e99132e261a4d0c3cb07324ffa4c3cca716ba39445ff981516b923a6474800d130e0e544d081751d7d26866078d890416267e1148f1c930f23a465a8987181d265e1ca8866930f20445b648e9981a34ec347800d130e0e544d7886711d205d475a48e998ae361410583111e3a3d0c4749352930f007c4088b6a90cf4da413089af0686003437b8289071a25840678867084a5f8a4bec12b19660d4a261c3072e9a0a2437b807d00fe1b0c1c4838d07ce52d2183c4830d6e58fa115d74d05121bdc006833b135e0e241c697a9299e07d411583f1284e0c1c26e82a52c7e1cb42618617022202422efc33b0bbe25f4088838c92ff0034139497d8c2e11da4bbc22318b125ce19e8df3073e25b6130896ba6fa5f144b4c11302951b2636492d092cb08240494963879a1f324aac33d073e549a4a7c5bd1f69251e0f5893ba782089a499c28707e924be1cf95ac925304d4943492180762052488d1c3208605dc915488b87a25b4c445935d03e610049cd490b868607cc1d94907ac3a0e42481c119202123f604a8ee091f3081c51c48edab9223b43de48558dda274442a86dc91e751c4ae482130ee50ebe1e886f52b7e409c1d7953090ab155c42a45ab841216ac75e48a78d761c6a0f3c8a703cd23be004838691db07e4b6b83ea91d303149aa48e7a1360b6a470c0c701ae0892077c0ef11c248240bd918291c303bc7ed48d7880a221a469c9a90f892336305871c918b1c74b74871a917b1bb49c248b9855222e41524869855221a415248b981fa020245ac5ed07a25bac20696cd04361cdc882871f0a465132445c3d12db25b4a0f3c3d1073e079c8e496e511160cc411348078662201a459d5eb0e6b1cd4a7d48b1a46206941a596d4915b088c06d48a78bce079e1e8901100ba0cf41cf91c92dca549c19081e68e2b57243058714914703dc05848a184921952000c00120d1227e0008dc4912700048114571800215c2446c0011b99221e0008ffe84bb000412e4269800209a226dc00109b521fe0008dce90eb00046d344f7800213da133c00104cd21ce00089328cbf000432f486f80022e92435c0011419219e000893a90cb000454a4863800235ba42fc00111f9215600088e890570004a5c482980025eba406c00129f9201e00094548fbb000483d47d9800243b23ebc00124fd04fe000813e8f9b00049c447c58002603a3c6c001302d1e1e00094108eb700043ec4737800253e2398c001139d187e000861e8e570004beb472580025e8a1e6c00107991c560008c5e8d9b0004bcf46c380025e622a3c0010a8d19b6000975a8c2f)) (q (ReplayFast.packedGroup 6 0x59408e837d06fe1bac14582a704be1964af186dd0aae02ac0488bca8517003419a8323065602ac145809110622f2a0d8c29f01020a6415086632f3a06c24fac04d00465c7448489eb2cca28224f9c9f30d262b0459b8aed29222d1a4f9cab515c62c6ca488b1893cf00344f349f1916e2d6a4f5d7ff07320ccca8886dd0a4a155c04093df0d89217e006880d10be196a4f4d03922a605f491149e780662034225c44b0cb52716b14800d09b760d44e584db12cd21d636e828b8aae152406d41bf9b2a1a4c6ac404d8046003437b95bb2c8e190c02d81bf004601347c541bfaff20a2cb64404d804656ec321844b2ff5008e43a81bf009a008c37a889d119a003427b9478932f4e4408a48cd8dea0fa4466404d809a17bc0df404d809a3aea42bc9972742382a024d5b50092135a026c023037e215c28d804d13875e046a5499f933e38342d88b36809b1a2c0268e370d16305c7338f7516f1267e2de85a3168d21e674d868b1d410c5e34c9450837f0c5c01181bf133e21e469d499f862e008c0df804d0d16350443cc3e12cfa242c20a4875809a01b43e0c6990d263aba18bc3171d360c5c60683172ebe06fc3e086f50e022134427881d0f9e1d4a3e0c8751b0e0c5e026868b1d4206fc345804d0f822714609831700461a64345804d0d8e1fc443c8395135e23744a1c5e91a511fc6c0a8b72862f1a2c43a804d161e2ee42e19815062d1f0634c868b037e1bd40118875009a1b1c37d898d04521fc42e987c110f20e544a189df1385250e105922290f32a24576894303262e723f8cd631772522c18bcc71072a0c5a3e0c68b0ede1f04a7d8845109a213c3fd881d0f9e279c3a98bdc8f833834a458bea8edf16a42da8e0c8ea75ae43e093a6862f26bc46e8d00837f21e40df8e9e83cb148c36a41bf933e1a4c43c887500461b1c6c68a8314fe2dc40c98c11062e0eec74292fd1a7d064e2e18701109e1f3c426881d108a1ddc10893b90c5650bc1fe850f01e2079417393c50fe21d4c04a95d30ede06fc086819293cb2d742da8b34933f21e40268eb490f321d4026868b16f23a946ca821113ca27a465e839510f2267a4f4c04d0d163a945bc85c3302a305c2f68e8a93cb3a945bc85c30df638dcac78cbd072a27662e98f52938b170c2d48b46938708a45ce8395244515c62b885e49347003419786dc933b291416f4875804621d44c3c3cb2ea925fe29286d30aba0004206487590ea22ce1eb8d4a90eb5d54011486791021a2c5754857809a215c6e486931d69215e34586991ba120a600684cf261e036a3d7c0c32e1d19ce1a183cb283254c4b0e899c85170a2c2e3460187aa0f4c2cf45df87d20f9c2cf45c7887a20a22cfc54d0aba036a2bec6730db50f761ee83df01b5130e31786d487e7051c4e140a18142036a1c4c34307e60eca183c6810cfe14b4c1541b18db64d2c153418980b65bfa026c02307120134039cebb0d32375a026c18900460e240268073198506260c480230712013418385ef1ad22c5c6b881b11b1906260118389009a0c1c26180230712013418385f30311146e1959478898717bc126cb1f0b4616c459f4189891e1b1c2f781890e0221343b484c30a362cfc5f28207025650bc3d7818b049a0d5228dd4bf2b15130e5b88e311eea30420c4cb4f2b223852026c2890dee00341cc833310ea422426e804d09860624a41977704d9130e026839905121bdcba685df031209b21c4c2890dee003435695c90f7a0fa41f3867f0d02192429684852e8a036a039c2890dee0cec1ca8867071a01cc1c444c19922174c1ca8a08860f366c18383f187e2396c2e18b4e87e316a4bab4307860e0eec7558701109e1f3c42b8b7e862f261c74f43078dee0a2428d8d4a831300b41a2838903120e3205ec521155d01ce0fa942707e213743589803098258fa011c0230d2a1a2c00680bd00e6399418383170b3e5e0a18bc68b0d2a2dd42d885f3182a04ac1cc83551a86092c1e594eb18b50c1e011868b0d2a01cc73286fb128202f45ba85b1060e5e0c1ca8317182a3dd471a85c71ea50c5e37d807300460c1cbc183950d2a1a2c7328b75267221143fd88791c6a1dd474485eb1bdd0c1e011869500e61a2c6c88e6516ea4ce442787cf109a1da42d88699062e0c1c60a431780461a54039868b0bda3a220d8c5b10af901ce011869500e606c464c839510ce348a0d8c317017a17bc03981b100461a544f5839510ce3dd468d431780e6008c34a8af1072a219c580407380461a5418b89a11a4606c403983171342008c34a8b00862f02f40118695062e179c725431780461a5405e83170b62179c5ac431780461a5405e81b10bce18040d880230d2a1a64380884d109e1da43e78b59060f04ac1038355285e0ff40c5824d849a092c17383168363008c0d8869505121bdc69183071ce106c605e802303621a542f38bf883630a2401186950362130c63686f7060e3312261c0230d2a130c2fb900889870a242fb84c28afb04cc38088450ff615f2261c6950986390437b89d88afb15f41aa44c38e0221143fd89e4817b008c34a868b001a02f47518e650b522dd426181ab04126054bc18395133e167e0ba8eca8987008c3458695017a2dd47518e65001a30542618d9104e63b2a261c0230d161a5499c8e89109e1f3c42b83bb25fa350a115d5bf0a62) (ReplayFast.packedGroup 6 0x1ca29ad3450f9e361c74d93a71819133e00686f3113a1ab43de95c907b60f6426785350db5177e606981516d50e36004800d0ee633da039c0731b520e34039869b1c7101ce036860700e6098c03985b90bbd181e036801f0b721a6c1c689ce8c03092421796a68bbf2454b5345c7803e13eeac5813518310e362dd80732c8e098c039800d0ee6591c12489f480e701ccb52436390fe227c3c68c5880e701cc0e4c00d0ee5062610d840082230fd4011c0c5050e5dea004c023001206241b18453001a4d3c2ef824904aa099421e81c907c204442c6859d1355044601185df04ca0034300880d0c8a1b9c004818906c609542e384530dea044427d947b05260a7c1c644fb804600241b1818903920f84229934f09f507260068023001206241b185df04aa09942e385ef03921bd430086e7101a601c0b285e9114e5b5c38e460180460d8ca8481888b8f190cba685c68bbf008c0c483630707114c33141c988a61bd4006877307ce072443786632ff2244cb4d85df0b3e601c0fb871c86c706242f7802303120d8c1c1825f0bee3dba1b1c1890bde0d8c1c1c1890df6175c2fa96650bd227fa1b1c02303120d8c004800d2fe2290c0e497f92b9a59943618033087a1acc2fb8a2d07ce573415c86f50cc617a42c596c30c021c741f483832049180630988772f6913ee2ce8a388313008c30080090312279c00481891486233451486f50e3a1c6c453860706020a144bc84fb001206245218a29120e09245234979823225e41c84a4793fa289a483c0090312241c4f3c3e1146d241e0048189148628a437a871b114e0c0417d8285120e27f416b89e6920f1bd438e8607068617cc48384fa93cf00240c486f50e3a008c4f38af5148628a445380c5050a1c6c17d82a700fa02bc1808a47217200240c48607189d291e00481890dea18b438e49fd933e1a3c8048d2293cf00240c48a4314521bec4a585f313cd06260c482490df6188c513418983121bec00483e10c4627f250eca1d18d527f63a789fc93b3188c4ec4a45ad0a0a9a4feca1d003d279e50e89fc86ef15840d8c83100d9062637d81b10046198c31185d31452002437a88a70e3a1c6c06280d501b20a1418082fb0c260a9c0c4808115ea17b44b882db2172007c452958a8363002400681c90d6606c41f4873709ee1b7407f83788363002401181c90d66197437386e507ce00344f381b10e620ddc522816527da13dc9924a458e621bd438e839102460a540f993250e6d0dde01181b1001a1cc432e86e7029a0ddc3a7c5ed1a5106c600480230cba279c37a871d0dce573433186fb0c46174c514874f2fee2e7c9bf804f00aa50d41c88a45052a0b7c0d84a458012008c32e89e70dce07241f386f5001a0e4414a86dd05b242e4b7d87872f822b6c3498ace93cf1bd438e81c9001a2394bf681f70e6d1d3e00486f50e3a008c0e486b30cba1b9c37295cd07ce5ffc4f38a450e9e003427b8874948b17e40a64a43919a1bd40068a3f87ce2274505ca0b01b528ee48994990e3128e6092958b18d528a601186431452098c32e4a298012008cb6586b90dea0a2451489bf146f179c6944a298df628a43118a2d8492289a514d6470045045608a814a944f3bb400f4a218c8657d420d96c88393003436a81c90dad28761a78a15a83e562a509c98d0d1e4cda1bcc2ad06f20a9a506c0db10d30cd4992438386f60e0c4344a0b89ee28062af86dc93ff158473b8a071ec50f9e1f386b52bb10d8e2fa836293fb27f43478c7693fb31ec3498cba809b4da46a5400993fa1a3c763869b009a008c6eb8289001a5b7400449fd809a3b424fdc32727e127e613282550065002632186f72bea19fc241800893ef174c7e949f59dda330a4f9c0c501b21592004c6f730123b9c00492d2898355d49cf8564809b417c026426787e6099a1eec5c50b5a2d1a1bbc113076502ae1bb94bc809b02ac0268023001a573422983dd023221bca20968b1a950f7602680230156542436f84530cc60034398936b005e21bc1ee89f3071a0a7c14d84c093e70a3c14984c18db6244c26843dd81560134011800d10de114ca8486df0cc6601c2a6855d07ba352a055c04d00460034398802f0032573405584c128820cac12f82d713e6131c36e49f3801a0a9c15683790e560bf2260c0ab037f5bdc6a540ab93e6008c02680ab09825104195825f05be140c0df44c18df6188c260460184c6438a260c9f3009a008c00687310c0257344378d4b09820464b4544c18df6174c38088450ff600bc4fa842f0af2130459f981517c927d6331947b053e196c331947b0dbe6012300c00d07320ccc36e86012cd927ce0268023001a1cc400c95cd10de1bdc32188931d2125f600685b7101a196a484c9130da906fea6f80f7249904767768c9081571144b128b3315ea154c32294412ffe04742fc80aa823b1424b4784e6815702ac9fe924c809b008c363971d009a047448483632cca264c0df8c7f12fa2c944fe8bcb1b7e28040c9497d8d262de460b897d1d490d8eae6800d072a0cec131934f0cba0d8c32283f3303527ae4ef820704162d7a484c3332f9a54422abc20b296d10aeb86831e86ff5bec9d9428b88560b6a0d8c2b905ee0314bcd411d809a008cb8e89092cca17d4ae697ff13d608a44f3802f068e12244fa83951d9227cc0d897c10232))) (q (q (ReplayFast.packedGroup 6 0x1cc3129707001a067ca3c84f70e621564a1995cd0572096401785f309ce1384135419f8fe201cc31297070c9e050c363848f00121bec006819f06961cc4ae689d1003200bc14689e50bf2138431185d3091a0e9c93292cd258a1064335851308f10d2e3f880732e0e00344e88a0d0fe201cc312970709ce0034398802f09c22744ae682b904b209ae0ce8d2884b30d2c1f2819b077106762b9860f033a17920cfc7f100e65c1c0068ffb0f8a067c19989d12b2606e6206821b0b3d067e3f8800d00e61894b838ffb0f8a139c0dc939b0bf6067c2ed87370e3d06e631280730fe2050c37d8623143a5c1c273800d1ff61f142db84cf0c0e17ec30787dd0dbe197432d826b04b20d74223897d09c206e2267d70709ce00347fd87c50b6e0d7c1b0860710fe102420585fb053a09ac0a580d50dc200044fb802f099d139e2a98af508a22ccca3b93fd0c8a139a312c6250be6050c31296f713e918960a1893b0c4a17c44cf89ff8e0221143fd8b6b1c5a303483c8e5e933f050c3458701108a1fec6fb8e630eea38ca49dc8570d16267a43cc33328f118960a18979028624ec37d85d304523c84312887893eb505c6a04317803e3bb418b86519c5a3a6ca458c0c862f1a2c328831692771fc40a1807300121bec199893b13fe1b6c35a86b313ea0f449cd840d000201fc4fb49ff82860024039893b06661fc4006855d0a9a1f144fa8607243610324fac9791439279e698868b1a65270e38088450ff615e470d47f193861fc24f2c00d04c61c922dbc6e7067e0d042db865a92f3263434588c28fe3417c3f849639c6216f45b847f1801201cc4bc896308a61fc49a7822913261bec1d38f1c8fe31fc44b1c14312c5273e36297b701aa181a3f8c07312f25fe4bf895090286273c006951106664e3c36e854d0fe1273ebce974492f325e44d5ce3d0b6a3aaa4bcc1430e0221143fd89631c7a15e42bd8c1d085e04d49a78cc292c73b1c3458eba92bb32a464449278696249a461c8c313c924eebbb839f24c607ac431807f044d218e19982ad055608e418286d68c0f089c43144cf8a9a59d42f2934d0cda07e420543ab875607c40a9c15306c1115622a84450d99050e0398009001a181c0a184cf0f65050e4e18142812f1bec31140418082025a48dc0150d9a0d82458c00d0d021b6c143859e905320a4357951090d70cccb36841103d60fd435882871236600a303c00d0ee606fc0a141b990d60674bda85e4828700343b98c1d028617bc71e8e6d1eea2dfa0a1c607028601cc0048d4b116224ec1f88229067a53a49a289930f9e0ff41dd83b1076622640c6953d0372049413b825329de0a7cbbf86b1273a2574be08b669277181c6cd46ab8a3a1aaa458c00d067a4da4be2880126fa044c3588287192a185a400c33d26d22004709937c90030cf49b494ef0761181e0a18073001200343039777073e498c19981eb0a6a094c13088010bde10f411380c50aba01fc4584801a4c65ddc0f5880112e624ea499c0d5057224961e7925491630fd4155833d0af92006bbb926303d61564c01897307e914d615293691265050e00f80730a6a0034b2382490ee64dac0a18eed1c7a168c5f7414380e614d4b2382492b7610bc006877326d60d440a18e3c8fe3258c6a54535801a1dcc29a47c1aebe3a6a34dc5a9189114d650885348c0f1ab43de83db0d3514d600f853517be14d40398009001a181c35687bd2b920eec0fc869b0f661f041a897431c591f063d687c91aca4e9c71246079c7a14d600f80730012003430387c10d5a1ef4ae483bb03f21a6c3d987f10a6a3bb23f8c5b5180514d629a824b17211f0660e8607801a1dccb5f81350c0e5b04ab847b38f7a57240fc85590e2a249234dc00d06660f64349c59f0db5181e2fa800d0ee638f40068773183a007cb5f81350f661ed4400884f0c0e10bc2bf460780e6154c37d86070e5a53d426b46078aa614242f885eb1bf2174c26640499dba01221eed6fb0f0d01ce039806c813f230412d832b26625cc416f407387ba1a4c04f8073001a22c4bfc82632b9a0fcc13b8d4087bb1a4c04f807311624d3c21787c1062f1c0442287fb0af238ca04fc06d003e027c2fb8073062e1a4c1ee431780e61a4c3f88c12813f01b4039869b0d263b0c3038073013e17cc349869912f20c5c7b98e2a92f31a4c34c8f7319610c5e7b985b90d261a64ac68c0a813f181c04f8316907720ec16f8915814a5fda04fc8b10bf20cac12f809f2f350c5e30380731ee60c5a303c06d00e61a4c30387c18b7238ca303c01f0f8217cc48a86930c0d245634980732afe562a3e0c6930f8201ccb7b83171c661c04776884504921fec483d5230cc51f0603680730d261f042dc8d1691631a4c34c80731d5d1f0603987c118d61a4c77687010492211433187fb085e15e4303c0731c650c5e3498699181638ac18b948b196101ce03680730bde181a44ec1f31161181e44e98290c0e1a6c48a86070d363a9c3038979113a01cc32194a70d36241cb7b87011832365c6fe884d04162074a5b49798c0e01cc34d89072dee3b4437983d12da64e6c38d81f30bd222c2226c00d269e49cc8ee844d067e0fca48ac5ad0b7e395a483c6070d36351a44ec6070d321a6c75b483d907a41cc82384a720a921debd2903709464b0a3c6c00d1415181e00687731422) (ReplayFast.packedGroup 6 0x3a1a0f0c031039204720cac1950bea04720e2c6950bbd065600f8073023a06540e2869526d61f020e4c5e91d1907160ca803113b9065608e80730392065434a8031038a1bcc00682d306e634ea0cac1c50de606520e4c45312be5a9a0cac031038a14cc006838d0329047600f8073023a15440f081fb062a07243478c010b6a2f720fdc1e103f60e6c3478c12873700c427d8be083c301cc08e855103c20c540e4868f13190c5603985510062589405241e180e604742a881fb03921a3c0f041fb80e604742a8962503f5047600f811d062a179c5fb4315823a179c70d94911c910786ac68e32823b007c18a811d0852389208ec31504de047476e81e117be1a3c0398eed049238cc6ee8c3f2d4e02542628ee4862b58ac137958d03c21a3c38088450ff6304c77686010af10786135826e839300c499b81c8838b28446618c1d1c7a52447364189b042103208ec11d076a062208ec073038a062400681e1023a0e6c26741e180e607142a581890ab60fdc16080310012003408e87c507360c9c206814d10ce087431b863f089e05b438f82e1060a0c048cb89fd22b643e489c9143062a1a3c0f04315a28e456c87c913922860c541b5890c8737152c2ad87c50736182cc11844e838b06240e283b5a882140cab741c5876a17d40e243b5876a062408e86950062003469d8eb30de60dca1dac1c50bea00c475b868b023a3b0c0c48031001a1bcc1c6cd4706e727cc1e896d30a3e148caba840c86ab0824315426b8d2a07d20e2c031014a071434a868f031214cc08e81f5194e32c4379826a862f148c292904084d74e0c2fe96d318d107d655f958a838b00c405281f4831306242f78073038a56c40c4826b0d2a0b6e2f48e7e838b062403981c504d61a543e082d38d2a1c044268e9b1b0e30346f8881d0416024a135c0310a6627740cac0310e0221346cb8ea7183220744f7418980e606242a895b104d506260c4803100e6002437d800d05a660a4a20917f04be140c36f8195063a534c16d844f114e07e438c42dba9a61b7c01895750a461c62169c26b04de1a5439a426f83ea00c4810426b806202940fdc1f50d2a19443a241f5806207262e38e38838b114ca204189831201cc00486fb023a095c12f94410a06131c0ca831d2fc1065616c933122110626c14811c82871494360411d80623b4434a8eba814b4cdc34a88c2806300c42fb8031028602947b984ce814b07245088031828601cca218143268201cc2a6855d0ab200c40c48143023a0cac12d80a511820b7c4f28195038a274464097b0838b34fc3458d44832b25e4006819504ee169409283e50bda1c0442287fb038a38c43458e36838b00a47274031828601cc018854d0d5e299a018c009028607d44e581c904d60fb40c49191023a01cc006832b0a36096c05288c130060a2c16f8c79057e01fc1b2802d0062036c09281c51496119c04b86fb02d6174c38081fb099a21142fe846b0ff6165c2bd8e1484d707d40a181c90df604740c485f3001a01cc12d88c104ee0ad40928015012e12042e98701099a211421787fb0b0238f20cad01124aa065405a80da83eb06240a181f50656096c16f88c118f2480c1b241f582860cac0c4825b05be480c13b4189828601cc00486fb03ea0c5c0c441f5865660a412f94412d2e09bc99889cb098e0a9a0c4c14306561b740a1811d014a01cc28d832b001a14cc2a681f5306a09ac4bc82d303125edc3808401109a07f440e862b13cd062600685730f8a0622169c8b5079a517c20083b510160b6a135c143039200340fa80730a9a0474414821b08020f346a541f5823a17b40fa826a84df442499882d683eb050c0e481f500e6146c4d541f583ea07246a541f580e615340a1811d03ea0cac00486fb001a036c3588287056622c47d9910909020edc0cb825c83eb050c0e48073023a02941b981f503f207ac2f6831f04de09241c6888505a6254c0928355003d0e3600686e90dce0d24240842d0d42131c262829113e109be1b983bb02860cac37d8009221209bc0e48701108a210c3fd87b706de0e346728ce90eea337a1b9c11d032a01cc0a1851b039219942a680a5065600241d985e30dd21b9c24086a104de17b42718611085a10bc26384c506e60b7c14897f520710dce0e681fb02aa1c0442288430ff61edc1b9857919c1029605289e0823b050c039811d062f030c063855d1345067e26a84d70902119a08ec11d0286510c039411d828601cc0cf854d13965c1c08e419f8012050c00680731ee6067c3b994430346146c18b88c30d1625743b78e530c52524471141a38656068c460460792e20a9a18bc14300e63dcc0cf800d0ee6146c18b419f828601cc0cf94430239068e998825b1489047603981430a361bec3118d4b02860cac08e833d04b626741b2411d80e6050c28d82290df60cac00483a7029a5a1c124811d1326068c88d428ba0ee0a9a0cfc51b06560034c1a89cb138a514c1cf819f10521ac4145825121360f34200897f03da0ecc18f86e90bca17ea128c01b04a260ca145c28b1879066e01780190f9a178c159819b01b515ce006832f0e6e1b5a0cfc00d139e60d20a1c19f0fe201cc006814308a61cc4434970713a2535406d82591285050e0a1819f099f17a413544198a9a1acc36d434badca472490d875484d75acc73f419f8fe2)) (q (ReplayFast.packedGroup 6 0x7a41d6420d8bee0d8a100c031114213d20c3c15b0a82061c100820d042913d60188ac309ea2eb22adc4590cc515362f48b56862b2f1c4028ac318262fb423883148a6b2ef41088c048a2f08445db4267ab5e5fe412b866308ba099a27ac0d10a81066e013819a87bf0f7c48544f187a2234a271c0df104112e639487728897191422543a9810e25d217fc3a905fd10a601d8918882f5bac30f439b81d229f219dc33b11950ca6075861c863b004c3ad42dd81aa2bba169c4a314d9077e0768900800f077c003413f811a04fa15fd5af10e50aeeb75882a850f1bec1d3839a82434b04964849125a904761cf864304c65cac939805929410446a36816b06820d82051c0311c4a338c0518b3881a735f4b5d8d64814708442a0407380622f440ab8bde802b00542fc8073057600540e089550be20b4a028c0a326550056039825b038209dc9b4833d00261bec15d805110ca034c08e8015024212040098865067a1bccbb286830cfa108414381110d6e138c2e9855b01b50486b8e8051857601cc12d81c104ee0cf4c1480d3057e0cac16f805112e229440a58121054d0afe069807304b60aec0e0827712aa0cf400980310a9a0afc12342d38df6188c2e98572857f1bccc148b8709e25b6c22780db065201fc15381210296016402884d109ae041c48786350e31048608b94610241034e06982bb80e6096c0e0827712aa00c40a285ef048d0a0e982931b092e41c2137c2df05ba0c7415f41c1928600c451b856e824319d4268411185060a64137801481a71bec018894b0baa3da205bc6b7113d01ce03988e9016e034c1cf879306665ddcb3681eb035e14d4088833d03824df44b981210bde071611380fb020615f41554111acda0ccc4358110835f1ab4ae483d90a3e1b6a069c0b701a607140d780130be21c540188e3d1d7609340ab8e0084d710dc21a8d0c838b17bc06941af81a602dc6a586ad0de6572435489a90f660c1a069c0b701a606bcb7b82d2835f199401886fb012e352c35686f30f7a572447686a9038a06bc34083eb0c1a174c1839285253a1204c01932d09ea4f8c27084b90f164c8498187e3082e145a069c03101a602dc1358d4a856b5f4c152426b8062034c2f488ec81a75bdc12340b7816e3b4406980b7056a09ac81086fb0ba6351cb7b8572856b072405bc0b70576352c2f782b4857702dc15d86fb2cca175c6a596f7067a165c6f982490851165e4c982291e410ad6bc0854c816f02dc069c39f0f261bec15a82bb0bae01b4b278f52816f0aec05b85970de601b42d185e700621bf46bb80d3189d168e2d6978a8b2f5994b7b86fb0bae15ce1148c8b1e4102de37982bb016e15ca069c84f0f9e212c399831123565c5a05bc031185a34a46818311016e034a2b9c06d2c9e250c2b9457b87e6185c1b345739a7634647ca8d34857723a415d45678dee0e541448846899f48148be9247108241ba1dbc6230acd0aee26783b70ae5071644c82bd0576192c0e24573806217cc2b7c6fb0c4613ee2e98f68899f0edc27d8973099d159e2e992da89f70edc27d84ce87c70f941f1856689f70b4c27d854c8adb25b49b4454d9c7a2dfc60e8f751cd913ee19e80130de62e1cb6d84f102da113c06d807f302600c437f884510461fec78484fb0ca64cfc217824909ae09dc2ce81250af6152e707815b167113ee42b89fe89e30f948608a8a89c71f9426844cf876e131e0188bad1a32253c57f43b78bee0eda214c8c71d750ede1b1839f073700c47ab40cf873e1ba42b7856d019d0d8e2f782d38062091e1148c8b1e45064e12f8327055904761418246814b0e7c12d892f064e528403e82ac8063064c34a803105b600c40c986951a7638b439a8b6b1d3616d43808363108a1fec2bd8125025a09dc606825b2ded00c6018811d05a6029400f839b30525bdc1dacd210b5234d21cdc6431dda092432e42d3806201ce13196468063064c347811d006202942f68e86806301cc01881930d1e047400682630b6e0b4c57a91dd14261c044268ea116e637dc6c7881d2a0104761cd85f30239071637981c4873717cc2f7826303261a3cb238b731c66304c7ba8e62871b3afc3458eca86e70e7c7a941938062064c2f68e8c86c7564400f42d585aa54da18ac15b0b350b4e229934e856b0e7c1694193856a00c413583630062277418a8ea70e0221343b488450eee01cc24780310412367c6cb94e503250d8e0188ed1023a00c40f38d46862b00c45bd42d38de62e1c1b142b580623062137c48109a5047600f80a50bde0472123c2b5048d047608e826f0d1e38cc347959116e509ae2f38e8c838b1ae433f411d942a04740e28ab70b622f520e2c5a30b7a2ae208ec14d142a0714c1480732c4a078405980a5023a07ec09a85bd1dbe5afcab88ef309e22ca20fdc5e71c35078613289c0838b09bc135826f0d2a215a052c01f014a078434781fb038a01cc9b580a4838b07140f086950f8107160e281e0814b029400f41f587a22a2a052c1e10d1e02947198c1329163a82052c0a5012e190c039800d1dda562c3809345049232e4422884d0f9e5a9c4e08cab0de61fec40e842f088e5ecc2bc89c30dd638945ef85e10ea63592052c1e10d2a00c405281f483c3007c01889dd268a1ed40cacc1910262dea08ec1950bde04720cac195023a078434781fb8bd2) (q (ReplayFast.packedGroup 6 0xcfc1b3814726d226a428781b10b12106c22483768363002c3148de9023a598c2fa856107e9002e08e800b0b6a175c2fa826104a65ddc931937303d64fa411380bf0a1e06c408e800b2eee498c0f58227017e033c2da85d70bea4dcc9f483330b1a0d6c0e2848b094201b22dac5e1001704742db86290016598c131853f128216d4837806d288a1a122dbc6290e1a598c131870d0b6d06c620d81b08c53175c005c6fb07ee002a2dac06d0c5216d2287c6cd0a1d18a6b3296608b1b43ac2c6443b887601b2312c6250cd219ac9654625a4c2199c93542af855e40343339018871f3c0c1c78eb08c3f37b47018e3f29463ab2300d3f512050c0e2a8806c823b047418186012eee0e7c30ed40106cd1806181811d073e19c22e3d24720de05dc8f44465a6064bec25a904a87430e8449a43f5aa1e01b219dc05908c90c0e08e8303053e520ca814303873e171c12d8601023a498c199897305560c0c19d86db036219e4ab1433b83d6040c113854f09e2036c1fa80270675180608e85d507421786acf962310c5177e31e94388b8f5ddc08e44db9336136a157c669055d168696491bd25c2501496f415d892e49e208ec39f0b4205742ea92db006204722dbd06d25b516d6981906f2bc612a484c93268b4700bc00e814a8b3352841b34581818a03541134021a49e46e496c90c7258a4b4401092be8afb004c19e88928ae7192434095e7085915be1558e210811154641e87de8a9b10444a384088a97495cb004541aab602040a383668a2321dc288453f8bea1582288d03d25aa1274964450f87e60d8227ad3f32ac6136223ad487089b285c38e443b88764afa1a5cc73028619020bac0d9280d034e0fc877101b20fd2005c0d300160d2a052c2fb0d7d002e1cf800b153a05d40058e6b16fa33e4088975c8017002c1d080a5275a4d5c08891b916fe33ec0ad8e6c814b172cb8980a5061910ee81c849725890d2e069834b2b1216745cd434b81a610ec1cf811d06964b6a08ecdd51d9e41b4348844d023a3b121a5c56b069505d60ba8ed286973b4c1a58d4888770e8438783a10e121b8c0ae83978b0e0d82194c87702410afeafd8589057d05760ae83a12e4105761d0870f074257cc2e4815d061b25cc6a540d39b32034c2ce83a326ae366a069c30d0652322c11480d30b960e5a069c3291916034c5dd43978746488a069cb111aca04b406988030ed6061466a83972be6366a194cb11061a365c5dd97691b1e17c46ad89451b0e0ca42f78d64865304b418fc6891cb10c365dd830d128a2c446ab8d971b0e1a5c2f78d65086e04b47bb8580862b1bbcb91430d861a25146c3430d9aae365c34b8246860f5724356830685ff143c19442d19992332c66685dd198d0a1e219806c841b14ec4f6809323961b4428882e903b24f720a9d4cb02a50806371909b05fe1c6a0c3c0c71fa900a60c380290a9a58ea0c3c0290b8616f42d88e550bde383a0accabd0b522ae208dc20918610346103853481534d9418f40a395662e84583407395fe5cdc68c4047958a264459d4029841a0a1c0148ce315ee339c7ba8ba7008e098c0188073199d011e0148ce7041a338c57b8f75174e4ce4422803119ea54542fc8cdc805300a410680310ade179c7244029850e00c4014820d008e028c2b785e716ad028e01886fb02b6028c2ea8540814700c437e88450ff641e413180a30afa2eb2051c48f006215ca039c01304ee275c092813d2e22197a023c2631aca346413b812503f6028a014c031050e005437e8845104608340148047015201cc0688b2116e62dac21b82d081a31bec2ea80310152056c2a040a98062397c99e82492e8e3482039c2870052083401886fd108a208c02387fb00e62dac99e8aff049215f2039c031050e1bf41068845104600a402387fb20f2123c2b98c0d040201cc2f88c8a808f00c47168b391aca383c32a82491a325e0413b8bdf024a40c2014c28704b6083401886fd108a1fec02380a9005236bc72f84370b0203446904029841a011c05480310dfa21143fd802916424e045b54029841a0a1c00a804701521bec2ea80310dfa210c42287fb20f2056c014831481531bec2ea80311672152c2a04047841a0a1c00a825b00621bf42d1884d103a1da44258733108a208c2478047030e02a47318b491482397c7349515061a421c6f0843b0be2395469082111f9a09dc31581250a1e14fc0c2818b02b20852054c20d050e005412d80310dfa168c02388450ff602a45b5951516522bfc2f882772e962d82054c20d050e005412d80310dfa168c0238843100a21143fd907902b616642fe84750052303403984f503fa322c2a886408053096c01880290152046c8f444758df6174c2f880298ff600c4014812504ee34eca8a8d10830f00c437d851b09f5011e24780310dfa21343b4884b0e6620b4422882304b638b45118b391c1e38cc68c8277024a028c28d8e39061a421c9458047030e11d4353866e8b4721143fd8d65162235b483c8bbb0bda35da1d6d5af0cba1b9c1d6411b82d605b4a9e9487023600b406a86768b2f167c36e457da1ca09da2b9c15b0afa15cc51e91e88ae7056c2b9834f0afa47a40b6953d28da07a41b2829f099d15f637d898a8ae704448de4541a3d205b4a3689bd03d245f4837817d248d0eb6b92872486c705b4a9e946d0186) (ReplayFast.packedGroup 6 0x540d7c70b035d013600a83ed005208a402685df009608bc07e94a105261c3c71483f921ce335a0d7ce291411013600a804c833f061c2e8416f82de2d6a0c3c0151a960cf4be28801028203542f480a4822b0454685414382ea3a5434b8d3e809b51b4114804c8243177caef80fd018a0b6208bc96102d504566a28d3f0d1a0482088c02f02d6175c4f840cf81aa030c19c40a5834a11a2050d53d27b60eca02ec9eb161d013645b8b04802b01340ff80150be601340f38a37002b1e4c026800b2e260e7c00a825304c2017437981110142143c48d86230ba60c34431856f06420cc405292db26e600c445b8b7c81430e7c02e86e306c20134379879300165c4c06785f72006174c08b9533022a0f641ed80a0822f0cccb3684190f890456026971300ba0e7c06785f70ba6188c08886e306c21bcc00a82630396104414e88b725b600c41c640cf805e0e7c026805d0dc60d84379801504c21e4c005830d0296218c22281430bea135c06784d2814b1f1406d80a5081607b438f405d809a0e7c00a825304c2098c3c9800b2e2621fc1ec83db00ba00cc287891b0d9a174c1868361022a045c9c881870a8e135424186750f8a0cc41554187a8c2067c269859f019f1484260405d819e0e7c026801504b6094c0d8805d0e9d033e026839f0f2621fc1ed83d9002a002cb89830d019e174c0c384430a8e135a0c3c39f002a098401780cf02960d84373811100160134b8985d30f26096c12981b100ba0c340c0862310fe0eac131848f069e02cc1af858d08221f141ad81af030d0d6e2e9835b0add0e365a68b65167a2dbc5bb8b2b0a6e2e021afc8d7099e02440188ac686b712040cf867d0a4a1302067c39f001601343c98015061a21fc1ed83d9019e11141ad83610bea17a4373838d06be1634309871910c61afa1afc331113e11fc1af438d89020d7e268972908590d6e005844506b610942c384d2861b01fc14e858d0f8a1022121d6df11320aaa0e2c35f071901f6204828f070d013603e85f3009a01f42f7825b061901f61cf807d2f8a352a069c5e91a5d01f603e80d30012051eb118ed281a7034c1cf807d2c4605141db40a18886151c266842308fe028428440d39a9601f41e5801504b6094c1cf83a1051e051a03ec39f00fa540c0e5839f00fa59b4a8181eb066600543c9835b04c2094c00580d30dc21b9421e811481a7089c2c081c500fe22ea03ec01504b601f4b7b80d300f902de05b8dfe80fb005413082430296044c03e835b04b60e7c9be854c848701f43c9801506b6096c1cf80cf079a161ca9485e90df2090c2a643cd82821e4c00a8253073e15ec2c3800b0902111406785f509a6133414989f30ae5051e20792550b020ae203ec01504b601f4b7b807d01a717b4697407d802a0cc414e879304c6096c1cf800b00fa185c4b081170226034c0a39011080a0f3429384830a5a179474a845516b605d681e922702ee46f20a3c0d300fa0e7c0a3959f02ea12320a3c01501a61e4c03e86170226045c1cf826304a609842878331053a002c2e98d2f028e108ca4c85e4828f120c2f58565033d034e00a879300fa0e7c131825304c2143c14e800b01a6134c26a850108cd034e00a879300fa094c1cf82610a1e096c0a38fcf2dea25cc0694147802a094c1cf82610f2601f4287825b12e6051a22ace8b0d123a120a3c39f002a094c130879300fa143c2e9959f0c2e096c1318961051e05d49a88147051e18946a2435f8d1e1a5475a407d802a0a743c9835b04c2002c017814b019e11141af952900fa134a1afc01504c2050e0178587029501f624084272f2d00561cf836706be1b8c3c98015001601fc03e804d113e10440e5858c80fb0e7c9b4874f00f902de71d8ec5063e3ae203ec39f06be0cfc19083670dc61b9c3c980151daa002c03e807f0dd2528422a804d10fe0f6c44f847f0bd210b42958528809b0e7c0264015873e19c41cf82ad073e0d7c37187090f26005446b804c802b0cc4190839f06be1b8c23b87930016168400a889f016e120cb4f4015873e11dc19085a126d204440a185d3116e00545814143873e11dc19085a106be0cfc1a08793001615ec22a848109a2050cb4f45298a521c622efd55b0102012c1b342d992460b622dbd481106116d657c8209175116861af82a9067e0a322c6d373082105d60ba93732ed504367d3906b1f0e3f647b59065000f043400344b7a486127491e44ad997e05f460444ab90625234232c4ad08ca12dc25584b12091152eaf192572c72152a277d2b3240a4a74978917d1746437a08ec11d1f8d13ae27584ef22bd12b6232858d095a1294835458da09e12cc97f4541a0de47a492390df240a05dca4d4373a9061872005c00b0be6002c1b984db8bee17421b9cb9b001617dc1b944a7a1262ecc858437392960dca232c46509b6129c254906e89b7419c257932680170e7c0054449b07a3f1a121c449048655ec4928a5e88930cf4b45893314bd0fd697887e9106506263e28188823b479425491d0801704740058541066203ec20843a1a8320f2c1bbc119070d0c7626d9628857b598c96d400b823a17bc00541b185720af406280d501b20c720a3c5a124d1002e08e800b06ce162c005811d028e17d49b489a9036237a4b31806d2bc6564cb7d85210bbe19b20d8c3a10bad051e08e800b06be))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc63542bb8be608f213bc013003d09c62f48c4c84cf235410e82230806198495692e2847b08f4131c01300620986a0e801e847b08f41c182610bd239dc2df8db284c308f41c185e71b6616b4724423d8bd22fdc009823d003d096e00f8bd110262ca2129cbf7047b562c117c12b16ad08065fe8ca51cf620445ad41e79a4a342c2388d44814302c4bce80a0839f1bf442287fb02ae2f4c6f195a31659071e37a83e902ca0e420d1c23d0c99014e02982d4833f27b4acc91ca82b30f64c1141459a6e344c69e85dd1a3504f65e68bd923960efc4f6411782b2170c08b41379a1a346c68a85b50125048657d8d0f1756259469541178b622fa208ac69b15b216c462340a191463b7436c406b820a158a011d70709cd005672a85b116c1004e01180a1067a159c0909713002a17b4050802302421bcc19e81150026005443286eb027a051408b82710aea10940359527305217e42f985d3026e1dcc0cf41378fca134a035d7810141005600a8117022a08042f3946d00d5045601181210de60284be286010402028413b826104a6004c011857d0c920dca050c023062a096a02cc5cb2b89008e02c976d0045016601183a32be60482011c11704b6008c7698395135e2372011c0a100460164011825b024202842f585f50bf20cf408a833d00265f1413b8253053607fc4e888748143045c05085ed1d1d028600a811704b6028401185f1067a549c300806a8143071c08b81a3002a096c19e85d30c46028409b41cba746568a0e3c5f500450286050806b84522df47358cf9191601aa0d1c5f1004504de00a8229022e5f1413b829f05361804be08adf158e2c545c08b650416079a04fc5d705790166a21809e80470164011833d2a4e4da4be28137038e4df209bc13700b2008c19e95270ad904de2f48023067a01649b482532a4e08bcbe2402380b2068c011881704b502960528136833f117c0368e290b9e15840cf41a3ae26096a08acaa9045d02de8098ff11dbd01661d1811700b2068c092835d028a0cec08a8263039617b40e78623016d098e1d696f6816f02dc74941cf8656073a12dc1171a91068e02c85ed022e0e8c0e5825b0345072e02c85ed00b20454b7b8366834709dc69641158be60162089d0f713a501661d18117002a044c0d181cb024a0ddc1cf8229067601642f486230ba60e34131831e80b30d6412d83950242095c8bf8267269e3db437286df0c8a0164a5e89b512d20aec08a83e50b4a18342f28bdb0e310cee08b83a31a91080608b8e8e8397044c0d1825b072a04841d18117002a09dc1b286e7067e0d048bf816b0402179c0e585e90675068e1ca81a284030e8c089825b04ee045c69641cb8402072a1cbcedf1ee205cc845431f863e3672089c397072a0e8c08b836116fa045c1d180151d1e179c31185d30452098c089439f822e0e8c2f38e8e872f045c1d19752822708a40894377822e0e8c747437384ee249c30b4367822e0e8c6964361ac16228c39680b101660a9c062801b0519073e0e782de84c7098c790435fa6864f2c38d4113822630ca1add0b9185d0c7e6c58d5f1b26357418f8d6682272efc6ae811311f90cee114862307860e3219cd3f50899069e0d381f103e61c7203bc07722323f840b99186865342c48618f83217a424cb2990ca84e31084138430d80120eda16cc37707650afe10882be822f045c0048f57002a0e5401442bf840e2e3a131c211040e301a117d68b03fe297a089cb1502262efa0ffc0d505722212033c21100cd079e1888f1a83970a8466041c5838a060c0bc8fb8838b3f940bd918a836306cc40a4121804600541d18120835f12b42248fa6833f187c05292fa830f558c84c86d482a7556c14e8a008047008c2f980231a960cf4a9396f682970364b3441438eae12d4b1090588283050c24f814125fe126497c4143a07e1f6c97d849b25e90506252849326290456a5582d6814b02947178433086e37d2052c435086e377a011c023014a4d6408a4117802a00a208ac0150241034e14e84d6819f071476040a5814a034c12d8261019e0cf44b540cf960a034c12d801504c6045c06741138412081c6c040d3802a0d9c9b4946d160a033e11489931a4a01ac66840a5802a02942f4870f00523a5a052c397067a034a026c69513b9008e00a80230bbe577c1b980c300f60134052859904c6033c387806d02a62ebc69f8d511296180c0a1404d8046177c061801500f60134067859904c603fc06385d5062a1c2437183610b461e5c2458114819f0cf4be2896908d1013600a804d0b920482011c0230e1e01340118d4b067a5f149b482612a4e17240a5811326f9008e6a5833d2f8a4da41308263002a008c052814b0b460cec089846901ae12144a5843a814b17bc02640238baa352c19e936904a6549c00a80a510020c8c15580231ed902960368d4b009a5f142c480a50c720ca2052d7c50282004c9b4825307e60cf4a938015084a17a437c867b014a033c15541438d32560468e412180523b4a088c0291aa1013602680131375013600a804d2a4e1b8c08881af0ba20446026952704b61ba419e86e302420cfcad6801504520fcc0a185e90e1604420a1c04d2a4e096c374833d0dc60484c168b05057e549c19e8015068205ac68582290bd2050a026c187009a0cf42b6404d830e067c02683610dc6) (ReplayFast.packedGroup 6 0x117c1359302826f03ec2fb8121048e380208bc117024317cc07d41178456094a08ac333046a06e207dc031002609842fa8031009b4664024c013009a0124004801f250e17a41178bf6816b0024b58404d803e0124004941c809300a404b8049002600c400f928705b62baa024c0b5027a0124090859d02c6593c036804d064e056437983d103ea5bac38d840d2436147c11380fb136a19e426a404d82c60ed4090404982c602d4090813d03fa01340908163026e1674b27806d009206542e185a9022a045c0cb8b2683fb056419986ad0f7a0f441ed89a90db6593c2cf806c827b1bec0b180b5024204f4193835d076a0f44206921b0b024dcc35f91050bd2188a09ec0310242025c09e85c30b52004c1ac413d827a04840b181958df641f4138885a827b04840b1813780262ba2090c0310026048438188450f5a096a090c277016a0d4c0908361027a0c9ca1d86f30f5a1bf40ca884b109a1ccc40e82751a8d04860098703108a1eb412d813d0bba02d41a982a504ee0c9c0b187ad0dfa213440e8195026e17a4090419587a210340ca81fd04cd04f60b18315027a2f3cc0a8b60827b02d41a9828b06c20c540b18b610e062114a8a8703109a20744258733302a301409e85e917e10d864cd8772862b0a2c05a801302c624f43b983148517058c145958b16c204ac60142a5816a0a941a9428b86a6058c009828b06bb02d4152cc6505490d4e018827706a60d841ae933d2b22092c56843618bba0d7699e824b06ba605456985e915ad0d765c585e917190d4e13b8163267a092c5c7981515b10c56009828b8e8a32b2100c2e927a102d60b180b5002617a410042678ad2024a131c0131985094e6578c910bba320a05ac0310169093612580952169058e0b18399039f00247ab41c9a0fa30aa0dfc3332111058e0188162832f092c04a90ba82c717bc0b18013283a1d120b1c1630392058c0cb8013008e4a1c64685bd15e1065e009801f0bce094a05ac0970026093437e88450f5a02d40e7819682c700c4199835302c6266cbdf851b139660d4aef855f0a9e1ac406d81bf079e0a2a0b1c35302c61ab419985e728f2025c009978d0dfa21143d6826704c506fe11a83150819058e19980132d3a06fc2f7816286a70ccc1a98c3d2f7e146c998973086a70ccca3c8013012e01b41a985c50b5a0d665728ad5168a59fc5a343538df60ccc00983610bde05342ea8372837f1b6c2af854f09e21c7c31b840c832f22bc1a98c9082c7025c0a688af032e117c8999165037e092c0b18c82838f0d1c0e3433fa0fe4eea180c2f50d550bbe1fb89ea85af0ebca0c42d58356260a15ec0e90fed0a9661e93310666181cbdf426784ce2b845ca8813184d099e6da8ca4816b02d4718426396e230444098cb6848f3aac2ee8e3c802b5b8c00a422ba0fa315461c85dd188506fe5708c390726310a0cbce3116e230444b186fd108a1fec83c8e6082c710d403640b59822049c65b4097ac8e01ce1238097016a01cc0b1822b2d8a065c39840b5812e17dc331809704c601cc0df822b04ce02d4b81891504dd02d637a83e12d8602d44534267812e5ff4131c1bf012e5bdc123cd290bda025a115d71d012d06fe2f9809681e705cc8c64097812e00c412385ef04c5025eb23809701e601cc1cc81bf064e510427f82ef04ae0d6411e82d4837f01cc16b8073073259b41b2832105fa025c03983992a1a06fa04bc0f3070608ac13380968457591c0798073002600c415e902704560c0419982a486031afc1809531098d0af60798073002600c41cc82a5064e0cfa152c399057a0ab4b4282a484cf03cc1c1963b01e60e0c133832704ce01cc1b3835d204e08ac2f382fb0d7e19cc69443678666099a16bc3cb1165099e079826700e60af61cc875f0559099e039836704ce0b5c1cc82bd0812198432397b886e74acc92d917d21be0b2445243678062004c03980f3054b0e64152804911320d9a0ffc45d006503ce07996650bde07fa133c2df07961024133840c83ff16ec079c0f300e61bdc14481fe8677127412741ff94425a9a079c0f300e60cec079803103fe0c2437e884b0e663804036911d1da10d9e0a6929d24b6437c8be82c711490cee1eb86f5204e0bec19986ba85fb1bd445341ff866603ce03980f30676420a079c0f30bee07fa16ac2fd0cba095cbdc874a83ff01cc0ff82df12e20b5c1b382fd05a90d9e1e58365873210220ffc07306760d741eb86f5081e0d942c081ff114d0d96adf83d7081e07b481386f50c6e1b7445383050e9623ba1aec07306760cfe16c8d4a81e701cc19f80f305ae0b7c1cc8359081e577c0e182a328320bf21acc3d307960912079c0f300e60cfcb7b833b1166102219fc0f300e61bec2e7833f05ae0b7c4b8839906b2158463282a305fa0f2c20788d50cc2206c2508dd686b35f644b3834187965ee219fc0730676131c16cc343079654c444c82d8867b5e3ca1a838686770e6403942d587320a8a0ffc8e52f3503ce33185f300e60b5403985e72e064dfc6948343283207fc079431fa58a4b4481c849d1b710c5610e88ac85ab0e6415ec2df11aa104215dc3d70dea21fa11ec457088e1caa039c2bb1a5208f4039802905763a4419394d1039a581215dc5ed047901ce03982bb047a5bdc69440738bd200c400982bb047a5bdc37f88450f5a)) (q (ReplayFast.packedGroup 6 0x3ecc24186c08007588c1cc89d9000600ec2fb8399004100eeb118399039e3542010d41924e226da00ec0491a59000e1cc82ab06ca0f2c1ea83d30036588c247839907ee0da414092a50042188c2e992a1207246e400e814d035600ec0019222807703a424794c5008a087c8fd90c701b6021c0ed80370a16085417482e325ba426c948401da0724a8407491b9003a060405c81e300f24b643a087710a4614c43d486c9063100862fb839900420d941c28281132a0ab402b899704b900861b2802107964a94b118399263a073c5c2402186ca0e141c083d500360e642fb9373044e36b408182ad1fa613442c18445034500768dc903906d206048a987d102164f5a00dc39905760e6407683d500360a2401d80210662020400c801d02d260ecbfd402187320084208403b81da0e6400d86f700860084a95807b05120f541e996230076201c025983b014215ac1a58641106e1a1a050c53128b9012e1cc801b004254ac14480ed07aa05a400c8961117100ee1cc84dc8043006c14480ed00860e6411184052ef5006e07683cb07aa010cb11839906d20084a95803b2bbe02841998331053a250404092272192006c00c804b271605a48ab97d529ba46f2050c399082100ee01d83cb07aa0e641b482ab0666201c4a0850b24d20aa481e922700c65584073929301124f24175940d27f607540e991bd023247f201dc39900760a5c208403b87960e64952861b08220fdc199828f1282489c81e91bd02ea494c073803b03aa0862010c0ed00860e6411184052ef6010cb11839901f603d418e804301da0f541e9822301b60e64b118221080a03ec07a854f07964a941c28381240217bc2f88631146a252c22f80a1004103ee31d804281db0e6420580430732087407686f705123f04bc7816881db010c07683992c460d9419980f5991e17bc4a540ed8086588c2b540e3858e3182021d6230732175cb3180e3035603b41ea83cb0086323c33286f7051200b407a80fb2bbe04f4a3783470eb23f8a07dc399244603ec93290390822039c19397d1100e4a4428588fa81f707540e991b9023247ea07ac39924ca0f2c1e983f706d2101495082e504fa50343d380f52bbe520c9f740f5a4ca4a841729039054603a418982c12abe47fc927404387aa0f4c0d5839907ee0ccca8190032542036c02190392bbe520c86392512f7e37ec07d82e32521010e28592a10d8e0f2c1fb80e901ea4a4407d82c10bee17e418d845f039a54143d292bf218e4b343a3804281f70f2c9e540f581d2017c0d583690112214c17189e324ca1e943d192a50e8e1f848dc84e303b6431c0e191fa81db0e6407d966d191d038eb1196630bae0e641fb836901ea577c86380e307a60f541e591272446038410086650dee0a240169265026e0b0419392a105ca03b209bc39907ee0da415b929104fe50343d389d525420a7492892db058e002409b42018bae598c8939503191d038e1cc96630bae577c86380fb191e1b1c19992a101c6080207ad6232cc6175c1cc903901ea323c3638333254203a410083d52a06175cb319373044e122c081831f0bd20534457915284034a841fb8369256e103c173858126e63f3c18c92d90f461efc1e386c525b903d61cc86f70512268401680fb01ea4a44167938a81eb03ec1ea83990512499481c83f706d24f24a0693e10f4e1ce407a92231b7a454c9ec882513e103d63aa822701ea4a844ea90c681f70e6414492650dee00b44d0866507ee0da495b8fc101f642fc08c83272fa21e3c8fd87c3252107f68a8914b092245320fad31d16b5000ea128003078106b60d691f7035a428488741bf864e13fca75897704a20d020ddc4fd2f26118a0dcc6f5119a28fa0d4c5ef057617ccb118af3029a17c46308c1f1c0a025476f819f8e5a228cb0582ac816302c456f407da8320f2c08c807c81632cac0a68af3016211f456341978dee5b74144864323cd01ee14486f7066606fc26e977b005a01ec13641958dee56ec1448a2082c72bcc0a68ecc8287050c99441599036511432d4145983604d471d413da7b206a209bcc5315be08245c9412184e63a5c139945b1aa1015e02b826c822f1bd41f08388822b08743dc40fb85121bdc2078fc12f1e4aaa076c8f70625027606a80d70d8900b6016834505025272049c02900c3004c01880fb0bf2018407d85f30029018607d80610bda379a030c0fb0bee02740308703108a212c399801f2a2a0484426881d01f6024c1e885ed1c3a067c70b40938e062114425873310861edca8a81211b6a213440e83f701f606ac049898901da34544c7811681db193c0a240938c9e0b42030c12107e2380404e81210e06213440e88430f6e212c39988450fd6045416083f71da23aac8e580930f1253b44f6851d03b20ba40768313278e1e8c0308063130a1efc1e2836c822f472c049878913da083428e81bb0401045607d85f7022d027607d85f7026e03ec1998121116a26a404e813d0832272c4e8855d0f8a045204ec13701f60ccc09088b51352193c09e848f083205641ec83db0f8a167c10f807f2e8a041c389809d02c6167426b834d08cd058e37e8845003e36d461641598df60ccc45a966d081a086c31185d302da4bc466792b323d20dac942920105220a6494e925b057a41ba09ec6fb01f604dc0908333116a01b471485d90c9e) (q (ReplayFast.packedGroup 6 0x40423240018002060405c40c181822e5c2038c74818303045e1812b1631060636e814185361c3a080c29d0db902e62f38ca30bde034c2f385f10172387c6f584331b6d02e600085e70be617bc70f8bfb026a02e4401857e81730924ae040a58172425a000c0d30bce17bc2f880012a3a198cbfb964729020602000c0d30be617bc2f8864108be1b7417d810106660294383870f2b96238411286e30542119400081eb0766342a052c5f30be2190436e832b1522034c2f7845f0bce02940a084df029a2bcc8b2916322c213ac2588da28303013c4188db6828305043318c7d1b8e368c5e48c35014a0932069c5f30be2034c02485e70bde19040a6818128f2146c26684d71522137c150935915e613ac6f541818be619040c0887911c106062f985ef029a17c40698049091e1904a3c833506660c2411281e903d6060426a806f052e0a849ac8af3229a1e6c89a915322aa455c8a490ef0b261464119866b06d611ea0c0c6410be651e419a8333044a07a428d85f10bce17bc0a680d30092106c25e9363016206041d388cd1d2d034e2f985ef0be21b1c320947905f64ff408080d300b6053414e84d50a5e106c000889110f2095414d8225035207a40f5897d0302178cc008ff8835340f496d92df25aa557417f40d381a651e2076c1a916fe03b41d28b1081db22ac0df81c3038a1ab435a86b301da2dac36e8905035a10bc26880f5084e196a0d6c1bf038617345b083f70b962ce42ce8579035a2184b9c85ed191503b60e281bf11561acc0e185cd16c2172c59c8b490b3a03b459481cd89ee51da076c4392e663e043ff89a3104e03b20e2c8ab0fad070e455855d0e6e1f5a0dfc6ed037e1c743078b56835b16742bc88030f9e0eec0d641bf87ca2bfa0d6d3b50db903b656e80ed04ed06a6af98b7e83471b94373812280870da40ad848f0346010ca228489213200bc0b5811c8347476ca34946d137a48f48b7817d20b5065e36e8663098a54720c9c089295d048609081930946126c7f64193a46e12d47f4417f8bb21d420bdc3432c92004c001417984425bd20b1c3d10666544436e95cd13a20ae420b415f840e21b20a3c3e10e3504fe95092b72522431c91181dd23f504f60858762826f22bc7774121896e3fca08ac3490771024627780910012058c5c94103ace6196c322967509a10196032808b0a264fea07dc9df05de08246bd40d18a6a08240688d7e81eb242426840f182f205ec7f9407f80fe12542578fe881db092c32b40eb80621bfa074c0e905ca0b4a067d033235a163c8d440c783d607b49cb40c5af822174062895902fe3eb2062c85d1bca3e3205ec1c5122102e67e28a70814326c45a1409f88ca02f42a5407fa45a128c7f3407d8da61f6203dd3752b7101e6bc8960e80eb0314a564057a2463fb40b9918e80972ec410482071aa501167b581ad093a1d82021c48b0912031c4964021964a2de42388b4e803b205c2eb96631ea5006e1a3939880070e64001801b07420114025848f003a17bc0cb80570042002403a8073053a4fc40a6804280e72bd40394075873249a41b482ab055240f4ab0929327924f8439c8c2321924ff42fc805280af0e644fd95b1037d00861cc81a8803b0e64022801d0732588c1db80091da5007624783990742193c1b4857708a6065ca208057003a0024016926925824a4c9e4878b27c21cbc39c8075053a01fc0104075855640f401e8c2308824324274805280af5f1c15a404b8732588c02585d512963d4a025c5ef009600241cc9623013d012e1cc801b028e011637a83d7067a56fa01dc66b2b05006e001828900360a4c01d8af500e6007201dc293052e0a24b1183992bbe55bc16c8899007617544a592db2f4e0024617403b8732588c01680448037000cb1183990076006c02583990326123c14482810c9e0fdc2bb845304860074004802d207a4a4c960828f007a4a8c07480750e761d0439787a9088210fc4ea84e9082604fc864401b8076588c1cc801b0097053413985f3061a051a00ec3990039011615d8ed28077000cb1183990326011401d800922ae0edc2f983992c4600241db8289050a22942f88073051e01f4aaf960b2b5100ee1cc81a92c460e6431185d30076454a022c0030732064c2f482d91a5100ee0908af2803717bc00d402d8bea01ca00ec2bb028d006eb1183990bae598c2f482730039000e001802d0096000c2f9802d00360e641d082bb2c4601146a8401b805a000c00d803b009717cc0a6403b850a0a041cc82bb0c36123c1fb803b00fe0a5c08a93f1089e036c285804b079622bc8a2915122ae03c436585450fea1ea418d89e305824e2c89f404b80760a5c1b2403b850a00ec1ea844f07960e6415d92a505120a0430d962307ee0da4025800900ae10148ab903d237a4b5498e9227021603ac0af4057a7e2010a025d2a50096101498e8b848097113c9f88af322a2012c28d86930d8a0ab44ad852f09a1012e579914522ae1b2c6a6403b8732543415d803b008b0024021c8af22ad00ee1cc950d05120aecb118af306ca0ccc0679156805b17bc001401d803a3a5a001c3992c46000c4ec401d80124b6a001c01b000601fcb1183990bee17d42f48021052e0a741d0801c804320fc208400387320aec00d839900061bdc14484dd005a0c9c1998321055209b400c949d0d42) (ReplayFast.packedGroup 6 0x1c48b540358be2041c0568001270e4dfc01a881702d500d608380ad270e17c437380010dbe52f402a87070c8a606c321881b0cb2191c37d804f005607b430d8115006a3b7c041814f1f4a3e242ca8e630cd6199c7c881511f51053e32786c710e1020e7ce911f21e605dc58e84b500e318e48b440358c3607b42f8802b009e02b43238643020e1964000881b0dbe19149c3981b0dce52f401a80550106045400986fb0c9e01c40a780f31fd205fe0b88fbc81e705f4079414f8c36193c0f685f10056000402780ad0df6191c32181070cb24e1c40d864530361b9c36f94bd006a01540098083022a01c4363814f02fa128c1618396829f020c30d864f03da17c40158001009e02b437d86470c86041c32c938710361914c0d86e70dbe52f401a805500260454038814f0cd6199c0b481711fba05447fa41699f923ec40a8c305102e0a320a7c0ad00264e1c32180df8be62202038cb41163a01c406f812f88e22dca06fcf7d1fd23ef47fe81b303aa1e0416082c709e6407a038c6c701be01c4251812f029e0b54490414f836242da097d091036636f439e91d90f0604ba038c0df01ce053c03888712319053e438923a80e3022c28a859503c6481c9f5807105c21ce43a0875d0fa604f434e8369245e0a3490640e7a166053c85540df9fae039c06f90b3029f16548454115835e2d048078bc1022a492487091eb029e497208ad001022a165486c923d24b2053e0d98920822b42548ca919b0366428a041c0ad00021b7c3848013020e4e1c2f886e7297a015401a937f0c8a606c321881b09ca1bec027802b03da193c363861b29b2045404191752646490498690dd035e4784800814e822b0154a6c81690232059c0b5980b07524e5c1be809d207622048b98f9f22b245dc02f8300810753643638151010606ac08a84a3246a459c0d990d0810705fc251803901061a8a0bfd235102a474a0a8d4d91fd6418c7cf90531efe3efc0ec8171029f16540bf4115829a030476f82c31f3d041e05688171d22420405686630002196c36f87090026045440b8027020e157c14d86d7270e092401585f1272e1cdc1dd83e503e2068c092814f02a22ca2021c4710085053e0a8814e82a70a1cb034151803e604c1ab87ab0f6e4e94690414f8e0e16745988b1d15ce10ccae14115815a198cadd865b0dbe1c24009829b0dae4e1c32386450dce013c0f6955304ca27e440b885f01960ce40d78896820f0004add8187009e0c0a056ce8f0be2025c12f802b1d2202b408380292cfa34a2056c6b30159041e0f6804f0be2025c2f9960b020e3a4401584b9000213c411a81890ad61902083c55f066e041a088c8bf1835038e0148e8e81635f2432e404f800217c40a9865d0cc6191402785ef08c1000601581ed0ab200042e685f328f217bca83848f0be2193c36380132b9a21e428d814d09e6228c0588edf02220214597829b05420a541d386450c862f6c0398913153a1cc40dc810901c6037c01b803905861ce48b7917522661d2489e40e39f1e038c7c940b1802623440584111a2aa45448ab911b0f2200c40d440b180262bcc01481b9115d00aeae680b12a0e51e42ac88790a3621a429882fb09e600ac36296472b765da40f0828f0536111c10080c903e607e40dd8115022100ae05894790612541c17d853110d207b42f780130be25cb425c860b0e221cdc3c687ed011e005c013802b011a053c0f5949903a20a3c124829b11a200ec93440b18be218b405886090c16572c0a8819f09ee0a6c0f4419f8c5e1b720a8d5cd0be202c42f98f7309e6182430589d10f1a12e40f6819f02a21b7436b855f18424bdc0ee41518be218b405885f31ee6067cae684f30c12182c4e8878d2b960ccc27b8a9d012e00a4147829d0c5e0712058d71d040202c40a842018402033430c4151813a130a058d7670be23dcc106862d002607b4b2395bb28e2065401482150bde0544aad894b13d202c210ac013074d0836317959284035d9ca25846283db18ec31881ec838b0da496a903d25b643249498f31096607120f6c63d0003000436a41eb8e6e17c40f4c0971539032e06580cd0d8900ee76f91570f36453c01d914c83bb4ae48fe922725264a8c0ee90c8837f08ec27941318116144c0df4095812a04c40de877b0f41077e87e866b21d101762fc805c83b7082caea870307763eac42640f58dba0a7432d969b084e03d20e9d5911c61016e37795bb2c8e1c247fb805b2919073e11c83051bb10716a428c22838703240f981a3006506fe42881df0f4506b628085630bde117a0d4c7f3103e1a8a0c0c6dd053a1972072c03116f9000e009800302d902660728543013105fe0d9877f02c10406004907c81a300c4a01405d84be025a028c0c70459011e12f86630352116c8bf86e70ab6095cad885f91ee660a400982c10c9e17c402881010a02141c137814d0102011c40b8e290bb2507c0bf9445052a0602023c013029a08a47b6805d035a011c0df80d1178901760a68229110206fc07d805c837f444c89191151f1a44a425a824e835b0534114941f191644a48899123222a3e34348824e83530c9c0804181a26245e48b58fa3067644e2080c50705bd034e09582092a9502e62db84648003004c00080d300d9000606985f30be2000402481010bde02e402d84aa817317c42f980010092)))) (q (q (ReplayFast.packedGroup 6 0x1e1410b8859007e50b41fd87cb10121eec3e487fb0f3a063c04586210e761d1c1de820327a61ce440793e10eba0fdc16080d301d6042c05d8f5b129a3d72085c00b036600fc085813b0272524c2bc84310e4102ee00582c106e24f24165827b27aa02ec302859b08e211cca60810902ce04f6785894d1e0903ae3ae8f451e2251fc79c953b06d20dec09e8efe81a70b041b7813d01520a5477f8f4510723c42054cf2f1e6a253479b408b801607640d980e11b7a1ce43ae8859007e50b439e82c100be14740c981591dd20bcc17a83fb0f961eec0c7836f027a022c0548f3327ea3bea054c0a901a60a5479c40d3848254e414a8f1081530a547a2408b9e623d2c79d8f13048254e2044d2df0cd64b1a043ce251bb614ec70e40858bce188a02acc1b1c9a406c6ea400b810e022450780d3108a1fac00580851445002e2f7800b00aa00c4535808b0e0621143bb94e502a6295a045c015001502260448a6b0bce295a044c00b00aa17e447594e5002a53a2043caa1001601541fb8029010e269c53a80d3108a066454c800b00aa0fdc01486f500620004b3d83df002a105447581db14d5021e1f089a680ab002c07589db108a06a404480a90362004c2f48777010e01544d3408581160214a89405580aa002a043c087010a24fc50f94f30bda238a0d8c9990016294c4c380608153002c53c80551359022600981b100162a64023800b015202240da81bf012d06d600580a9011200c4045808521ba141428394d5064a1ec2044c00b0062022c044929a8153531c05441b1908a26e43d680130016022c04489ad122e0d4412486632b2627440188097048a13e494d41a9908a06663f5808b010a295c2f385eb14d6539c50741538bda23aa069c0eb00170664005887b0026247406981530332002c43d8013123a0214069812b010e06f20ccc8a904ee034c0438085040e04ac0da81538ef24e5440940d381a623aa096d6c50bb659f2069c0d314ba034c4d980d3025a26041078aac825b034c4d980d314ba002c0698369010e066410a8f1281a7002c2f985f70bda034c3768a6281a717b444a85ed149e298c00985ed01a62864034893681a717b44e6400b81a617cc069812d2a52173400581a9129254a42e6859d0be206c42f38895010e02140a988d910061df4a7941b1810e02144648883140a072ca7941a981a604b4a9485c90b9a002c0438085125622248e688ce825b034c2f38a5c81a7034c0968a5d002628cc49b88950fde2864b11896f0b5617dc46c412d949e034e0d480d31136034c009812d0bda23d2096c5e912ae28bc0438085026a53cc3bc87fd2a5e223a069c013036217b40dc88f5010e0214104812d036e1de43fe952f01a624c20dcc087010a007c8e688de836306c42f48e248363004c2f480851256034c2f688ce835306a49df8013149206c42f688f08363254404380850bd259ac51541a9a77e29ba080c013003e06a40808060835300a4004907d04ed044e18e83331dc60aea003c8bf2236488491290a723e2001c90f40578226015a0d1c2a706ea0ab20c1c5f714c903c62e380f1030504be2d5812e83073f1c0c19194833f170429e835480c7018c518419b89125114aee41978aaa221a00ac1970bce00520cbce490b622d5a0c8c0c72811062606389c68237046c5588acd04162b6208dc2bf02362e220acc1d90a3a064202cc0090dfd00761ce8059003902b6377870502b2144203fc07f0159026e1058135031254bc40187cf0efa1ed41ff83fd2ae6026c1ab41898b66155c2198722815302a4215417181ae05c20a3c6f5028d01ceb23807282f722747d741778dea26fa0b8c0d9062d00b612496470059011e12f8047012d03067b9825f0bee03020b4c0190a4a0cb4200819b24ce239a0a8c56123c903a60748af4829f0f841a196d5299a5b1208ec11d02e645ec2549164825f1fbc7124115890e5114322865a820f5a2401640f58dde1c24a3895bb1fee12ec20d8fba81d31144b12855301e903067b9832b032e20ea01ecf7b092a3df201bc037007a433a056d23d2466125c7f94083806217dc2fa8083009102a62f580a88157004c51340838492004ca01801e80e30924068405b8bda3dca02ac17b00c100062f38000809f4d2caad8662806b198c32d864513f100ae97592a720864b94936851301d1000600080ad00b617bc0568817015a00d432e8107000217c406f80c109ca02c405584610826020c02a86fb009e00ac0f6864f0d8e004c0388115025e1a7441787d5029e128c7cf8fa510923e220a7c46b163a11e466c815b205904be335847103be44547c881771639045603684a31f2219ac73140c1800202b401a865d00b6030406fc817039d03060608b41000202b40838035016207b402785f10156016c041805500da128cb8180df0cd6199c0b481711fb9030602a80c108e2037e00080ad00b6004c06f40c18002004c2f980c08107015401a80b10be2041c056804f000207b402d80830bde02ac0d78115025e2c72055d37f02d6549437880aa822b06bc5a4405580aa02b4000805b030e3d7a02dc5f100b5015605685f10002015402dd4710b92016a02ac0830bde015400985f3283d020e00980718be617bc0a64055809e02b400081870be2041c01581ed0bde3e748b6911f26fe205c0b590f302ee2d0458e8591096a) (ReplayFast.packedGroup 6 0x8c2478079014e1c241508323066a205c27a807d272e136406383eb0da61cdcbc0808f002e009c0468149044a011446d407d8046123c00e8043014e13d437687070e120a8405a821300fa16142a840b58dda1c1c31680b4814f567c14a80d28087004c00f8025189e008cb5786ed0e0e010c00e8e872b921ab431986da8087009400e80230026029c40b80c7272e182c021868d193a33bc5aa8d271c8e39d4b7b85ab17e9010e00e80a71d0e008c012801d014e205c02180130175010e56b8c2900863112063c01d014e0094011801307ca349c3468c4f01774a0c00f40a794065722012c6ed277a007405d85f90be2296407580c70ee6008c247802517ea2fc45db868d09ea2f9c238923d04222aea012c0bb004a00742fc80a70a064d02053c0bb004a029c00e85f114b203ac06380c30ee6008c24784f5010201fc05bc0b70412081c6b940b79616082c5a84025817617e452c80eb020a031c011810b0bea2fdc01280b7086e386a012c0130bf20092085c01d14b203ac06b80c30046123c32781ad268104160f881f3272d03ae00e80bb01d615249a040eb865e2152069c6ed060d02ee00e9341017602d43769825003a1bb4ae484d929a60c3c38340bb8046123c05d88bd2df502ee011848f003a23cc84c85f70dda01e438381910c661724ab2856301fe1614645807e816b3a44011848f2e3d02ae1038be680bf3a4402f8b5900263284ae585c91c961fbc70e405f902e33cc748801316b232843768023091e39e403c8d7900d23874725847502b617d402f4079a77e3a4200ec01d1c3609dc0118437059a2d5a00ec023003a01e40558b510a7a1a5c24785f51ec901e613b8e912be60e94055839d016a007401186971d221bb40698e431ad601e405d8173118a0eeca8f40d3804602ac1ce801d0d2e034c03c815b19e101e6011853d1d221bb423a848f23ca03ac03c91950bf2082428b40d3804602ac0698e91073a1bb423a801d0d2e35cc675815b11f22fc42fc80eb891e14e40a840d38b5e170472140b5873a02ac748801d00461a5c1d280b50312420405d8f231e12056c675821119a502ee011848f1c8635ac29e82110a7e490a05ac3a50156008c00e8697091e3a448408fc70176056c72180b51ad502ee2478ceb19a602d629e821120d601e47f940ab917a3a4200ec04d0b920074748804d16b2392c2e48cf32102004c6508e790b562fe40ad8023091e17e402fc561140e3c12026d5cb1d21008e748804d004601b474786ed277a1bb49dd87ed0026017c00f40a9aec23a3c031c013003e4eec000805f9cee35dc70d806916ad008e036806300be02a401180b52f0234a2011c06300be02a401180150092092405540b5ae0e3fec4cd98351396095c3e2816904d102a605480611cfd02a64c3808b8732044a031c06300bd01c61e8817880c7018c0308e8100e2025c124801301a23282038c013194217e42f885f517f239e4a458e1c80c7296c139405f9a52018c0458013015201b402f802907c2043caec967b0d660f7c0e6405f9d02017c03840a981163a342fc802300d9022e031808b012e00a41f080a92bb1022e0148e7f002602d464f40719942314483e8e8080c701b40148e8d2d860acc087834307c25764b3d86b321820cbc2cb404d80e2018c026808700d901360318e7f04ee1a54045804d0bee005434a8de702ae386a026c6950099022e00985f9250e17d4a0f406380c63a42038ce9100e2018e0318e8e80e33a440388d2904ee313c852806d01161a9405d8d75062200a40048fc2817701cc01480a9a9e25b0a045c147005101c6748827700c601b40458e8f00e201ca045ce9101163a0c52a8273006202a45a98ced1d221bfc42187b7100a39142d8815b0eda4e92054ce910de639f434786ff108a02a42f78b5312f63862054ce451ce616a45a9897b302a38642fb8bf28117022c0308e8e81170e6437a888d1a5a1a540e4408784be01ca031c06300da1bb400993bd102e572c3f6859d010e31bc6b58d6119a62c2c6b996ab2bda1fe42fe87b72d224e5a043cb570dda1fb413b80871c4a1fbc72140878dda1fb413b881708ea4ef4363821100d23384703808b02b617e477b972f010e3c12045cb3119c22f5c0978e0680c75cec036405f8012024a01fc17d011607640d980e11b7a1cfc3c282170c421ce43df8795007e50b41fb873d10b20b0402f818f0176532403180d301d6042c7888105113202a2082c7bf05e21e641e481051dfd042e3df894d1e2a0a5479a82f10f320f2409e810586d254f2075c1d901c206cc42c8dbd0e7200fca1683f70e7e1e1410b86210116063c05d94c900c60b047a8894d1e85034e16080eb129a034c7a840eb9e720bb447f83c9056214641b48231046e3d1c93b80a881a70b044a68f3f058e0a6c79540638f2a0b047ac8f491e2e018c7a082c705da3cb4158828f046e3cda031c00b011e3d9c08282f7052a3cdc03187990a1604f40f780da8177002c0c7808b036636f439f878503b2038410b87390eba2164160803f285a02ec16482c506164fac2ff816101a603ac08594f104763c5ca9c8f5c82173cf478788391df903ae7948f0d10723be2069cf591e4e53c479d40bb811607640d980e11b7a1cfc3c282170c42216401f942d07ee0b0405d8f511e8625347ac40bb83b206cc0708dbd0e7e)) (q (ReplayFast.packedGroup 6 0xd484080251aca00e40d7801f161a2c2405194b08073003442f8737020a048a01ac8170fce01d403486630dae1b7401583a500fa022c24785cb018251dc86d85252f6e032c01a809d02da1b14170865b0dca004c0a686e7024600e400081bf0df6193c3638067035e01944c9839680cf03b401540398026053400083a50056167436e85330df6193c363807f00722d6c0d08afe807301dc0d792970d46207c3e387a70e860c6401c80671f32513c00f407f80fe2cfa045c7e700561b5c06080010ba2000cbce85f52f3501fe6b280671c4901f6a048191013901d615580df055901a601586dd098a1b5c29280c1000201a403a86c500f7000c2e8406980561b74262800108b21742015c8170dba1b5c29280c100021b1ca8e94712a521c1c38795cb053e099406586df0cb650fc30a81bf2f6e0274bce86c5083a05b411682e1005601a4bcd85f50b4d01a6ae595cd0df6193c247873100d202f40528b4880d3042403480f1160a016c5ad40698d4620bc40f87d50eba1e9c032806910a2423406788351ef101a607390ab040a42b2032c6a3103e1e9c16180651fbe3f8494b954880cb1e9c0eb885101c240ac032902880571b74a3887070dbe196c30a870f2a3a0a7c40b86d72b9602740b690fb00025e74a94822d083a1494bdb80c1287e0a4437d864f0d8e0ca401583f500d2123c161902f1fde4184098905680d31b5ca3895cb00025e7436e87070dbe196c280979a805700ac978405b834215c2020c05b22fe1b9c36f96490086010438e83e507c60cbc36e80f92861010600090c10c2500fe023803e804b274437680432d06572c01285d110d2289401b8e1a804b1bb4ae5802501da1742012c013003e01a43f78e54800b205c00080030ba601044d486f5004a0fa4b3d81f7000a5fbc14a982f1f41001601283e92cf607dc30780c30082022cae686f506be004c0008005000638a436e979b08965ffc36198070cc61974217943f038642e4092807b16fa30cc6298c2500d2310203dc031265e30ea012c6f5008601041af80030002001471483e7002613dc06d86d70dba21d4b5a93e901f203fc20f807b03460d1c01285fb2aa60fba012c5ed023e00942f2407b800600141f386f5008613dc43a841f01b61b7407f80f9000201041af8e290dd6191403e937f00f501f64fc809706b501ee04f806c804b00942ed813f1d920242020c0030002001471483e70dea1b1c00996f705ae043cb3e83e106860f7caec873726ea17acae68335083e0ae436e86eb2d1603e432281a113f2025c85c806d189630cc6298c251882026c5c94005800a5c1c1f38041153a21a439881c701b5010601880151ed100160028015006201cc14892da800b000c000862310d22264b8383e70dea1b1c54e8b7d10de1cc406d816507d259ecc03838b0c1e4d743318af5052a0a642fd80bd2afa001485c80ef094e06ac173804080af348468c8c6b0fde2bfa01fc029002a0004001807c806f1cc40ce80da800717d4009803700ae00fc00186d70bd254249c793252a125fc40538d28800717a401f86dd0bea0004bcd80ff0dae1ad4046807b0e3a000c32e864706f21c9a001c001007e1b742fa807b2f3603fc06180bf011a5fe401b80032fe2573421e807f0dd6196403685d7013d01fe3618349150900fe04680012ff2010c01f936b08a60e0c51d969b0da61c6c38c81f900ab17a4309403f8bee00fc2fa8001011a010c03586d50d5a00dc03685d7017203f4c13405380a603dcabe8662807f17a42fa808d008600dcbfc848500aa00fc009805700da1b1c2fa97f9011a010c270800100d6228c03f86d52866044428881a7053a060448286630c8e4e3c12c81fe80ff025c018829d0a224b2496a915721925574967850d20ba13b404c40578bd22a7404b801512be24e202ac001011a010c0018054807f00040468043000600fc02ac183032d00fe00185f5006e00fa021c6b303ca52ea01fc001042a175c0ca85e903360a6c19a82a10cc6025cabe8ec516fa17dc062961d00a900f602b81af024212d424d817f1f3900de2fb808d0e0e57cc47993bb09ea17d40018001045217a42c285870cc606fc06f829f2c1602ccbcd80c301ba4dd4b9c93f5011e00dc0d7806d045201fc08d81d9007900de114806d00fe046c0ec80a1007a4ac45e080b5235e00dc01f804308de4362059c29b2be5029e40682590e6d00f601e851909461254805901d0cd623ea01ec0a701660b1401e84af219902ce95484af2051029e80f84af2529023e114806d050601fc08d808f2532435c16292ae811f128c24a904c811b000c2f486ed0dea038a001c5e90006000404680a7011e114c22c80012a22564c19987132df61e1c20640038bd2031c1e880c707b60f5c0538459000202340478453017617dc22e80b307ee069c06683370dba03fc2c593bd0006598c2eb8541018a0392066c0db0e6e05c436a40c7814e114c00084590e3a01ecac9408f811e4e6c4d440bb817602fc06685e909e2231205dc8d70dae1b7435a83dc814f17a405340b5a4de057480b40a780020234a6a95110d6634a480386e31115023606a80d907b21ad4882407d80121bec27d404585122692005c00b0851010e005839a804b14c438b8770802319ac34f8479105e00449f08278800b360c00240178dda007400980250086) (q (ReplayFast.packedGroup 6 0x5c7484019800a00a41f0967b2bb20f7c3598019009201541f381770522045a00cc3e12cf60f7caec86b30bd617c43094011805a500a005c8132c22067a002c0130062002c00c8005001600840068059108a208c0188bf72b2e17ac5e8400b800a2f7c00180111aca3894018800b002a076a010c0050022004c0108651003d00860068059109e1f3c426881d000a0044001803f004238946b28e3917be082c8ae8c3f010e36a4b1b96508043000c01f800500423064009800500421d14ac88ac2804300c400980199252007a002c00d0032017400240198032083c2fc8e7f1c360024b9f8128803317e40048d3b0252346421c8d10800b0044b7b8005185a040469d40058006004402c96f70032212c3998009000a351c6818c2d280634d4999824900e601b200cc01318d500462f981fb0bce2fdc00680150012004c2f38127193d002e37a800d0016179cbb0400b8dea002c006c0030051002e00586ed0dea33e2005c6ed1d521bb413b9761001a002c00785ed17c5003e2d58b7c801b1bb400582770fde2df2005c6ed1cd5000e0058047001a17e400185f5098d000e00685f9000500360e0800b012e0044b7b8003801a0f4438d96d30006003a008c00d07a21c6cb69800300e2003e0bd939a801b004c005800d012e092400a8a26801b17c4006800b02c60702006c0130006005401886fd108a1eb474687452b161bcc005800300263a3469487452dee2fdc08382d48017001c02c884b0e66409c35283d70012000c1cc82732cda102418486cf14b5001e0308e7f000700c42f486fb010a179c27d40018026001c37d800b277e000430780a9004d000600080c10016000c9df86ed0086274401380e910d2009406d8d6510fa27243f7891e8017001c000800b0e9a1ebc98584628017002c00381f703e60324ae68001067e1cc43088019005e17b40a681c330023692005c00701ae03d4000800b0bd61842005d4370002158c03597ce800f00ac019881706460cccae680c10df6000432786c701ea0a34003800f091e03a402980350cba198c25d84c9098a1b540088bdb260e0034010809d02965e440b68037262a4ba482d92792002002c92c400d801e00ac19a833300024e5c028800c806f1a8c40f87f3006e3fa43c89054806f1a8c3e3874305863f5c98f90b6806b00ac060800f01d2014c247800700661bec32786c705360a7438486df0cb612ec81a92c905864312007c02b0066003c00085e90ba100460a1931b20b20b0c86b400f806a009c40b80f5030e001cae6802b06460a3401983350666030400085d12fe20204008894d001e05b42fa96fa801f2d6c745838f23420a6c3318589035e003c07991e2802300ac19a800100661744bf88081004e205c07a81870daa00dc14d8663013a16240b68010806f00ac19a800100661744bf88081006e1c22008c01100d900d60158333066a00cc07a803505361c2436f802700025e442e89437294e158a01ac02701ea000433197910ba250dc22c8562800f00ac07a8033066a0ccc0608001000e00d4114979100a25e0401081e6806b00ac019800701ea0ccc000829b0e1257cc36f865b006a1314bc89436806b00ac019829b0e121b7c0008035294e174201ac02b053657cc07a81e70056030414d8709053a00cc0038333006a00de056806c806b0004bc0837e80670504a8e4007800e00ac1998817001a009c17c81f101920fb419186bd2b9a00d4bf897f9087a0d240198587024500d6003800d0069009e060800100f6572a006c81701ea00ac19183350666573400980c100020cfc0749487004e57cc37695650e320a6c7d082a109e649f43318457004a00344d4803700c50036ae580c10002029cb7b800d10fa40540d74027867e205c015833302960be41f680c903e21cc401380212a39009e009802b01820a6c38498012f020532010c663098a50da003d5cd005603d49cb800705363e84a8e86630c8a008457a84c508ae566c36a9437019608fc013805b1a95009e9cb8e9080430304ae6802b000e0a6c2798fa10dce198ca8e82a1272e11ac191881701ea0a3419980010ba216242f481e7077254f40368011129a11ac5ad8e8b035e128c1574011807a2d6a007c2af1d15001e01587090dbe02c400095cd102e11ac387865b0cba0a7400380110ba205ac262897d001d001e01587090dbe197414e865b01621c3c9cb846b102e03d419a8333018200042e58589294e02bcacd8021263a04640b683632df6144402580068023009c38486df0cb600ac32e829d049202c438786e1272e5734191881701ea0a3419a833300260c2406080010072123c07484c5015e566c36a804f002208f40a6846b03ea046445f8ac91e62001c01d80fb02fa0224335810c802300ac38486df0cba0a749cb95cd0646205c07a828d0182193c36397d1013a1b140b6850b02de2c140ba8f31192e0042027c0270bda179402d814d031a533c98e801f167e2cb45648135012a2b8201cc70f006b00042e8402b8dba00ac01a84cb01fe013a01ac02b006a1b7425f86d70a4a286cadd8114806b1b7401a94c72cea00ac01a8039000217d42e840398dba51dc2628102806b00ac060808b0b9600d4bc0801300ad00d6045802b0b9651dc99286d70dba205c3f395cd00ea0e94034807d0cb61b9c372800100265bf43318705029a) (ReplayFast.packedGroup 5 0x34000800b000e000c00240078452000e00183a5001a004c00080072be6000a003c14d026d0016009814d283e322c775400380063b4c0058003000a3664009801f0002306c75480091a920b5c00340098006004c00f800118363aa40028d9918ca001e735800f19f10016002800706860f841d980450022001c004800507c20d0c1d882b305f9004600180090002306c0058ea904160fdc009801f1d1e00442f4814480130004002800707c21bd4aec967b07be053c37a83e12cf60f7c3de834307660104918812d00360692003c0030026007c67c80011836002c754800f1cd500166a4800381060014001825f010e001c42287fb002e01b42dc8906800b00c400b8009002a001494381351a965bdc60e40098be2000c04b824901a20052001c0150012000a00ac00504c500260068093000a005c00a8e0100b2211441180092b2d005e0028e3c802b17e400a809300b2211483a8276802b17d40028277069e22ba000c5ed0001001e02c80068023007c7678c5d2d6e3662006c5e90001001e00380970bf2001c00680130062004400f400d801a38f4006803100da16e4009801f024e3072005c5e70001001e0038028800700140e98b708003000c74895cb0046123c00085f309b5000e74780010bee002a000cb57004600040018e8f0017001474840018bde0002001c04d0002005400b85c90006081c5eb87ef0015000e0008015002e172400580030fde359200bc003015635aa00ac00b000217240128013029a167400180151c0e25ec3b38185031605540379379085e12bc8949467023900560018013000217240a6800b004a00542ce839d002e1d9c0c2815b0fde338200bc02520e90056247911b11c2519c00a8f9726b64dbc23681fc802b123c0379567291e1d92005c01300022e6400580150b920b540a6839d1ddd0056ae2800b8026324c2d7800318de2e64103800118c6056c2f78c8505aa1e7cad140018026002c00a8001002e008464d40178032002c00a80011d22005c376802317e639cc5a985c10c4e204a00cc003002a002c00080211ae900567478d290006002c00c8e908017002c695800b000633f4005801318ce00540058bab04163a44011853d004e34b4b46862b10321eb44098b56802b34d4005c00300262fdc00a800b1ae6007c73c801d1ce63a4437680b716a2204c0af87ad06221f2462683fd30520eec16e88a6803b007400a400b8026007c5fb80150046017c0058b56802b000c00a80e2804f14f42df8f84802b005440b8e8e802b000c7468e771aee00540118059109a207429e965f0c550096095813317ad000e00180791d1d000e0018e908043)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34182 : (runProg 6 (evenMask 217) (s34182,get4 s34182 0) p34182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h107 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s34182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,Z6802,(R u1 Z3 1)⟩,⟨Z764,(R Z4511 u63 63),Z7378,Z764⟩,⟨Z1637,Z5037,Z1637,Z1637⟩,⟨Z2408,(R (R (R Z5749 u53 53) u63 63) u117 117),Z2408,Z2408⟩⟩,⟨⟨(R Z189 u76 76),(R Z4004 u76 76),Z6893,(R Z189 u76 76)⟩,⟨(R u84 Z945 84),(R Z4690 u63 63),(R Z7625 u116 116),(R u84 Z945 84)⟩,⟨Z1794,(R (R Z5369 u53 53) u117 117),Z1794,Z1794⟩,⟨(R Z2662 u116 116),(R Z5825 u45 45),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4220 u107 107),Z7055,(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R (R Z4823 u29 29) u76 76),Z7812,(R u71 Z1171 71)⟩,⟨(R u110 Z1961 110),(R Z5516 u29 29),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R u61 (R Z6195 u28 28) 61),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z561,Z4363,Z7173,Z561⟩,⟨Z1378,(R Z4901 u76 76),Z1378,Z1378⟩,⟨(R (R Z2162 u46 46) u58 58),Z5636,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3470,Z6726,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3764,Z6823,(R u65 Z25 65)⟩,⟨Z800,Z4570,(R Z7448 u28 28),Z800⟩,⟨(R u65 Z1695 65),Z5198,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z5768,Z2463,Z2463⟩⟩,⟨⟨Z288,(R Z4028 u76 76),Z6927,Z288⟩,⟨(R u84 Z1013 84),(R (R (R Z4719 u53 53) u63 63) u117 117),(R Z7693 u28 28),(R u84 Z1013 84)⟩,⟨Z1827,(R Z5394 u45 45),Z1827,Z1827⟩,⟨(R Z2691 u20 20),(R (R Z5843 u53 53) u117 117),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z431 65),Z4266,Z7076,(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),(R (R (R Z4845 u53 53) u76 76) u117 117),(R Z7838 u116 116),(R u84 Z1213 84)⟩,⟨(R u71 Z2010 71),(R (R (R (R Z5555 u29 29) u53 53) u107 107) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3317,(R u61 Z6335 61),Z3317,Z3317⟩⟩,⟨⟨Z644,(R Z4400 u29 29),Z7220,Z644⟩,⟨Z1433,Z4949,Z1433,Z1433⟩,⟨Z2244,(R (R Z5659 u53 53) u117 117),Z2244,Z2244⟩,⟨Z3533,Z6743,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,Z6849,(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4607 u53 53) u107 107) u117 117),(R Z7477 u116 116),(R u65 Z849 65)⟩,⟨Z1738,Z5275,Z1738,Z1738⟩,⟨(R Z2505 u128 128),(R Z5787 u63 63),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4068 u29 29),Z6978,(R u71 Z319 71)⟩,⟨Z1076,(R Z4746 u76 76),(R (R Z7746 u28 28) u116 116),Z1076⟩,⟨Z1851,(R (R Z5413 u53 53) u117 117),Z1851,Z1851⟩,⟨(R Z2875 u117 117),(R Z5862 u63 63),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z476,Z4292,Z7113,Z476⟩,⟨(R u121 Z1271 121),(R (R (R Z4868 u45 45) u76 76) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2052,(R (R (R Z5577 u29 29) u53 53) u117 117),Z2052,Z2052⟩,⟨Z3357,(R u61 Z6491 61),Z3357,Z3357⟩⟩,⟨⟨Z679,Z4428,Z7258,Z679⟩,⟨(R Z1574 u29 29),(R Z4990 u63 63),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2260,Z5693,Z2260,Z2260⟩,⟨Z3609,Z6759,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3943 u45 45),Z6870,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R (R Z4646 u45 45) u63 63),(R Z7590 u28 28),(R u84 Z904 84)⟩,⟨Z1760,(R Z5312 u63 63),Z1760,Z1760⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z5806 u63 63) u107 107),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4098,(R Z7034 u116 116),(R u7 Z336 7)⟩,⟨Z1129,(R (R Z4783 u63 63) u76 76),(R (R Z7768 u28 28) u116 116),Z1129⟩,⟨(R Z1920 u117 117),(R Z5465 u45 45),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2956 121),(R u61 Z6043 61),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z515,Z4320,Z7147,Z515⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R (R Z4885 u53 53) u76 76) u117 117),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2077,(R Z5609 u45 45),Z2077,Z2077⟩,⟨Z3427,(R u61 Z6659 61),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),Z4464,(R Z7281 u116 116),(R u7 Z722 7)⟩,⟨Z1592,Z5018,Z1592,Z1592⟩,⟨Z2334,(R (R (R Z5721 u53 53) u107 107) u117 117),Z2334,Z2334⟩,⟨Z3661,Z6782,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R Z6808 u28 28),(R u1 Z13 1)⟩,⟨Z771,Z4528,Z7407,Z771⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5041 u63 63),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2435,(R Z5754 u107 107),Z2435,Z2435⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4011 u76 76),Z6897,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z4695 u53 53) u117 117),Z7631,(R u84 Z952 84)⟩,⟨(R Z1815 u107 107),Z5377,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2667,(R Z5829 u45 45),Z2667,Z2667⟩⟩,⟨⟨Z387,(R (R Z4240 u53 53) u117 117),Z7060,Z387⟩,⟨Z1182,(R (R Z4829 u76 76) u107 107),Z7819,Z1182⟩,⟨(R Z1973 u118 118),(R Z5529 u29 29),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R u61 Z6227 61) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4370 u29 29),(R Z7192 u28 28),(R Z571 u28 28)⟩,⟨Z1389,Z4924,Z1389,Z1389⟩,⟨Z2177,Z5640,Z2177,Z2177⟩,⟨Z3498,Z6731,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,Z6832,(R u65 Z29 65)⟩,⟨(R Z807 u76 76),Z4582,(R Z7452 u28 28),(R Z807 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5214 u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2479 u64 64),Z5772,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z293,(R (R (R Z4035 u53 53) u76 76) u117 117),Z6938,Z293⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4728 u63 63),Z7705,(R (R u84 Z1020 84) u116 116)⟩,⟨Z1831,Z5398,Z1831,Z1831⟩,⟨Z2832,(R (R Z5848 u53 53) u117 117),Z2832,Z2832⟩⟩,⟨⟨Z450,Z4274,(R Z7080 u116 116),Z450⟩,⟨(R u84 Z1220 84),(R (R (R Z4855 u53 53) u76 76) u117 117),(R Z7846 u116 116),(R u84 Z1220 84)⟩,⟨(R u71 Z2018 71),(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,(R u61 Z6367 61),Z3321,Z3321⟩⟩,⟨⟨Z651,(R (R (R Z4408 u29 29) u53 53) u117 117),Z7241,Z651⟩,⟨Z1484,(R Z4969 u29 29),Z1484,Z1484⟩,⟨Z2248,(R (R Z5668 u53 53) u117 117),Z2248,Z2248⟩,⟨Z3550,Z6747,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z6858,(R u65 Z62 65)⟩,⟨Z864,(R Z4615 u107 107),(R Z7486 u116 116),Z864⟩,⟨Z1743,(R (R (R Z5281 u53 53) u107 107) u117 117),Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4079,(R (R Z6999 u28 28) u116 116),(R u71 Z324 71)⟩,⟨Z1088,(R (R Z4750 u63 63) u76 76),(R (R Z7752 u28 28) u116 116),Z1088⟩,⟨Z1859,(R Z5421 u29 29),Z1859,Z1859⟩,⟨Z2888,Z5866,Z2888,Z2888⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4299 u53 53) u117 117),(R Z7128 u28 28),(R Z487 u76 76)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2059,(R (R (R Z5582 u29 29) u53 53) u117 117),Z2059,Z2059⟩,⟨Z3375,(R u61 Z6531 61),Z3375,Z3375⟩⟩,⟨⟨Z689,(R Z4436 u107 107),Z7264,Z689⟩,⟨(R (R Z1579 u29 29) u63 63),Z5000,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2280,(R Z5697 u63 63),Z2280,Z2280⟩,⟨Z3615,Z6763,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3976 u76 76),Z6875,(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,(R (R Z4658 u53 53) u117 117),(R (R Z7595 u28 28) u116 116),Z909⟩,⟨Z1764,(R Z5334 u29 29),Z1764,Z1764⟩,⟨Z2620,(R (R (R Z5811 u53 53) u107 107) u117 117),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z340 7),Z4104,Z7040,(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z4792 u76 76),(R Z7780 u116 116),(R u7 Z1139 7)⟩,⟨Z1924,(R (R Z5480 u63 63) u107 107),Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R u61 Z6107 61),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4330,Z7153,(R (R Z541 u76 76) u107 107)⟩,⟨Z1341,(R Z4889 u76 76),Z1341,Z1341⟩,⟨Z2082,(R Z5616 u63 63),Z2082,Z2082⟩,⟨Z3437,(R (R u61 Z6695 61) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z736 71),(R Z4478 u107 107),(R Z7288 u116 116),(R u71 Z736 71)⟩,⟨Z1598,(R Z5022 u107 107),Z1598,Z1598⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z5729 u45 45),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3670,Z6786,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3755,Z6813,(R u1 Z17 1)⟩,⟨Z777,Z4544,Z7420,Z777⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5046 u63 63),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2448 u107 107),(R Z5758 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4016 u76 76) u107 107),Z6910,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),Z4704,(R Z7648 u28 28),(R u84 Z998 84)⟩,⟨Z1819,(R Z5381 u63 63),Z1819,Z1819⟩,⟨Z2672,(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z415 65),Z4254,Z7064,(R u65 Z415 65)⟩,⟨Z1197,(R (R (R Z4834 u53 53) u76 76) u117 117),Z7823,Z1197⟩,⟨(R u7 Z1987 7),(R (R (R Z5538 u29 29) u53 53) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3254,(R u61 Z6251 61),Z3254,Z3254⟩⟩,⟨⟨(R Z621 u45 45),(R Z4384 u29 29),Z7198,(R Z621 u45 45)⟩,⟨Z1393,(R (R Z4933 u53 53) u117 117),Z1393,Z1393⟩,⟨Z2196,Z5644,Z2196,Z2196⟩,⟨Z3505,Z6735,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,(R Z6839 u28 28),(R u65 Z33 65)⟩,⟨Z811,(R (R Z4590 u45 45) u107 107),Z7465,Z811⟩,⟨Z1717,Z5240,Z1717,Z1717⟩,⟨(R u110 Z2484 110),(R Z5778 u63 63),(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨Z297,(R Z4042 u76 76),Z6942,Z297⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z4734 u76 76),(R Z7716 u116 116),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1835,Z5403,Z1835,Z1835⟩,⟨Z2858,Z5854,Z2858,Z2858⟩⟩,⟨⟨Z455,(R Z4279 u107 107),Z7091,Z455⟩,⟨(R u84 Z1225 84),(R (R Z4860 u45 45) u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2023 71),(R Z5566 u29 29),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3333,(R u61 (R Z6411 u28 28) 61),Z3333,Z3333⟩⟩,⟨⟨Z657,(R Z4414 u29 29),(R Z7248 u28 28),Z657⟩,⟨(R (R Z1495 u94 94) u125 125),Z4979,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2252,(R Z5678 u107 107),Z2252,Z2252⟩,⟨Z3568,Z6751,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,Z6862,(R u65 Z66 65)⟩,⟨(R u84 Z891 84),(R Z4624 u45 45),(R Z7527 u28 28),(R u84 Z891 84)⟩,⟨Z1750,(R Z5289 u45 45),Z1750,Z1750⟩,⟨Z2576,(R Z5796 u107 107),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z328 71),Z4084,Z7016,(R u71 Z328 71)⟩,⟨Z1105,(R Z4773 u76 76),(R Z7759 u28 28),Z1105⟩,⟨(R Z1867 u116 116),(R (R Z5430 u29 29) u63 63),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R (R Z5870 u53 53) u63 63) u117 117),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z491,Z4307,(R Z7132 u28 28),Z491⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z4876 u45 45) u76 76),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2067,(R (R Z5586 u29 29) u63 63),Z2067,Z2067⟩,⟨Z3382,(R u61 (R Z6551 u28 28) 61),Z3382,Z3382⟩⟩,⟨⟨(R Z699 u94 94),Z4444,(R Z7270 u116 116),(R Z699 u94 94)⟩,⟨Z1583,(R (R Z5008 u53 53) u117 117),Z1583,Z1583⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5701 u63 63),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3620,Z6767,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3988 u76 76),(R Z6881 u116 116),(R Z162 u20 20)⟩,⟨Z928,Z4674,Z7612,Z928⟩,⟨Z1773,Z5347,Z1773,Z1773⟩,⟨Z2651,(R (R Z5815 u63 63) u107 107),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z344 7),Z4115,Z7045,(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z4796 u76 76),(R Z7792 u116 116),(R u7 Z1146 7)⟩,⟨Z1937,(R (R (R Z5484 u45 45) u53 53) u117 117),Z1937,Z1937⟩,⟨(R u121 Z3048 121),(R u61 Z6143 61),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z547,Z4342,Z7158,Z547⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z4893 u63 63) u76 76),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2126 121),(R (R Z5624 u63 63) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,Z6716,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),Z4490,(R Z7297 u28 28),(R u71 Z745 71)⟩,⟨Z1603,(R Z5029 u45 45),Z1603,Z1603⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z5739 u53 53) u117 117),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3689,Z6790,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z6817,(R u65 Z21 65)⟩,⟨Z783,(R Z4559 u45 45),(R Z7444 u28 28),Z783⟩,⟨(R u1 Z1672 1),(R (R Z5051 u53 53) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2453 u107 107),(R Z5762 u45 45),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z269,(R Z4022 u76 76),(R Z6922 u28 28),Z269⟩,⟨(R u84 Z1004 84),(R (R Z4711 u53 53) u117 117),Z7670,(R u84 Z1004 84)⟩,⟨Z1823,(R Z5387 u107 107),Z1823,Z1823⟩,⟨Z2680,Z5838,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z424 65),(R Z4260 u29 29),Z7071,(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R Z4839 u76 76),(R Z7828 u116 116),(R Z1207 u20 20)⟩,⟨(R u7 Z1995 7),(R (R (R Z5547 u29 29) u53 53) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3258 u125 125) u128 128),(R u61 Z6299 61),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z635,(R (R Z4391 u29 29) u45 45),Z7211,Z635⟩,⟨(R u84 Z1425 84),(R Z4944 u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z5648 u53 53) u117 117),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3521,Z6739,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R Z6844 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R Z4600 u107 107),Z7470,(R u65 Z840 65)⟩,⟨Z1729,(R Z5267 u63 63),Z1729,Z1729⟩,⟨(R u110 Z2491 110),(R (R Z5783 u53 53) u117 117),(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨(R u7 Z314 7),Z4058,Z6955,(R u7 Z314 7)⟩,⟨(R Z1072 u117 117),(R (R Z4742 u76 76) u107 107),(R (R Z7739 u28 28) u116 116),(R Z1072 u117 117)⟩,⟨Z1845,(R (R Z5408 u53 53) u117 117),Z1845,Z1845⟩,⟨Z2869,(R (R Z5858 u53 53) u117 117),Z2869,Z2869⟩⟩,⟨⟨Z461,(R Z4284 u45 45),Z7103,Z461⟩,⟨Z1232,(R (R (R Z4864 u53 53) u76 76) u117 117),Z1232,Z1232⟩,⟨Z2042,(R Z5572 u29 29),Z2042,Z2042⟩,⟨Z3351,(R u61 Z6451 61),Z3351,Z3351⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4419 u29 29) u63 63),(R Z7253 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z4986,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2256,(R (R Z5686 u45 45) u63 63),Z2256,Z2256⟩,⟨Z3574,Z6755,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3895 u76 76),Z6866,(R u65 Z70 65)⟩,⟨Z899,(R (R (R Z4636 u45 45) u53 53) u117 117),(R Z7550 u116 116),Z899⟩,⟨Z1755,(R (R Z5299 u53 53) u117 117),Z1755,Z1755⟩,⟨Z2596,(R Z5800 u107 107),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z332 71),(R Z4091 u45 45),(R Z7020 u116 116),(R u71 Z332 71)⟩,⟨(R Z1125 u118 118),(R Z4777 u76 76),(R Z7763 u28 28),(R Z1125 u118 118)⟩,⟨Z1871,Z5449,Z1871,Z1871⟩,⟨(R (R Z2928 u118 118) u128 128),(R u61 Z5971 61),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z499,(R Z4312 u63 63),Z7139,Z499⟩,⟨Z1317,(R (R Z4880 u45 45) u76 76),Z1317,Z1317⟩,⟨Z2073,(R Z5597 u63 63),Z2073,Z2073⟩,⟨Z3390,(R u61 (R Z6567 u28 28) 61),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4454 u53 53) u117 117),Z7275,(R u7 Z714 7)⟩,⟨Z1588,Z5014,Z1588,Z1588⟩,⟨(R Z2294 u76 76),Z5705,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3645,(R Z6777 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z3998 u76 76),Z6886,(R Z166 u20 20)⟩,⟨(R Z940 u20 20),Z4683,(R Z7616 u116 116),(R Z940 u20 20)⟩,⟨Z1788,(R (R Z5359 u53 53) u117 117),Z1788,Z1788⟩,⟨Z2658,(R Z5820 u45 45),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z364 71),Z4194,Z7049,(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R (R Z4816 u29 29) u76 76),(R Z7801 u116 116),(R u71 Z1163 71)⟩,⟨Z1951,(R (R Z5504 u53 53) u117 117),Z1951,Z1951⟩,⟨(R Z3069 u107 107),(R u61 Z6179 61),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z553,Z4352,Z7163,Z553⟩,⟨Z1372,(R (R Z4897 u63 63) u76 76),Z1372,Z1372⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z5629 u45 45),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3454,Z6720,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z751 71),Z4502,Z7303,(R u71 Z751 71)⟩,⟨Z1614,(R Z5033 u45 45),Z1614,Z1614⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5744,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3707,Z6794,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,Z6803,(R u1 Z5 1)⟩,⟨Z765,Z4514,(R Z7381 u116 116),Z765⟩,⟨Z1638,(R (R Z5038 u53 53) u117 117),Z1638,Z1638⟩,⟨(R Z2426 u63 63),Z5750,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z194,(R Z4007 u76 76),Z6894,Z194⟩,⟨(R u84 Z947 84),(R Z4691 u63 63),Z7627,(R u84 Z947 84)⟩,⟨Z1797,(R Z5372 u63 63),Z1797,Z1797⟩,⟨(R Z2663 u116 116),(R Z5826 u45 45),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4230,Z7056,(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R (R Z4824 u29 29) u76 76),(R Z7813 u116 116),(R u71 Z1172 71)⟩,⟨Z1963,(R (R (R Z5517 u29 29) u53 53) u117 117),Z1963,Z1963⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R u61 Z6199 61),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z564,Z4364,Z7188,Z564⟩,⟨Z1384,(R (R Z4902 u63 63) u76 76),Z1384,Z1384⟩,⟨Z2164,(R Z5637 u63 63),Z2164,Z2164⟩,⟨Z3471,Z6727,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,Z6826,(R u65 Z26 65)⟩,⟨Z804,(R (R Z4575 u53 53) u117 117),(R Z7449 u28 28),Z804⟩,⟨(R u65 Z1698 65),(R (R Z5204 u53 53) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z5769,Z2472,Z2472⟩⟩,⟨⟨Z289,(R Z4030 u76 76),Z6928,Z289⟩,⟨(R u84 Z1017 84),Z4722,(R (R Z7695 u28 28) u116 116),(R u84 Z1017 84)⟩,⟨Z1828,(R Z5395 u45 45),Z1828,Z1828⟩,⟨(R Z2692 u20 20),Z5844,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z436,Z4268,Z7077,Z436⟩,⟨(R u84 Z1215 84),(R Z4847 u76 76),(R Z7840 u116 116),(R u84 Z1215 84)⟩,⟨(R u71 Z2012 71),(R (R Z5556 u29 29) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3318,(R (R u61 Z6343 61) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z646,(R Z4404 u29 29),Z7223,Z646⟩,⟨(R u84 Z1435 84),Z4950,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2245,Z5661,Z2245,Z2245⟩,⟨Z3545,Z6744,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,Z6852,(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R Z4610 u107 107),(R Z7481 u116 116),(R u65 Z854 65)⟩,⟨Z1739,(R Z5276 u63 63),Z1739,Z1739⟩,⟨(R u121 Z2535 121),(R (R Z5789 u45 45) u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4072,Z6988,(R u71 Z320 71)⟩,⟨Z1077,(R (R (R Z4747 u53 53) u76 76) u117 117),(R Z7749 u28 28),Z1077⟩,⟨Z1853,(R (R (R Z5414 u53 53) u63 63) u117 117),Z1853,Z1853⟩,⟨Z2876,(R (R Z5863 u53 53) u117 117),Z2876,Z2876⟩⟩,⟨⟨Z483,Z4293,Z7114,Z483⟩,⟨(R u121 Z1274 121),(R (R Z4869 u76 76) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2053,(R Z5578 u29 29),Z2053,Z2053⟩,⟨Z3359,(R u61 (R Z6495 u28 28) 61),Z3359,Z3359⟩⟩,⟨⟨Z680,Z4430,Z7261,Z680⟩,⟨(R (R Z1576 u29 29) u63 63),Z4992,(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨Z2261,(R (R Z5694 u53 53) u117 117),Z2261,Z2261⟩,⟨Z3610,Z6760,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,Z6871,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),(R (R Z4647 u45 45) u63 63),(R Z7592 u28 28),(R u84 Z905 84)⟩,⟨Z1761,(R Z5319 u45 45),Z1761,Z1761⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z5807 u53 53) u107 107) u117 117),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z4099,Z7037,(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z4787 u76 76),Z7777,(R u7 Z1132 7)⟩,⟨(R Z1921 u117 117),(R (R Z5469 u53 53) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2957 121),(R u61 (R Z6063 u28 28) 61),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,Z4322,Z7148,Z519⟩,⟨(R Z1338 u122 122),(R Z4886 u76 76),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2078,Z5612,Z2078,Z2078⟩,⟨Z3428,(R u61 Z6675 61),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),(R Z4466 u63 63),Z7284,(R u7 Z723 7)⟩,⟨Z1594,Z5019,Z1594,Z1594⟩,⟨Z2336,(R (R Z5724 u63 63) u107 107),Z2336,Z2336⟩,⟨Z3663,(R Z6783 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,Z6810,(R u1 Z14 1)⟩,⟨Z774,Z4530,(R Z7413 u28 28),Z774⟩,⟨(R (R Z1655 u94 94) u128 128),Z5042,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2437,(R Z5755 u107 107),Z2437,Z2437⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4012 u76 76),Z6902,(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R (R Z4696 u53 53) u117 117),Z7636,Z958⟩,⟨(R Z1816 u107 107),(R (R Z5378 u53 53) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2668,(R (R Z5831 u45 45) u63 63),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),Z4246,Z7061,(R u1 Z389 1)⟩,⟨Z1184,(R (R Z4830 u45 45) u76 76),Z7820,Z1184⟩,⟨Z1977,(R (R Z5531 u29 29) u63 63),Z1977,Z1977⟩,⟨(R (R Z3120 u122 122) u128 128),(R u61 Z6231 61),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4374 u29 29),Z7193,(R Z572 u28 28)⟩,⟨Z1390,Z4927,Z1390,Z1390⟩,⟨(R u110 Z2180 110),Z5641,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3500,Z6732,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,Z6833,(R u65 Z30 65)⟩,⟨Z808,Z4583,Z7457,Z808⟩,⟨(R u65 Z1704 65),(R (R Z5227 u29 29) u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5774,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z294,(R (R (R Z4036 u53 53) u76 76) u117 117),Z6939,Z294⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4730 u63 63),Z7713,(R (R u84 Z1021 84) u116 116)⟩,⟨Z1832,(R (R Z5399 u53 53) u117 117),Z1832,Z1832⟩,⟨(R Z2850 u63 63),(R (R (R Z5849 u53 53) u63 63) u117 117),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z452,Z4275,(R Z7085 u28 28),Z452⟩,⟨(R u84 Z1221 84),(R Z4857 u76 76),(R Z7849 u116 116),(R u84 Z1221 84)⟩,⟨(R u71 Z2019 71),(R (R Z5563 u29 29) u45 45),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,(R u61 Z6383 61),Z3322,Z3322⟩⟩,⟨⟨Z652,(R Z4410 u29 29),Z7244,Z652⟩,⟨Z1485,(R (R Z4971 u29 29) u45 45),Z1485,Z1485⟩,⟨Z2249,Z5670,Z2249,Z2249⟩,⟨Z3563,Z6748,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,Z6859,(R u65 Z63 65)⟩,⟨Z882,(R Z4616 u107 107),(R Z7488 u116 116),Z882⟩,⟨Z1744,(R Z5283 u107 107),Z1744,Z1744⟩,⟨(R u121 Z2548 121),(R (R Z5793 u45 45) u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4080,Z7005,(R u71 Z325 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4768 u76 76),(R Z7753 u28 28),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1862,(R Z5424 u29 29),Z1862,Z1862⟩,⟨Z2897,(R Z5867 u63 63),Z2897,Z2897⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4300 u53 53) u117 117),(R Z7129 u28 28),(R Z488 u76 76)⟩,⟨(R u121 Z1280 121),(R (R Z4873 u76 76) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2061,(R (R (R (R Z5583 u29 29) u53 53) u63 63) u117 117),Z2061,Z2061⟩,⟨Z3376,(R u61 (R Z6535 u28 28) 61),Z3376,Z3376⟩⟩,⟨⟨(R u110 Z691 110),(R Z4438 u45 45),Z7265,(R u110 Z691 110)⟩,⟨Z1580,(R Z5001 u63 63),Z1580,Z1580⟩,⟨Z2282,(R (R Z5698 u53 53) u117 117),Z2282,Z2282⟩,⟨Z3616,Z6764,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3982 u76 76),(R Z6876 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,(R (R Z4659 u53 53) u117 117),(R Z7596 u28 28),Z910⟩,⟨Z1765,(R (R (R Z5336 u29 29) u53 53) u117 117),Z1765,Z1765⟩,⟨Z2623,(R (R (R Z5812 u53 53) u107 107) u117 117),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4107 u53 53) u117 117),Z7041,(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z4793 u76 76),Z7783,(R u7 Z1141 7)⟩,⟨Z1925,(R Z5481 u45 45),Z1925,Z1925⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R u61 Z6111 61),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4334 u107 107),Z7154,(R (R Z543 u76 76) u107 107)⟩,⟨Z1358,(R (R (R Z4890 u53 53) u76 76) u117 117),Z1358,Z1358⟩,⟨(R u121 Z2115 121),(R (R Z5617 u45 45) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3439,Z6713,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z739 71),(R Z4482 u45 45),(R Z7290 u116 116),(R u71 Z739 71)⟩,⟨Z1600,(R Z5024 u107 107),Z1600,Z1600⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5730 u45 45),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3672,Z6787,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z6814,(R u1 Z18 1)⟩,⟨Z778,Z4546,(R Z7421 u116 116),Z778⟩,⟨Z1659,(R (R Z5047 u53 53) u117 117),Z1659,Z1659⟩,⟨(R Z2449 u107 107),(R Z5759 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4018 u45 45) u76 76),Z6913,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),(R Z4706 u63 63),(R (R Z7650 u28 28) u116 116),(R u84 Z999 84)⟩,⟨Z1820,(R (R Z5382 u45 45) u107 107),Z1820,Z1820⟩,⟨Z2674,(R Z5835 u45 45),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z418 65),Z4256,Z7068,(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),(R Z4835 u76 76),Z7824,(R Z1203 u20 20)⟩,⟨(R u7 Z1990 7),(R Z5539 u29 29),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3255,(R u61 (R Z6255 u28 28) 61),Z3255,Z3255⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4386 u29 29) u107 107),Z7199,(R (R Z625 u29 29) u45 45)⟩,⟨Z1421,Z4935,Z1421,Z1421⟩,⟨Z2198,Z5645,Z2198,Z2198⟩,⟨Z3506,Z6736,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z6840 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R (R Z4591 u45 45) u107 107),(R Z7466 u116 116),(R u1 Z814 1)⟩,⟨Z1723,Z5245,Z1723,Z1723⟩,⟨Z2485,(R (R Z5779 u53 53) u117 117),Z2485,Z2485⟩⟩,⟨⟨Z298,(R (R Z4046 u63 63) u76 76),Z6943,Z298⟩,⟨Z1051,(R Z4738 u76 76),(R Z7728 u116 116),Z1051⟩,⟨Z1836,(R (R Z5404 u53 53) u117 117),Z1836,Z1836⟩,⟨Z2859,Z5855,Z2859,Z2859⟩⟩,⟨⟨Z456,(R Z4280 u107 107),(R Z7093 u116 116),Z456⟩,⟨(R u84 Z1226 84),(R Z4861 u76 76),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2030,(R Z5567 u29 29),Z2030,Z2030⟩,⟨Z3335,(R u61 Z6415 61),Z3335,Z3335⟩⟩,⟨⟨Z663,(R Z4415 u29 29),(R Z7249 u28 28),Z663⟩,⟨(R (R Z1496 u94 94) u125 125),Z4981,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2253,(R (R (R Z5683 u45 45) u53 53) u117 117),Z2253,Z2253⟩,⟨Z3569,Z6752,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,Z6863,(R u65 Z67 65)⟩,⟨(R u84 Z892 84),(R Z4627 u45 45),(R (R Z7529 u28 28) u116 116),(R u84 Z892 84)⟩,⟨Z1752,Z5296,Z1752,Z1752⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z5797 u107 107),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4086 u107 107),Z7017,(R u71 Z329 71)⟩,⟨Z1108,(R Z4774 u76 76),(R Z7760 u28 28),Z1108⟩,⟨(R Z1868 u116 116),(R Z5435 u45 45),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2914,(R (R (R Z5871 u53 53) u63 63) u117 117),Z2914,Z2914⟩⟩,⟨⟨(R Z492 u76 76),Z4308,(R Z7133 u28 28),(R Z492 u76 76)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z4877 u45 45) u76 76),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2068,Z5591,Z2068,Z2068⟩,⟨Z3384,(R u61 (R Z6555 u28 28) 61),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),Z4446,Z7272,(R u7 Z707 7)⟩,⟨Z1584,(R Z5011 u63 63),Z1584,Z1584⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5702 u53 53) u117 117),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3633,Z6768,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z163,(R Z3990 u76 76),(R Z6883 u116 116),Z163⟩,⟨Z932,(R (R Z4678 u53 53) u117 117),Z7613,Z932⟩,⟨Z1779,(R (R Z5348 u53 53) u117 117),Z1779,Z1779⟩,⟨Z2652,(R Z5817 u45 45),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z361 71),(R Z4118 u63 63),Z7046,(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z4797 u76 76),Z7798,(R u7 Z1148 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5485 u45 45),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3055 121),(R u61 Z6151 61),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z548,Z4346,Z7160,Z548⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z4894 u53 53) u76 76) u117 117),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2128 121),(R Z5625 u45 45),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3447,Z6717,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),Z4494,Z7299,(R u71 Z746 71)⟩,⟨Z1604,(R Z5030 u45 45),Z1604,Z1604⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5740,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3691,(R Z6791 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,Z6818,(R u65 Z22 65)⟩,⟨Z787,Z4562,(R Z7445 u28 28),Z787⟩,⟨(R u65 Z1689 65),(R (R Z5052 u53 53) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R (R (R Z5764 u45 45) u53 53) u117 117),Z2454,Z2454⟩⟩,⟨⟨Z270,(R Z4023 u76 76),Z6924,Z270⟩,⟨(R u84 Z1007 84),(R (R Z4714 u53 53) u117 117),(R Z7676 u116 116),(R u84 Z1007 84)⟩,⟨Z1824,(R Z5391 u45 45),Z1824,Z1824⟩,⟨Z2683,(R (R Z5839 u53 53) u117 117),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z427 65),Z4262,(R Z7072 u28 28),(R u65 Z427 65)⟩,⟨(R Z1208 u20 20),(R (R Z4840 u76 76) u107 107),(R Z7830 u116 116),(R Z1208 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5548 u29 29),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3259 u125 125) u128 128),(R u61 Z6307 61),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z637,(R (R Z4392 u29 29) u45 45),(R Z7213 u116 116),Z637⟩,⟨Z1427,Z4946,Z1427,Z1427⟩,⟨(R (R Z2213 u41 41) u59 59),(R (R (R Z5649 u53 53) u63 63) u117 117),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3524,Z6740,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R Z6845 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z4602 u107 107),Z7471,(R u65 Z843 65)⟩,⟨Z1732,(R Z5269 u45 45),Z1732,Z1732⟩,⟨(R u110 Z2493 110),(R (R Z5784 u53 53) u117 117),(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u7 Z316 7),Z4060,(R Z6957 u116 116),(R u7 Z316 7)⟩,⟨(R Z1073 u117 117),(R (R Z4743 u45 45) u76 76),(R Z7741 u28 28),(R Z1073 u117 117)⟩,⟨Z1846,Z5409,Z1846,Z1846⟩,⟨(R Z2872 u117 117),(R (R (R Z5859 u53 53) u63 63) u117 117),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨Z462,Z4286,Z7104,Z462⟩,⟨(R u121 Z1265 121),(R Z4865 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2044,(R (R (R Z5573 u29 29) u53 53) u117 117),Z2044,Z2044⟩,⟨Z3352,(R u61 (R Z6455 u28 28) 61),Z3352,Z3352⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4420 u29 29) u63 63),(R Z7254 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,(R (R Z4987 u53 53) u117 117),Z1553,Z1553⟩,⟨Z2257,(R (R Z5689 u53 53) u117 117),Z2257,Z2257⟩,⟨Z3575,Z6756,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3899,(R Z6867 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R Z4640 u45 45),(R Z7562 u116 116),(R u84 Z901 84)⟩,⟨Z1757,Z5304,Z1757,Z1757⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z5801 u63 63) u107 107),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4092 u45 45),Z7024,(R u71 Z333 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4779 u76 76),(R (R Z7764 u28 28) u116 116),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1893 u45 45),(R (R Z5450 u53 53) u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2929 u116 116) u128 128),(R u61 Z6003 61),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z503,(R Z4314 u29 29),Z7141,Z503⟩,⟨Z1322,(R (R (R Z4882 u45 45) u63 63) u76 76),Z1322,Z1322⟩,⟨Z2074,(R (R Z5604 u53 53) u117 117),Z2074,Z2074⟩,⟨Z3413,(R u61 Z6583 61),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4455 u53 53) u117 117),(R Z7276 u116 116),(R u7 Z716 7)⟩,⟨Z1589,Z5015,Z1589,Z1589⟩,⟨(R u110 Z2325 110),(R Z5709 u45 45),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3647,Z6779,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3999 u76 76),Z6888,(R u84 Z179 84)⟩,⟨(R Z941 u20 20),Z4686,(R Z7621 u116 116),(R Z941 u20 20)⟩,⟨Z1790,Z5360,Z1790,Z1790⟩,⟨Z2659,(R (R Z5822 u45 45) u63 63),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z365 71),Z4196,Z7050,(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z4818 u29 29) u45 45) u76 76),Z7808,(R u71 Z1165 71)⟩,⟨(R u110 Z1952 110),(R (R (R Z5505 u53 53) u63 63) u117 117),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3071,(R u61 Z6183 61),Z3071,Z3071⟩⟩,⟨⟨Z555,(R (R Z4354 u53 53) u117 117),(R Z7165 u116 116),Z555⟩,⟨Z1373,(R (R (R Z4898 u53 53) u76 76) u117 117),Z1373,Z1373⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z5633,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3456,Z6723,Z3456,Z3456⟩⟩,⟨⟨Z754,Z4506,(R Z7358 u28 28),Z754⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5034 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u110 Z2396 110),Z5745,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3708,Z6795,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,Z6806,(R u1 Z6 1)⟩,⟨Z768,(R Z4519 u107 107),(R Z7393 u116 116),Z768⟩,⟨Z1640,Z5039,Z1640,Z1640⟩,⟨(R (R Z2427 u45 45) u63 63),(R Z5752 u63 63),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4008 u76 76),Z6895,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R Z4692 u63 63),(R Z7628 u116 116),(R u84 Z948 84)⟩,⟨(R Z1813 u107 107),(R Z5374 u45 45),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2664 u116 116),(R (R Z5827 u45 45) u63 63),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4232,(R Z7058 u28 28),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z4825 u29 29) u63 63) u76 76),(R Z7815 u116 116),(R u71 Z1174 71)⟩,⟨(R u110 Z1965 110),(R Z5526 u29 29),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3107,(R u61 Z6215 61),Z3107,Z3107⟩⟩,⟨⟨(R Z569 u28 28),(R Z4365 u63 63),Z7189,(R Z569 u28 28)⟩,⟨Z1385,(R (R Z4903 u63 63) u76 76),Z1385,Z1385⟩,⟨(R u110 Z2173 110),Z5638,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3472,Z6728,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,Z6828,(R u65 Z27 65)⟩,⟨(R Z805 u76 76),(R (R Z4576 u53 53) u117 117),(R Z7450 u28 28),(R Z805 u76 76)⟩,⟨(R u65 Z1700 65),Z5206,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5770 u53 53) u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z290,(R Z4032 u76 76),Z6934,Z290⟩,⟨(R (R u84 Z1018 84) u116 116),Z4724,Z7698,(R (R u84 Z1018 84) u116 116)⟩,⟨Z1829,(R (R Z5396 u45 45) u63 63),Z1829,Z1829⟩,⟨Z2825,(R Z5846 u63 63),Z2825,Z2825⟩⟩,⟨⟨Z440,Z4270,Z7078,Z440⟩,⟨Z1217,(R (R Z4848 u63 63) u76 76),(R Z7842 u116 116),Z1217⟩,⟨(R u71 Z2013 71),(R (R (R Z5558 u29 29) u63 63) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3319,(R u61 Z6347 61),Z3319,Z3319⟩⟩,⟨⟨Z647,(R (R (R Z4406 u29 29) u53 53) u117 117),Z7224,Z647⟩,⟨(R u84 Z1438 84),(R Z4951 u63 63),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2246,(R Z5663 u107 107),Z2246,Z2246⟩,⟨Z3546,Z6745,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,Z6853,(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z4612 u107 107),Z7483,(R u65 Z856 65)⟩,⟨Z1740,(R (R Z5277 u45 45) u107 107),Z1740,Z1740⟩,⟨(R u121 Z2541 121),(R (R Z5790 u45 45) u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4074,(R Z6994 u28 28),(R u71 Z321 71)⟩,⟨Z1079,(R Z4748 u76 76),(R Z7750 u28 28),Z1079⟩,⟨Z1855,(R Z5416 u63 63),Z1855,Z1855⟩,⟨(R Z2877 u117 117),(R (R Z5864 u53 53) u117 117),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z485,Z4294,(R Z7118 u28 28),Z485⟩,⟨(R u121 Z1276 121),(R (R Z4870 u76 76) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2055,(R (R Z5580 u29 29) u63 63),Z2055,Z2055⟩,⟨Z3372,(R u61 Z6499 61),Z3372,Z3372⟩⟩,⟨⟨Z683,Z4432,Z7262,Z683⟩,⟨(R (R Z1577 u29 29) u63 63),Z4995,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2262,Z5695,Z2262,Z2262⟩,⟨Z3611,Z6761,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3971 u63 63),(R Z6872 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),Z4650,(R Z7593 u28 28),(R u84 Z906 84)⟩,⟨Z1762,(R (R Z5323 u53 53) u117 117),Z1762,Z1762⟩,⟨Z2613,(R Z5808 u107 107),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),Z4100,Z7038,(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R (R Z4790 u76 76) u107 107),Z7778,(R u7 Z1135 7)⟩,⟨(R Z1922 u117 117),(R Z5472 u63 63),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),(R u61 Z6087 61),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z531,Z4326,(R Z7150 u116 116),Z531⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z4887 u76 76),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2080,(R (R Z5613 u53 53) u117 117),Z2080,Z2080⟩,⟨Z3430,(R (R u61 Z6683 61) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),Z4470,(R Z7285 u116 116),(R u7 Z725 7)⟩,⟨Z1595,(R Z5020 u63 63),Z1595,Z1595⟩,⟨(R Z2347 u125 125),(R Z5725 u45 45),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3665,Z6784,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3724,Z6811,(R u1 Z15 1)⟩,⟨Z775,Z4532,Z7416,Z775⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5043 u53 53) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2441,(R Z5756 u107 107),Z2441,Z2441⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4014 u76 76) u107 107),Z6906,(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z4698,Z7639,Z969⟩,⟨(R Z1817 u107 107),Z5379,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2669,(R (R (R Z5832 u45 45) u53 53) u117 117),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z392 1),Z4248,Z7062,(R u1 Z392 1)⟩,⟨Z1191,(R Z4831 u76 76),(R Z7821 u116 116),Z1191⟩,⟨(R u7 Z1984 7),(R Z5532 u29 29),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3121 u116 116) u122 122),(R u61 Z6239 61),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z599,(R Z4376 u29 29),Z7195,Z599⟩,⟨Z1391,(R Z4929 u45 45),Z1391,Z1391⟩,⟨(R Z2186 u122 122),(R Z5642 u63 63),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3501,Z6733,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z6834,(R u65 Z31 65)⟩,⟨(R Z809 u76 76),(R Z4586 u63 63),Z7461,(R Z809 u76 76)⟩,⟨Z1706,(R (R (R Z5231 u29 29) u53 53) u117 117),Z1706,Z1706⟩,⟨(R u110 Z2481 110),(R (R Z5775 u53 53) u117 117),(R u110 Z2481 110),(R u110 Z2481 110)⟩⟩,⟨⟨Z295,(R Z4038 u76 76),Z6940,Z295⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4731 u63 63),Z7714,(R (R u84 Z1022 84) u116 116)⟩,⟨Z1833,Z5400,Z1833,Z1833⟩,⟨Z2856,Z5850,Z2856,Z2856⟩⟩,⟨⟨Z453,Z4276,Z7089,Z453⟩,⟨Z1223,(R (R Z4858 u63 63) u76 76),(R Z7851 u116 116),Z1223⟩,⟨(R u71 Z2021 71),(R (R Z5564 u29 29) u45 45),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,(R u61 Z6399 61),Z3326,Z3326⟩⟩,⟨⟨Z653,(R Z4411 u29 29),Z7245,Z653⟩,⟨Z1487,(R (R (R Z4975 u29 29) u53 53) u117 117),Z1487,Z1487⟩,⟨Z2250,(R Z5673 u107 107),Z2250,Z2250⟩,⟨Z3564,Z6749,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,Z6860,(R u65 Z64 65)⟩,⟨Z884,(R (R Z4618 u63 63) u107 107),Z7508,Z884⟩,⟨Z1746,(R Z5285 u45 45),Z1746,Z1746⟩,⟨(R Z2556 u117 117),(R (R Z5794 u45 45) u107 107),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4082,Z7009,(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4771 u76 76),(R Z7755 u28 28),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1865 u116 116),(R Z5425 u29 29),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5868 u63 63),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z489 u76 76),Z4304,(R Z7130 u28 28),(R Z489 u76 76)⟩,⟨Z1282,(R (R Z4874 u76 76) u107 107),Z1282,Z1282⟩,⟨Z2062,(R Z5584 u29 29),Z2062,Z2062⟩,⟨Z3378,(R u61 (R Z6539 u28 28) 61),Z3378,Z3378⟩⟩,⟨⟨(R u110 Z693 110),(R Z4439 u45 45),Z7267,(R u110 Z693 110)⟩,⟨Z1581,Z5002,Z1581,Z1581⟩,⟨Z2285,Z5699,Z2285,Z2285⟩,⟨Z3618,Z6765,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3984 u76 76),Z6878,(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,Z4666,Z7601,Z915⟩,⟨Z1767,(R Z5337 u29 29),Z1767,Z1767⟩,⟨Z2632,(R (R (R (R Z5813 u53 53) u63 63) u107 107) u117 117),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),Z4110,Z7042,(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R Z4794 u76 76),(R Z7789 u116 116),(R u7 Z1143 7)⟩,⟨Z1928,(R Z5482 u45 45),Z1928,Z1928⟩,⟨(R u121 Z3045 121),(R u61 Z6115 61),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4338 u45 45),Z7155,(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z4891 u76 76),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R u121 Z2117 121),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3441,Z6714,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),(R Z4484 u45 45),(R Z7292 u116 116),(R u71 Z740 71)⟩,⟨Z1601,(R (R (R Z5025 u53 53) u107 107) u117 117),Z1601,Z1601⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5736,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3674,Z6788,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,Z6815,(R u65 Z19 65)⟩,⟨Z779,(R Z4554 u107 107),Z7427,Z779⟩,⟨(R u1 Z1663 1),Z5048,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u107 107),(R (R Z5760 u63 63) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z267,(R (R Z4019 u45 45) u76 76),(R Z6915 u116 116),Z267⟩,⟨(R u84 Z1001 84),(R Z4708 u63 63),Z7660,(R u84 Z1001 84)⟩,⟨Z1821,(R Z5383 u107 107),Z1821,Z1821⟩,⟨Z2677,(R (R Z5836 u45 45) u63 63),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z421 65),(R Z4258 u29 29),Z7069,(R u65 Z421 65)⟩,⟨(R Z1204 u20 20),(R Z4836 u76 76),(R Z7825 u116 116),(R Z1204 u20 20)⟩,⟨(R u7 Z1992 7),(R Z5544 u29 29),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3256,(R u61 Z6275 61),Z3256,Z3256⟩⟩,⟨⟨Z628,(R (R Z4388 u29 29) u107 107),(R Z7200 u116 116),Z628⟩,⟨(R u84 Z1422 84),(R Z4936 u63 63),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2207,(R Z5646 u63 63),Z2207,Z2207⟩,⟨Z3517,Z6737,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3800,(R Z6841 u28 28),Z35⟩,⟨(R u1 Z817 1),(R Z4594 u107 107),Z7468,(R u1 Z817 1)⟩,⟨Z1724,Z5256,Z1724,Z1724⟩,⟨Z2487,Z5780,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4048 u63 63) u76 76),Z6951,(R u7 Z309 7)⟩,⟨Z1054,(R Z4739 u76 76),(R Z7736 u28 28),Z1054⟩,⟨Z1837,Z5405,Z1837,Z1837⟩,⟨Z2860,(R Z5856 u63 63),Z2860,Z2860⟩⟩,⟨⟨Z459,(R Z4282 u45 45),(R Z7097 u28 28),Z459⟩,⟨(R u84 Z1227 84),(R Z4862 u76 76),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2032,(R (R (R Z5568 u29 29) u53 53) u117 117),Z2032,Z2032⟩,⟨Z3337,(R u61 Z6431 61),Z3337,Z3337⟩⟩,⟨⟨(R Z673 u30 30),(R Z4416 u29 29),(R Z7250 u28 28),(R Z673 u30 30)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4982 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2254,(R Z5684 u45 45),Z2254,Z2254⟩,⟨Z3570,Z6753,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z6864,(R u65 Z68 65)⟩,⟨(R u84 Z894 84),(R Z4628 u45 45),Z7547,(R u84 Z894 84)⟩,⟨Z1753,(R Z5297 u63 63),Z1753,Z1753⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z5798 u53 53) u107 107) u117 117),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4088 u107 107),Z7018,(R u71 Z330 71)⟩,⟨Z1114,(R (R Z4775 u76 76) u107 107),(R (R Z7761 u28 28) u116 116),Z1114⟩,⟨(R Z1869 u116 116),(R (R Z5439 u53 53) u117 117),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z5872 u63 63),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z493,(R Z4310 u63 63),(R Z7134 u28 28),Z493⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z4878 u45 45) u76 76),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2069,Z5592,Z2069,Z2069⟩,⟨Z3385,(R u61 (R Z6559 u28 28) 61),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),Z4450,Z7273,(R u7 Z710 7)⟩,⟨Z1585,(R Z5012 u107 107),Z1585,Z1585⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5703 u53 53) u117 117),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3642,Z6772,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3994 u29 29) u76 76),Z6884,(R Z164 u20 20)⟩,⟨Z935,(R (R Z4679 u53 53) u117 117),Z7614,Z935⟩,⟨Z1782,Z5353,Z1782,Z1782⟩,⟨Z2655,(R Z5818 u45 45),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z362 71),(R Z4119 u63 63),Z7047,(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R (R Z4798 u63 63) u76 76),Z7799,(R u7 Z1149 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5495 u53 53) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3057 121),(R u61 Z6155 61),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z550,Z4348,(R Z7161 u116 116),Z550⟩,⟨Z1369,(R Z4895 u76 76),Z1369,Z1369⟩,⟨(R Z2131 u107 107),(R Z5626 u45 45),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3449,Z6718,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4498 u53 53) u117 117),Z7300,(R u71 Z748 71)⟩,⟨Z1605,(R Z5031 u45 45),Z1605,Z1605⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5741,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3694,Z6792,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z6821,(R u65 Z23 65)⟩,⟨Z794,Z4566,(R Z7446 u28 28),Z794⟩,⟨(R u65 Z1692 65),(R (R (R Z5053 u53 53) u63 63) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,(R Z5765 u45 45),Z2459,Z2459⟩⟩,⟨⟨Z284,(R Z4024 u76 76),Z6925,Z284⟩,⟨(R u84 Z1008 84),(R (R Z4716 u53 53) u117 117),(R Z7683 u116 116),(R u84 Z1008 84)⟩,⟨Z1825,(R Z5392 u45 45),Z1825,Z1825⟩,⟨(R Z2688 u20 20),Z5840,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u65 Z428 65),Z4263,Z7074,(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R (R Z4841 u45 45) u76 76),Z7831,(R u84 Z1209 84)⟩,⟨(R u7 Z1997 7),(R (R Z5550 u29 29) u63 63),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3260 u125 125) u128 128),(R u61 (R Z6311 u28 28) 61),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z638,(R Z4396 u29 29),(R Z7217 u28 28),Z638⟩,⟨(R u84 Z1429 84),Z4947,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2242,Z5650,Z2242,Z2242⟩,⟨Z3528,Z6741,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R (R Z6846 u28 28) u116 116),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z4604 u107 107),(R Z7472 u116 116),(R u65 Z845 65)⟩,⟨Z1734,Z5270,Z1734,Z1734⟩,⟨(R u110 Z2495 110),(R (R (R Z5785 u53 53) u63 63) u117 117),(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u7 Z317 7),Z4062,Z6967,(R u7 Z317 7)⟩,⟨(R Z1074 u117 117),(R Z4744 u76 76),(R Z7743 u28 28),(R Z1074 u117 117)⟩,⟨Z1848,(R Z5411 u63 63),Z1848,Z1848⟩,⟨(R Z2873 u117 117),Z5860,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨Z472,Z4288,(R Z7105 u116 116),Z472⟩,⟨(R u121 Z1268 121),(R Z4866 u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2047,(R Z5574 u29 29),Z2047,Z2047⟩,⟨Z3353,(R u61 Z6459 61),Z3353,Z3353⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4422,(R (R Z7255 u28 28) u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1558,Z4988,Z1558,Z1558⟩,⟨Z2258,Z5691,Z2258,Z2258⟩,⟨Z3579,Z6757,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3915,Z6868,Z88⟩,⟨(R u84 Z902 84),(R Z4643 u45 45),(R Z7564 u116 116),(R u84 Z902 84)⟩,⟨Z1758,(R (R Z5308 u53 53) u117 117),Z1758,Z1758⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5802 u107 107),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z334,Z4094,(R Z7025 u116 116),Z334⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z4780 u53 53) u76 76) u117 117),(R Z7765 u28 28),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z1897 u45 45) u53 53),(R (R Z5460 u53 53) u117 117),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R u61 Z6023 61) u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z509,(R Z4316 u29 29),Z7145,Z509⟩,⟨Z1328,(R Z4883 u76 76),Z1328,Z1328⟩,⟨Z2075,Z5606,Z2075,Z2075⟩,⟨Z3422,(R u61 Z6599 61),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),Z4458,Z7277,(R u7 Z719 7)⟩,⟨Z1590,Z5016,Z1590,Z1590⟩,⟨(R u110 Z2326 110),(R (R Z5713 u53 53) u117 117),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3649,Z6780,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4000 u76 76),Z6889,(R u84 Z183 84)⟩,⟨(R Z942 u20 20),Z4688,Z7622,(R Z942 u20 20)⟩,⟨Z1791,Z5361,Z1791,Z1791⟩,⟨(R Z2660 u116 116),(R Z5823 u45 45),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4200 u29 29),(R Z7051 u116 116),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R Z4820 u29 29) u76 76),Z7809,(R u71 Z1167 71)⟩,⟨Z1954,(R (R Z5513 u29 29) u45 45),Z1954,Z1954⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R u61 Z6187 61),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z557,Z4360,(R Z7168 u116 116),Z557⟩,⟨Z1375,(R (R (R Z4899 u53 53) u76 76) u117 117),Z1375,Z1375⟩,⟨(R (R Z2160 u41 41) u58 58),(R (R Z5634 u53 53) u117 117),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3458,Z6724,Z3458,Z3458⟩⟩,⟨⟨Z758,(R Z4509 u63 63),(R (R Z7360 u28 28) u116 116),Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5035 u45 45) u63 63),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R (R Z5747 u53 53) u117 117),Z2401,Z2401⟩,⟨Z3710,Z6799,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,Z6807,(R u1 Z7 1)⟩,⟨Z770,(R Z4520 u107 107),Z7404,Z770⟩,⟨Z1649,Z5040,Z1649,Z1649⟩,⟨Z2430,(R (R Z5753 u45 45) u107 107),Z2430,Z2430⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4010 u76 76),Z6896,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z4694 u53 53) u117 117),(R Z7630 u116 116),(R u84 Z950 84)⟩,⟨Z1814,Z5376,Z1814,Z1814⟩,⟨Z2665,(R (R (R Z5828 u45 45) u53 53) u117 117),Z2665,Z2665⟩⟩,⟨⟨Z386,Z4236,Z7059,Z386⟩,⟨(R u71 Z1175 71),(R Z4828 u76 76),Z7818,(R u71 Z1175 71)⟩,⟨(R u110 Z1968 110),(R (R (R Z5528 u29 29) u53 53) u117 117),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R u61 Z6219 61),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4366 u63 63),Z7191,(R Z570 u28 28)⟩,⟨Z1388,Z4921,Z1388,Z1388⟩,⟨(R u110 Z2175 110),(R (R Z5639 u53 53) u117 117),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3495,(R Z6729 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,Z6831,(R u65 Z28 65)⟩,⟨(R Z806 u76 76),Z4578,(R (R Z7451 u28 28) u116 116),(R Z806 u76 76)⟩,⟨(R u65 Z1701 65),(R Z5207 u63 63),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5771,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z292,(R (R (R Z4034 u53 53) u76 76) u117 117),(R Z6936 u28 28),Z292⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4726 u63 63),Z7701,(R (R u84 Z1019 84) u116 116)⟩,⟨Z1830,Z5397,Z1830,Z1830⟩,⟨Z2831,(R (R Z5847 u53 53) u117 117),Z2831,Z2831⟩⟩,⟨⟨Z444,Z4272,Z7079,Z444⟩,⟨(R u84 Z1219 84),(R (R Z4850 u76 76) u107 107),(R Z7844 u116 116),(R u84 Z1219 84)⟩,⟨(R u71 Z2016 71),(R (R Z5561 u29 29) u45 45),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3320,(R u61 (R Z6363 u28 28) 61),Z3320,Z3320⟩⟩,⟨⟨Z649,(R (R (R Z4407 u29 29) u53 53) u117 117),(R Z7225 u116 116),Z649⟩,⟨(R Z1443 u76 76),(R (R Z4962 u53 53) u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2247,Z5665,Z2247,Z2247⟩,⟨Z3547,(R Z6746 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,Z6856,(R u1 Z45 1)⟩,⟨Z859,(R Z4614 u107 107),(R Z7484 u116 116),Z859⟩,⟨Z1741,(R Z5278 u107 107),Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R (R Z5791 u45 45) u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4078,(R Z6997 u28 28),(R u71 Z322 71)⟩,⟨Z1082,(R Z4749 u76 76),(R Z7751 u28 28),Z1082⟩,⟨Z1857,(R Z5420 u29 29),Z1857,Z1857⟩,⟨Z2878,(R (R (R Z5865 u53 53) u63 63) u117 117),Z2878,Z2878⟩⟩,⟨⟨Z486,(R (R Z4298 u53 53) u117 117),Z7124,Z486⟩,⟨(R u121 Z1277 121),(R (R Z4871 u76 76) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2057,(R (R (R Z5581 u29 29) u53 53) u117 117),Z2057,Z2057⟩,⟨Z3373,(R u61 Z6507 61),Z3373,Z3373⟩⟩,⟨⟨(R u110 Z685 110),(R Z4434 u107 107),(R Z7263 u116 116),(R u110 Z685 110)⟩,⟨(R Z1578 u63 63),(R (R Z4998 u53 53) u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2279,Z5696,Z2279,Z2279⟩,⟨Z3613,(R Z6762 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3974 u76 76),Z6874,(R u71 (R u65 Z115 65) 71)⟩,⟨Z908,Z4654,(R Z7594 u28 28),Z908⟩,⟨Z1763,(R (R Z5332 u29 29) u45 45),Z1763,Z1763⟩,⟨Z2619,(R (R Z5810 u63 63) u107 107),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z339 7),Z4102,Z7039,(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R (R Z4791 u45 45) u76 76),Z7779,(R u7 Z1137 7)⟩,⟨(R Z1923 u117 117),(R (R (R Z5477 u53 53) u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),(R u61 Z6103 61),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4328,Z7152,(R Z540 u76 76)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z4888 u63 63) u76 76),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2081,Z5615,Z2081,Z2081⟩,⟨Z3433,(R u61 Z6687 61),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z733 71),Z4474,Z7287,(R u71 Z733 71)⟩,⟨Z1597,(R (R Z5021 u45 45) u107 107),Z1597,Z1597⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R (R Z5728 u45 45) u53 53) u117 117),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3666,Z6785,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,Z6812,(R u1 Z16 1)⟩,⟨Z776,(R (R Z4539 u53 53) u117 117),Z7419,Z776⟩,⟨(R Z1657 u128 128),Z5044,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2443,(R (R (R Z5757 u53 53) u107 107) u117 117),Z2443,Z2443⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4015 u76 76) u107 107),(R Z6907 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),Z4702,(R Z7645 u28 28),(R u84 Z997 84)⟩,⟨Z1818,Z5380,Z1818,Z1818⟩,⟨Z2671,(R (R (R Z5833 u45 45) u53 53) u117 117),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z398 1),(R Z4252 u63 63),Z7063,(R u1 Z398 1)⟩,⟨Z1196,(R Z4833 u76 76),Z7822,Z1196⟩,⟨(R u7 Z1986 7),(R (R Z5534 u29 29) u45 45),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R u61 Z6247 61),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4383 u29 29),Z7197,(R Z620 u29 29)⟩,⟨Z1392,Z4930,Z1392,Z1392⟩,⟨Z2194,(R (R Z5643 u53 53) u117 117),Z2194,Z2194⟩,⟨Z3503,Z6734,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,Z6835,(R u65 Z32 65)⟩,⟨(R Z810 u76 76),(R Z4587 u63 63),Z7463,(R Z810 u76 76)⟩,⟨Z1712,(R Z5233 u29 29),Z1712,Z1712⟩,⟨(R u110 Z2482 110),Z5777,(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨Z296,(R Z4040 u76 76),Z6941,Z296⟩,⟨(R Z1044 u29 29),(R Z4732 u63 63),Z7715,(R Z1044 u29 29)⟩,⟨Z1834,(R Z5402 u63 63),Z1834,Z1834⟩,⟨Z2857,(R (R Z5853 u53 53) u117 117),Z2857,Z2857⟩⟩,⟨⟨Z454,(R Z4278 u107 107),Z7090,Z454⟩,⟨Z1224,(R (R Z4859 u76 76) u107 107),(R Z7852 u116 116),Z1224⟩,⟨(R u71 Z2022 71),(R (R (R Z5565 u29 29) u45 45) u63 63),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3327,(R u61 Z6407 61),Z3327,Z3327⟩⟩,⟨⟨Z654,(R Z4412 u29 29),(R Z7246 u116 116),Z654⟩,⟨Z1490,(R (R Z4978 u29 29) u63 63),Z1490,Z1490⟩,⟨Z2251,(R (R (R Z5676 u53 53) u107 107) u117 117),Z2251,Z2251⟩,⟨Z3566,Z6750,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R Z6861 u116 116),(R u65 Z65 65)⟩,⟨(R Z887 u20 20),(R Z4623 u45 45),Z7518,(R Z887 u20 20)⟩,⟨Z1749,(R (R (R Z5288 u45 45) u53 53) u117 117),Z1749,Z1749⟩,⟨Z2560,(R (R (R Z5795 u45 45) u63 63) u107 107),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z327 71),Z4083,(R Z7014 u116 116),(R u71 Z327 71)⟩,⟨Z1103,(R Z4772 u76 76),(R (R Z7757 u28 28) u116 116),Z1103⟩,⟨Z1866,(R (R (R Z5427 u29 29) u53 53) u117 117),Z1866,Z1866⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z5869 u53 53) u117 117),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),Z4306,(R Z7131 u28 28),(R Z490 u76 76)⟩,⟨Z1288,(R (R (R Z4875 u63 63) u76 76) u107 107),Z1288,Z1288⟩,⟨Z2064,(R (R Z5585 u29 29) u63 63),Z2064,Z2064⟩,⟨Z3380,(R u61 (R Z6543 u28 28) 61),Z3380,Z3380⟩⟩,⟨⟨(R u110 Z696 110),(R Z4440 u45 45),Z7269,(R u110 Z696 110)⟩,⟨Z1582,Z5005,Z1582,Z1582⟩,⟨(R Z2289 u107 107),Z5700,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3619,Z6766,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,(R Z3986 u76 76),(R Z6879 u116 116),Z141⟩,⟨Z917,Z4667,(R Z7610 u116 116),Z917⟩,⟨Z1770,(R Z5344 u45 45),Z1770,Z1770⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z5814 u107 107),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨(R u7 Z343 7),Z4114,(R Z7043 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z4795 u53 53) u76 76) u117 117),Z7791,(R u7 Z1145 7)⟩,⟨Z1931,(R Z5483 u45 45),Z1931,Z1931⟩,⟨(R u121 Z3046 121),(R u61 (R Z6131 u28 28) 61),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4339 u45 45),(R Z7156 u116 116),(R Z545 u107 107)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z4892 u76 76),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2119 121),(R Z5623 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3443,Z6715,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),Z4486,Z7295,(R u71 Z742 71)⟩,⟨Z1602,(R (R Z5028 u63 63) u107 107),Z1602,Z1602⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5738,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3675,Z6789,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z6816 u116 116),(R u65 Z20 65)⟩,⟨Z780,(R Z4558 u45 45),Z7440,Z780⟩,⟨(R u1 Z1666 1),(R Z5050 u63 63),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2452 u107 107),(R Z5761 u45 45),(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨Z268,(R (R Z4020 u45 45) u76 76),Z6920,Z268⟩,⟨(R u84 Z1002 84),(R (R Z4710 u53 53) u117 117),Z7668,(R u84 Z1002 84)⟩,⟨Z1822,(R (R (R Z5386 u53 53) u107 107) u117 117),Z1822,Z1822⟩,⟨Z2678,(R (R Z5837 u45 45) u63 63),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z422 65),(R Z4259 u29 29),Z7070,(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),(R (R Z4837 u63 63) u76 76),Z7827,(R Z1205 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5546 u29 29),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3257,(R u61 Z6291 61),Z3257,Z3257⟩⟩,⟨⟨Z631,(R (R Z4390 u29 29) u45 45),Z7201,Z631⟩,⟨Z1424,Z4940,Z1424,Z1424⟩,⟨(R (R Z2210 u41 41) u59 59),(R (R Z5647 u53 53) u117 117),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3519,(R Z6738 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R Z6843 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z4598 u107 107),Z7469,(R u1 Z823 1)⟩,⟨Z1726,(R (R Z5264 u53 53) u117 117),Z1726,Z1726⟩,⟨Z2489,(R Z5782 u63 63),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z312 7),Z4056,Z6952,(R u7 Z312 7)⟩,⟨Z1070,(R Z4741 u76 76),(R Z7737 u28 28),Z1070⟩,⟨Z1838,(R Z5407 u63 63),Z1838,Z1838⟩,⟨Z2868,(R (R Z5857 u53 53) u117 117),Z2868,Z2868⟩⟩,⟨⟨Z460,(R Z4283 u45 45),Z7100,Z460⟩,⟨Z1228,(R Z4863 u76 76),Z1228,Z1228⟩,⟨Z2041,(R Z5569 u29 29),Z2041,Z2041⟩,⟨Z3339,(R u61 Z6447 61),Z3339,Z3339⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4418 u29 29) u63 63),(R Z7252 u28 28),(R Z674 u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4983 u45 45),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2255,(R Z5685 u45 45),Z2255,Z2255⟩,⟨Z3572,(R Z6754 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,Z6865,(R u65 Z69 65)⟩,⟨Z897,(R (R (R Z4635 u45 45) u53 53) u117 117),Z7549,Z897⟩,⟨Z1754,Z5298,Z1754,Z1754⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z5799 u107 107),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4090 u45 45),Z7019,(R u71 Z331 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z4776 u45 45) u76 76),(R Z7762 u28 28),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z1870 u116 116),Z5441,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R u61 Z5963 61),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z497,(R Z4311 u63 63),(R (R Z7135 u28 28) u116 116),Z497⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R (R Z4879 u45 45) u53 53) u76 76) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2072,(R (R Z5594 u53 53) u117 117),Z2072,Z2072⟩,⟨Z3388,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),Z4452,Z7274,(R u7 Z713 7)⟩,⟨Z1586,(R Z5013 u45 45),Z1586,Z1586⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R (R Z5704 u53 53) u63 63) u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3644,Z6773,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z3996 u29 29) u76 76),Z6885,(R Z165 u20 20)⟩,⟨(R Z938 u20 20),Z4682,Z7615,(R Z938 u20 20)⟩,⟨Z1787,Z5358,Z1787,Z1787⟩,⟨Z2657,(R (R (R Z5819 u45 45) u53 53) u117 117),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z363 71),(R Z4120 u63 63),Z7048,(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4809 u53 53) u76 76) u117 117),Z7800,(R u71 Z1158 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5498 u63 63),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),(R u61 Z6175 61),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,Z4350,Z7162,Z551⟩,⟨Z1370,(R Z4896 u76 76),Z1370,Z1370⟩,⟨Z2136,(R (R (R Z5628 u45 45) u53 53) u117 117),Z2136,Z2136⟩,⟨Z3452,Z6719,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4500 u53 53) u117 117),Z7302,(R u71 Z749 71)⟩,⟨Z1606,(R (R (R Z5032 u45 45) u53 53) u117 117),Z1606,Z1606⟩,⟨(R u126 (R u110 Z2393 110) 126),(R (R Z5743 u53 53) u117 117),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3696,Z6793,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z6822,(R u65 Z24 65)⟩,⟨Z798,Z4567,(R Z7447 u28 28),Z798⟩,⟨(R u65 Z1694 65),(R Z5056 u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,(R Z5766 u45 45),Z2461,Z2461⟩⟩,⟨⟨Z287,(R Z4026 u76 76),Z6926,Z287⟩,⟨(R u84 Z1010 84),(R (R (R Z4718 u53 53) u63 63) u117 117),(R Z7690 u28 28),(R u84 Z1010 84)⟩,⟨Z1826,(R (R (R Z5393 u45 45) u53 53) u117 117),Z1826,Z1826⟩,⟨(R Z2689 u20 20),(R Z5842 u63 63),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z430 65),Z4264,Z7075,(R u65 Z430 65)⟩,⟨Z1212,(R Z4842 u76 76),Z7834,Z1212⟩,⟨(R u71 Z2007 71),(R (R Z5553 u29 29) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3261 u125 125) u128 128),(R u61 Z6323 61),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z641,(R Z4398 u29 29),Z7218,Z641⟩,⟨(R u84 Z1431 84),(R (R Z4948 u53 53) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2243,(R Z5655 u45 45),Z2243,Z2243⟩,⟨Z3531,Z6742,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z6847 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4606 u53 53) u107 107) u117 117),Z7475,(R u65 Z847 65)⟩,⟨Z1736,(R (R Z5273 u53 53) u117 117),Z1736,Z1736⟩,⟨Z2498,Z5786,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z318 71),Z4064,Z6968,(R u71 Z318 71)⟩,⟨(R Z1075 u117 117),(R Z4745 u76 76),(R Z7744 u28 28),(R Z1075 u117 117)⟩,⟨Z1849,(R (R Z5412 u53 53) u117 117),Z1849,Z1849⟩,⟨(R Z2874 u117 117),(R Z5861 u63 63),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z473,Z4291,(R Z7108 u28 28),Z473⟩,⟨(R u121 Z1270 121),(R (R Z4867 u63 63) u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2050,(R (R Z5576 u29 29) u63 63),Z2050,Z2050⟩,⟨Z3355,(R u61 Z6475 61),Z3355,Z3355⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4424,(R Z7256 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1559,Z4989,Z1559,Z1559⟩,⟨Z2259,(R Z5692 u63 63),Z2259,Z2259⟩,⟨Z3606,Z6758,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3935,Z6869,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),(R Z4644 u45 45),(R Z7568 u28 28),(R u84 Z903 84)⟩,⟨Z1759,(R (R (R Z5309 u53 53) u63 63) u117 117),Z1759,Z1759⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R (R Z5803 u53 53) u107 107) u117 117),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4095,(R Z7032 u116 116),(R u7 Z335 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4782 u76 76),(R (R Z7766 u28 28) u116 116),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1919,(R Z5463 u63 63),Z1919,Z1919⟩,⟨(R u121 Z2955 121),(R u61 Z6031 61),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z514,Z4318,Z7146,Z514⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z4884 u76 76),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2076,(R Z5608 u107 107),Z2076,Z2076⟩,⟨Z3425,(R (R u61 Z6647 61) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),Z4462,Z7280,(R u7 Z720 7)⟩,⟨Z1591,(R (R Z5017 u53 53) u117 117),Z1591,Z1591⟩,⟨(R u110 Z2330 110),Z5715,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3651,Z6781,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4002 u76 76),(R Z6891 u28 28),(R u84 Z186 84)⟩,⟨Z943,(R Z4689 u63 63),Z7624,Z943⟩,⟨Z1792,(R Z5362 u63 63),Z1792,Z1792⟩,⟨(R Z2661 u116 116),(R (R (R Z5824 u45 45) u53 53) u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4204,Z7053,(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z4822 u29 29) u53 53) u76 76) u117 117),(R Z7810 u116 116),(R u71 Z1169 71)⟩,⟨(R u110 Z1959 110),(R Z5515 u29 29),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R u61 Z6191 61),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z559,Z4362,(R Z7170 u116 116),Z559⟩,⟨Z1377,(R (R (R (R Z4900 u53 53) u63 63) u76 76) u117 117),Z1377,Z1377⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z5635,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3469,Z6725,Z3469,Z3469⟩⟩,⟨⟨Z762,(R Z4510 u63 63),Z7370,Z762⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5036,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2406,(R (R Z5748 u53 53) u117 117),Z2406,Z2406⟩,⟨Z3712,Z6800,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34182 ok34182)
