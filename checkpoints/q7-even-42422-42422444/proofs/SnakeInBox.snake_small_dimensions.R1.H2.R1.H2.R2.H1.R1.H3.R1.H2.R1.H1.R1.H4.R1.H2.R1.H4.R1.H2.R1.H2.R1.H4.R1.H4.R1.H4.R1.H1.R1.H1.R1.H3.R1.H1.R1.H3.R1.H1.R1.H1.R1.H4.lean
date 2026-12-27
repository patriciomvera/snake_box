import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32384 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391789) (lf 155653) (lf 155653)) (node (lf 12819112095) (lf 9371954881531346681884) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 7231979435594699227144) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913153249393756454942) (lf 972878685319921696) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 352267) (lf 3539327) (lf 352267) (lf 352267)) (node (lf 15369281669) (lf 136354878357606) (lf 15369281669) (lf 15369281669)) (node (lf 119311039013061) (lf 7010528436916257636364) (lf 119311039013061) (lf 119311039013061)) (node (lf 61029942616135) (lf 8781650069469870669862) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013707411) (lf 900822189115768890) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 136353670561864) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 7305703368091958116372) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 999913478834339920) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119307280490633) (lf 864790094702706712) (lf 119307280490633) (lf 119307280490633)) (node (lf 172627486793754) (lf 7231790284410349322248) (lf 172627486793754) (lf 172627486793754)) (node (lf 14967005383) (lf 7674737329858134196246) (lf 14967005383) (lf 14967005383)) (node (lf 17249018081) (lf 1071978764487688286) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597575) (lf 3473729) (lf 1597575) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 136353670332460) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311429) (lf 8191246156226359771144) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843297) (lf 7969885240535582031904) (lf 1843297) (lf 1843297))) (node (node (lf 918820095555379332) (lf 981868290710913048) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879637157) (lf 136352864206902) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 936849886958714892) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243913) (lf 936842187961401386) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 117110136283283) (lf 981894678989979720) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 136354744451162) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573325) (lf 891794097059708948) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153054011731607728) (lf 891817186803892286) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 102815008792731) (lf 1116994972370288664) (lf 102815008792731) (lf 102815008792731)) (node (lf 96114251527134608588390430) (lf 8191029983444245594120) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14564368537) (lf 7305631313796454940698) (lf 14564368537) (lf 14564368537)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3539277) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454609) (lf 981890283963367488) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893181639) (lf 7305577262904345001996) (lf 13893181639) (lf 13893181639)) (node (lf 123710025113761) (lf 855774096133701668) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433759) (lf 98967589584907) (lf 1433759) (lf 1433759)) (node (lf 90067113590792198824411146) (lf 8486367067296275890234) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 8781541968785162420236) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941733) (lf 7969930285327948841008) (lf 1941733) (lf 1941733))) (node (node (lf 84022336846697872777953286) (lf 16644735111) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686353) (lf 114359142055956) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966672) (lf 7969714098252183502870) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 136905775325369) (lf 8781541999571487998020) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888236557) (lf 1026932875427676184) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 7969714090555602108424) (lf 175926223028272) (lf 175926223028272)) (node (lf 9150593986187708924056) (lf 972878684917268506) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3195157))) (node (node (node (lf 1122439) (lf 3342697) (lf 1122439) (lf 1122439)) (node (lf 12013887651) (lf 15302557876) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 7305604284502109274124) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876195) (lf 1071957877524906022) (lf 1876195) (lf 1876195))) (node (node (lf 10805715085) (lf 126455917895782) (lf 10805715085) (lf 10805715085)) (node (lf 1351104630041640972) (lf 1144030866470584384) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854107422429315212) (lf 828747003763834900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 909834889216999492) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 48929945329673) (lf 139653278580747) (lf 48929945329673) (lf 48929945329673)) (node (lf 101167217803412) (lf 5534653800828964536328) (lf 101167217803412) (lf 101167217803412)) (node (lf 119311307415701) (lf 882806692101259286) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884026638398) (lf 936857581124190278) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 990879889489084564) (lf 136351522717724) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 7305676339897124077576) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 990912328639266970) (lf 7969732118148251156512) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473693)))) (node (node (node (node (lf 286731) (lf 3309873) (lf 286731) (lf 286731)) (node (lf 14966579355) (lf 116560313548844) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 855758702970912776) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321423) (lf 7305766425083811184672) (lf 15101321423) (lf 15101321423))) (node (node (lf 80999653353768227677749252) (lf 123154362793995) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229436549) (lf 900822184887795766) (lf 125906229436549) (lf 125906229436549)) (node (lf 972891882211819716) (lf 765688909446594572) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407143526599) (lf 792726999885283370) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013756563) (lf 900825487650652224) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 1117019164847685704) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 936849887495585812) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792259289136) (lf 118759604682840) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 6789122479188201341064) (lf 125356406407192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276699) (lf 7969660047360073564168) (lf 105015911276699) (lf 105015911276699)) (node (lf 16577519767) (lf 7969930271034297679894) (lf 16577519767) (lf 16577519767)) (lf 17248821441))) (node (node (node (lf 873787397950718084) (lf 3162439) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863954589) (lf 14228553782) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412634141899923931268) (lf 7969903241739952013320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332287299617) (lf 8191291205416773091360) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 139275) (lf 1035911486239457304) (lf 139275) (lf 139275)) (node (lf 11879637129) (lf 139652204838966) (lf 11879637129) (lf 11879637129)) (node (lf 14698537163) (lf 7453340366678639755276) (lf 14698537163) (lf 14698537163)) (node (lf 15906660523) (lf 936849889374634032) (lf 15906660523) (lf 15906660523))) (node (node (lf 117108257235077) (lf 1035937872303685643) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030849709) (lf 136354878750822) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353743) (lf 936830093333495828) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023603) (lf 936853183077679166) (lf 2023603) (lf 2023603))) (node (node (lf 120409073885339) (lf 1026926278357811224) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200686117039) (lf 828747002958528520) (lf 140200686117039) (lf 140200686117039)) (node (lf 16711885001) (lf 7453232287984164061210) (lf 16711885001) (lf 16711885001)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3473755) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624773776) (lf 136352328220736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15503843527) (lf 6272568601973985820684) (lf 15503843527) (lf 15503843527)) (node (lf 123709890896033) (lf 8191246171619522560036) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1187857) (lf 1008900880973791243) (lf 1187857) (lf 1187857)) (node (lf 11611234467) (lf 1144030866067931194) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 972854492306014220) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 8781623053369664536624) (lf 16175177933) (lf 16175177933))) (node (node (lf 10671562903) (lf 1080983764853276683) (lf 10671562903) (lf 10671562903)) (node (lf 12148170915) (lf 114359544709146) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 6272631657866327261206) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315055288) (lf 8191291225207982391364) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1279039888305635340) (lf 136353670168600) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389105) (lf 6272631650169745866760) (lf 106115691389105) (lf 106115691389105)) (node (lf 1558297154224209946) (lf 7674728324857902694426) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211543))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 1315075282931302404) (lf 139652205281406) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57730333745221) (lf 8781343810401557757964) (lf 57730333745221) (lf 57730333745221)) (node (lf 15504007363) (lf 7674728331454972461094) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456905) (lf 16644472843) (lf 11879456905) (lf 11879456905)) (node (lf 130303739125901) (lf 1117015865775882304) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 6493974571253223391252) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 107764488405060) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84122774184073) (lf 1144040757645852683) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 6272523563778688778248) (lf 106115288703129) (lf 106115288703129)) (node (lf 972894631594852500) (lf 999900282413105174) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204310388927) (lf 8781650087062056714310) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302559) (lf 7084387479601361141788) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 7674638242969750470664) (lf 4765294659) (lf 4765294659)) (node (lf 14832853197) (lf 8781397864592202580000) (lf 14832853197) (lf 14832853197)) (lf 3277089)))) (node (node (node (node (lf 548899) (lf 3473723) (lf 548899) (lf 548899)) (node (lf 8191210140627843104918) (lf 864785690750533676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 7674728314962298044424) (lf 117111747322053) (lf 117111747322053)) (node (lf 140202833862815) (lf 855771897110446112) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 95118293082253) (lf 774702701744422923) (lf 95118293082253) (lf 95118293082253)) (node (lf 10846928735012479320070) (lf 1035930175722176566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972891882211819656) (lf 7674638245168773726220) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 135805726941351) (lf 972878685991010346) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10182728842672787832836) (lf 1008911876090232843) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11745452199) (lf 1117015866581188684) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434569) (lf 7674701299961603538964) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363505) (lf 7305793463174249873470) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7969822190145161576584) (lf 837753097467379736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104466155454618) (lf 6124994647185017716744) (lf 104466155454618) (lf 104466155454618)) (node (lf 1108004269683425430) (lf 8781623039076013375510) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 106113677893785) (lf 16644472886) (lf 106113677893785) (lf 106113677893785)) (node (lf 56630151028807) (lf 936823496263729160) (lf 56630151028807) (lf 56630151028807)) (node (lf 12986944728738332016672) (lf 8781623044573571514400) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 81605370723245044590002182) (lf 136349643497496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416491657) (lf 136354877718582) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921925) (lf 855760901994168332) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040681643) (lf 7305766433879904206896) (lf 16040681643) (lf 16040681643))) (node (node (lf 117110136348821) (lf 1035940071326973963) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460909) (lf 91268592222216) (lf 12953460909) (lf 12953460909)) (node (lf 132505178579089) (lf 5903651740395191353366) (lf 132505178579089) (lf 132505178579089)) (node (lf 135255098540210) (lf 8781623061066245931070) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120409073868947) (lf 7527172385566955733016) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 693629116385280008) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136904298930389) (lf 7674611231267590848538) (lf 136904298930389) (lf 136904298930389)) (lf 3260685))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (node (lf 2886000675) (lf 1035937877538422856) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 7969669056758351577100) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345375905) (lf 828759099599880230) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 5435957261) (lf 102266661453835) (lf 5435957261) (lf 5435957261)) (node (lf 12550758563) (lf 9371981919621785370682) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 1071933684510949388) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 891817192172601406) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143619768341) (lf 1080987064931844192) (lf 18143619768341) (lf 18143619768341)) (node (lf 837768498751226002) (lf 10738270240) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728707) (lf 7010510428015306260502) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 999906876395864132) (lf 2105565) (lf 2105565))) (node (node (lf 121506840682651) (lf 9371954879332323426328) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197744817) (lf 828753600028393480) (lf 141300197744817) (lf 141300197744817)) (node (lf 121510733373595) (lf 7969885237237047148570) (lf 121510733373595) (lf 121510733373595)) (lf 3326231))) (node (node (node (lf 9731907717) (lf 3449251) (lf 9731907717) (lf 9731907717)) (node (lf 99517413499043) (lf 1144034164200161370) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852041) (lf 7231844329804901122060) (lf 48933703852041) (lf 48933703852041)) (node (lf 125909316706469) (lf 7969885243834116915238) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14027202705) (lf 109960223064118) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 1144039662563606592) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 7305631310497920057364) (lf 6375989323) (lf 6375989323)) (node (lf 17114718415) (lf 999907981276201030) (lf 17114718415) (lf 17114718415))) (node (node (lf 101715631349911) (lf 7379400274593406222360) (lf 101715631349911) (lf 101715631349911)) (node (lf 136901614280857) (lf 7969624018563054534664) (lf 136901614280857) (lf 136901614280857)) (node (lf 14564352199) (lf 7453340372176197894166) (lf 14564352199) (lf 14564352199)) (node (lf 1153061708849987774) (lf 972888577166475338) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6375612447) (lf 1116998271173656604) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 882806691161735176) (lf 13624713411) (lf 13624713411)) (node (lf 15101304989) (lf 7674638256163890004000) (lf 15101304989) (lf 15101304989)) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 53330676293661) (lf 9371783753541599313964) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853765) (lf 8781532959386884407304) (lf 117111478853765) (lf 117111478853765)) (node (lf 140202699612319) (lf 7969876233336327274528) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 112710479093893) (lf 864774695634010123) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745419427) (lf 1008911876090232886) (lf 11745419427) (lf 11745419427)) (node (lf 12175256455500754599946) (lf 855785093665898508) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1071983720075411622) (lf 855777394668585002) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 99516071190675) (lf 136352327852096) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 136354475966560) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 7453376399873705295892) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011731837136) (lf 8781532989073698357310) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 85231410240267290920763402) (lf 136349642833944) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 7231799291609604079624) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287234073) (lf 6493974574551758274586) (lf 53332287234073) (lf 53332287234073)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 3260747) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454621) (lf 136351925567546) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736546106405347334) (lf 999873891047030792) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 123710025179345) (lf 7969786163542802956324) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1695889) (lf 1008892087498440732) (lf 1695889) (lf 1695889)) (node (lf 96768164659336) (lf 7379562422871689527354) (lf 96768164659336) (lf 96768164659336)) (node (lf 12248998395249496195084) (lf 7453376395475658784780) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130857723052202) (lf 882802290967740464) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7822230220957885309074) (lf 15302557831) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607917) (lf 87970325725196) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353681) (lf 6493974572352735019030) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114783975) (lf 7674737355146901635140) (lf 17114783975) (lf 17114783975))) (node (node (lf 981886983818403986) (lf 8855337958876459368472) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1144019871287591070) (lf 7010483398720960593928) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 136903762026649) (lf 855785094605422618) (lf 136903762026649) (lf 136903762026649)) (lf 3260687))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 15235063971) (lf 1080976072835465292) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 6493947545257412608012) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445746397716005126304) (lf 936849888703545382) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 3288604689) (lf 14228553863) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 1117002671636152384) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 7305586274501646270484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194343) (lf 999903583229689918) (lf 16175194343) (lf 16175194343))) (node (node (lf 48930482233367) (lf 126459138850827) (lf 48930482233367) (lf 48930482233367)) (node (lf 101716973625493) (lf 118760007204926) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 7010528442413815775254) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 8191264204709729747014) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506840682645) (lf 1144050654995529752) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197695649) (lf 7969741112153366380552) (lf 141300197695649) (lf 141300197695649)) (node (lf 120410684874907) (lf 909811794104107034) (lf 120410684874907) (lf 120410684874907)) (lf 3244315))) (node (node (node (lf 13490135177) (lf 3359103) (lf 13490135177) (lf 13490135177)) (node (lf 11611185285) (lf 136354475704416) (lf 11611185285) (lf 11611185285)) (node (lf 110514274869385) (lf 7969732107153134878732) (lf 110514274869385) (lf 110514274869385)) (node (lf 125909249589412) (lf 936839988938145830) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1812111379) (lf 131950455947318) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693858444) (lf 1144050657679884352) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 720657311219318804) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762097385646) (lf 972888582535184458) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88520954912905) (lf 810742501127585816) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 6124985639985762959368) (lf 16711622809) (lf 16711622809)) (node (lf 14967054487) (lf 7305793441184017317910) (lf 14967054487) (lf 14967054487)) (node (lf 17249067249) (lf 8781650092559614853200) (lf 17249067249) (lf 17249067249))) (node (node (lf 4228112407) (lf 1117002669220233244) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 972878683709308936) (lf 14161600707) (lf 14161600707)) (node (lf 8265136760400524181660) (lf 855785095008075808) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195179))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 286725) (lf 286725)) (node (lf 14966595743) (lf 136354743943196) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 7305766411889671651336) (lf 1613893) (lf 1613893)) (node (lf 15101321435) (lf 999900283084193824) (lf 15101321435) (lf 15101321435))) (node (node (lf 614411) (lf 83571943604235) (lf 614411) (lf 614411)) (node (lf 99517413499013) (lf 1144040761269928038) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 7305676342096147333132) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029942616103) (lf 828759099868315690) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161191059) (lf 1035930175722176523) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 1144030867007455304) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 792714905257377812) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 114361558171728) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119309428007061) (lf 900818891721736216) (lf 119309428007061) (lf 119309428007061)) (node (lf 1414164371814563866) (lf 7305577260705321746440) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16577716423) (lf 7969885235038023893014) (lf 16577716423) (lf 16577716423)) (lf 17249018049))) (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 1117015864433705004) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 891787499989942280) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018385) (lf 8191246169420499304480) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 918828891648401540) (lf 1008889888475185176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416508069) (lf 1144024264971190326) (lf 12416508069) (lf 12416508069)) (node (lf 13758980291) (lf 972878683977744396) (lf 13758980291) (lf 13758980291)) (node (lf 1621357445551800392) (lf 855785096081817648) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 99516339658901) (lf 1008916276754251848) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124826914795126800) (lf 136354744500320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178595533) (lf 8781541973183208931348) (lf 132505178595533) (lf 132505178595533)) (node (lf 1153054011597390000) (lf 8781541996272953114686) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120407194837147) (lf 9371783742546483036184) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405487) (lf 675614717875765256) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101272265) (lf 7453205266386399789082) (lf 15101272265) (lf 15101272265)) (lf 3227913))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 7084274890716363292816) (lf 1008911881727639616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15503794375) (lf 666609717644263436) (lf 15503794375) (lf 15503794375)) (node (lf 141302345490593) (lf 7305793448880598712356) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1695903) (lf 918828887084204043) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 1116998273186922554) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 8191291194421656813580) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941709) (lf 8191291214212866113584) (lf 1941709) (lf 1941709))) (node (node (lf 10256524826167014998022) (lf 139652204838923) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132504104607889) (lf 93468823470106) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609906933904) (lf 8191075027137100775446) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303956054201) (lf 7674755369545411149892) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15944730714125) (lf 8855355973274968883224) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 8191075019440519381000) (lf 175926223028256) (lf 175926223028256)) (node (lf 1794139) (lf 101165405372442) (lf 1794139) (lf 1794139)) (lf 3227925))) (node (node (node (lf 1237127) (lf 3244399) (lf 1237127) (lf 1237127)) (node (lf 15235113123) (lf 126458065748070) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 7453178237092054122508) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369789635) (lf 855775195645329446) (lf 15369789635) (lf 15369789635))) (node (node (lf 11879456909) (lf 126455917625355) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 8486484164185122619456) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 7010456383720266088468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058063) (lf 936856486981271620) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 48930482233353) (lf 1080990361923141643) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307581975) (lf 5682227753418909384712) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330671253) (lf 891813891356016662) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304358887647) (lf 8191327255104513048646) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 990879889489084556) (lf 837755296490635292) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231053472) (lf 7674611221371986198536) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 999919527894007962) (lf 828753601639006240) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490077)))) (node (node (node (node (lf 548875) (lf 3424567) (lf 548875) (lf 548875)) (node (lf 12819095703) (lf 1008905284121002028) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 8781505937789120135176) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114603743) (lf 7674701306558673305632) (lf 17114603743) (lf 17114603743))) (node (node (lf 81000833945388945089052676) (lf 126452897726475) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8412526040113556504708) (lf 116560715268150) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7969930299079227113608) (lf 8781415867995595816972) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407143526567) (lf 855785095679164458) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161240211) (lf 918839882200645643) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 1117024662405906504) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 972878684514615316) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107217) (lf 122058139566174) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969714099905612644488) (lf 1035926880543096856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911211163) (lf 8191020976244990836744) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108007568621060294) (lf 8191291199919214952470) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 9482770504547611443392))) (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 106113677910169) (lf 119858847760438) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670170696942895236) (lf 909801898499457032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457315920) (lf 936836690403262496) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 253969) (lf 1035911484024225803) (lf 253969) (lf 253969)) (node (lf 12416508041) (lf 1144037459110920246) (lf 12416508041) (lf 12416508041)) (node (lf 14698504387) (lf 7674701295563557027852) (lf 14698504387) (lf 14698504387)) (node (lf 15906463915) (lf 972878686393663536) (lf 15906463915) (lf 15906463915))) (node (node (lf 117110136316053) (lf 1080973870792310856) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460911) (lf 136355549839472) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556937) (lf 972858890352525332) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 8781587032269226901566) (lf 1859795) (lf 1859795))) (node (node (lf 102815008776339) (lf 8486367048604578218008) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200686117023) (lf 7231817306008113594376) (lf 140200686117023) (lf 140200686117023)) (node (lf 14564270233) (lf 6494019610548032061466) (lf 14564270233) (lf 14564270233)) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624741008) (lf 918844287226576968) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8486430125394151096454) (lf 6493929530858903093260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345441489) (lf 891802893152731172) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1140957193) (lf 1035922479140667403) (lf 1140957193) (lf 1140957193)) (node (lf 12550774955) (lf 9371954898024021098554) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 8781623033578455236620) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177901) (lf 999895881279586352) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671546515) (lf 125359358738443) (lf 10671546515) (lf 10671546515)) (node (lf 12148170899) (lf 122056126218266) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 6493992586751244533782) (lf 14295916739) (lf 14295916739)) (node (lf 136905708208312) (lf 936856481612562500) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1279038238836817932) (lf 1026943870544117784) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389089) (lf 6493992579054663139336) (lf 106115691389089) (lf 106115691389089)) (node (lf 190221619118106) (lf 882790196339834906) (lf 190221619118106) (lf 190221619118106)) (lf 3227927))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185315) (lf 125358956773466) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 6493974566855176880140) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007331) (lf 7969876236634862157862) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026940553) (lf 139650057355275) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 9371954901322555981888) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 828750302298767380) (lf 6376005711) (lf 6376005711)) (node (lf 17114718439) (lf 909835988728627270) (lf 17114718439) (lf 17114718439))) (node (node (lf 101715094462613) (lf 136355549077616) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184565) (lf 6493884492663606050824) (lf 136902151184565) (lf 136902151184565)) (node (lf 990909030104334484) (lf 101165136936982) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140203773386943) (lf 1071965570348154950) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214846491) (lf 9371783744745506291740) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 7969786148149640167432) (lf 5033730115) (lf 5033730115)) (node (lf 14832853149) (lf 828755800662294560) (lf 14832853149) (lf 14832853149)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 136350985011244) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 7969876220142187741192) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070927) (lf 8781505950983259668512) (lf 14967070927) (lf 14967070927))) (node (node (lf 112710479126669) (lf 98966248153112) (lf 112710479126669) (lf 112710479126669)) (node (lf 10847144907794593103878) (lf 136351924568118) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 972891882211803272) (lf 7969786150348663422988) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 131407143297191) (lf 999900283755282474) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10182728842672787832836) (lf 1035933476472012864) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819226795) (lf 136354744336460) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 855765300040679444) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191877809) (lf 7674728344649111994430) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969822190145161560200) (lf 864774695634255896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104466155389082) (lf 6493929528659879837704) (lf 104466155389082) (lf 104466155389082)) (node (lf 1108007568620961942) (lf 999881587628425238) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938201) (lf 139650057355318) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027628456416746422278) (lf 8191327221019652587528) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1585320401054597152) (lf 1071944679627227168) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1187975) (lf 1143997877296545816) (lf 1187975) (lf 1187975)) (node (lf 12416589961) (lf 1144040757645852726) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 7305793435686459179020) (lf 44535388921869) (lf 44535388921869)) (node (lf 15235375275) (lf 855780693203468336) (lf 15235375275) (lf 15235375275))) (node (node (lf 117110136283269) (lf 1080976069815566412) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686289) (lf 9127657480) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353737) (lf 7010456384819777716246) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114800375) (lf 999903577860980798) (lf 17114800375) (lf 17114800375))) (node (node (lf 837756402579759250) (lf 954873082366459928) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1144019871287689390) (lf 6125039683181291503624) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123709622493337) (lf 8191120065332397817882) (lf 123709622493337) (lf 123709622493337)) (lf 3293453))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 11208532131) (lf 1080973873812209736) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 675616916899020812) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445746397716005191888) (lf 855785095410728998) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 2214731785) (lf 105565196386315) (lf 2214731785) (lf 2214731785)) (node (lf 837765199746654370) (lf 1117024661466382394) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 130306155323533) (lf 6124994653782087483412) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 909831590682116158) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 1080987063388209163) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973740197) (lf 12349390886) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 7305658333195195957270) (lf 1728659) (lf 1728659)) (node (lf 1941725) (lf 1071964470836527172) (lf 1941725) (lf 1941725))) (node (node (lf 86322065875085) (lf 136354743910424) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744801) (lf 7231871349203642138632) (lf 141300197744801) (lf 141300197744801)) (node (lf 122610245066955) (lf 891797395594592282) (lf 122610245066955) (lf 122610245066955)) (lf 3424537))) (node (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 125905692565667) (lf 125359359426656) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874249) (lf 7305631306099873546252) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307497435301) (lf 8191246172719034187814) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7674638256168252833928) (lf 14228185142) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1062946280693907620) (lf 1117019164310814784) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 7674566191972782178324) (lf 7449731147) (lf 7449731147)) (node (lf 17114718383) (lf 108864000032838) (lf 17114718383) (lf 17114718383))) (node (node (lf 119307817394327) (lf 1026906487148216344) (lf 119307817394327) (lf 119307817394327)) (node (lf 12953526425) (lf 630578721601978376) (lf 12953526425) (lf 12953526425)) (node (lf 14564352151) (lf 7969849206241004863510) (lf 14564352151) (lf 14564352151)) (node (lf 1153061708313116862) (lf 972891875701358672) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 2080595991) (lf 9371810766343270563868) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 891813890416492552) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 7969786161343779700768) (lf 14832804045) (lf 14832804045)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 35736342700049) (lf 1116998272247398444) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907571875973) (lf 7453376393276635529224) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587343) (lf 8191237162221244547104) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552835717) (lf 900803497418096664) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503515811) (lf 125357210992694) (lf 15503515811) (lf 15503515811)) (node (lf 113813212455107) (lf 882806691430170636) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108012517094375590) (lf 7453376411968333201450) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117108257235091) (lf 1144019867529101376) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 16644866260) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 7674737328758622568468) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153054011731837104) (lf 7453376422963449479230) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85232590831888008332066826) (lf 1143997876691976216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 7305586267904576503816) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272277) (lf 828750302701420570) (lf 15101272277) (lf 15101272277)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 106113677861009) (lf 1144016572014116922) (lf 106113677861009) (lf 106113677861009)) (node (lf 12027736546106338197510) (lf 1071931485487693832) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 141302345490649) (lf 792723701350400036) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1302663) (lf 1035913685262712860) (lf 1302663) (lf 1302663)) (node (lf 101166211170440) (lf 954868686601584698) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495239061920104460) (lf 7674737324360576057356) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 129757540335786) (lf 7674737344151785357360) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 7822230218758660702340) (lf 126458065379430) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030833297) (lf 104463000387596) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906966728) (lf 828750302432985110) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2089207) (lf 7969885260326791331908) (lf 2089207) (lf 2089207))) (node (node (lf 981886983952621714) (lf 1117002668951797784) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1144019321196232862) (lf 7231844327605877866504) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 136904298930377) (lf 891813891624452122) (lf 136904298930377) (lf 136904298930377)) (lf 3293455))) (node (node (node (lf 188423) (lf 3539297) (lf 188423) (lf 188423)) (node (lf 11476983971) (lf 136353133527116) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 828747003226963980) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445746397715736690848) (lf 972878685722574886) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 5436088337) (lf 14228553739) (lf 5436088337) (lf 5436088337)) (node (lf 24741897609229) (lf 9371846814931498893376) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 7674521155976508391444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734831) (lf 104465953521726) (lf 17114734831) (lf 17114734831))) (node (node (lf 48929945346057) (lf 131956697260144) (lf 48929945346057) (lf 48929945346057)) (node (lf 101167217918116) (lf 13154189380) (lf 101167217918116) (lf 101167217918116)) (node (lf 117112149942421) (lf 828759098526138390) (lf 117112149942421) (lf 117112149942421)) (node (lf 210015244632158) (lf 909835983359918150) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 121506840682637) (lf 864790094971142172) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197630113) (lf 747672311913824264) (lf 141300197630113) (lf 141300197630113)) (node (lf 999920078253867210) (lf 936833391868379162) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277083))) (node (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15369347237) (lf 1144037462735044704) (lf 15369347237) (lf 15369347237)) (node (lf 119311039013063) (lf 738667311682322444) (lf 119311039013063) (lf 119311039013063)) (node (lf 1062975421309026468) (lf 8781587019075087368230) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1812127763) (lf 16644104246) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 1117004871196311624) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 7305658332095684329492) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 999910180299456586) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349909) (lf 7379472332187444281368) (lf 101715631349909) (lf 101715631349909)) (node (lf 1116998273120764056) (lf 6493920521460625080328) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 16577667271) (lf 7674728322658879438870) (lf 16577667271) (lf 16577667271)) (node (lf 17249067233) (lf 1071971067906293840) (lf 17249067233) (lf 17249067233))) (node (node (lf 6375596055) (lf 9371846795140289593372) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 999900281473581064) (lf 15235342531) (lf 15235342531)) (node (lf 1826911) (lf 882806692772347936) (lf 1826911) (lf 1826911)) (lf 3244331))))) (node (node (node (node (node (lf 548869) (lf 3506477) (lf 548869) (lf 548869)) (node (lf 10671579287) (lf 1117019161894895644) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 7674701293364533772296) (lf 112713432342723) (lf 112713432342723)) (node (lf 140202833862875) (lf 101165808025632) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1155085) (lf 9060139019) (lf 1155085) (lf 1155085)) (node (lf 125906229502117) (lf 136355549446256) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502109321) (lf 7453250294686092181516) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731273252903) (lf 7305703380186586021930) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403111059) (lf 1080966172666970123) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 1117015866312753224) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 855785094202769428) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662138960) (lf 1071971072872398928) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 119307817394313) (lf 116560313384984) (lf 119307817394313) (lf 119307817394313)) (node (lf 172627285327898) (lf 7453151213295266594824) (lf 172627285327898) (lf 172627285327898)) (node (lf 14966907031) (lf 8191246163922941165590) (lf 14966907031) (lf 14966907031)) (lf 17248952545))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 88521357631641) (lf 136354744074284) (lf 88521357631641) (lf 88521357631641)) (node (lf 8412670172896167502018) (lf 8781541966586139164680) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332690018337) (lf 891800694129475616) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 918828892453732493) (lf 1008889885857349643) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11208532105) (lf 126458065109046) (lf 11208532105) (lf 11208532105)) (node (lf 14698520779) (lf 999900281742016524) (lf 14698520779) (lf 14698520779)) (node (lf 16040960203) (lf 882806693846089776) (lf 16040960203) (lf 16040960203))) (node (node (lf 117108525703317) (lf 125357748445256) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702701) (lf 1117019166458298464) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573321) (lf 909808495569223700) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023651) (lf 7969930293024530235454) (lf 2023651) (lf 2023651))) (node (node (lf 102814874558611) (lf 7379562404179991855128) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405471) (lf 8781325793804024987656) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711950553) (lf 720660609754202138) (lf 16711950553) (lf 16711950553)) (lf 3260681))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 8264866511433774596240) (lf 125357211942976) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13893165251) (lf 5903633720499123699724) (lf 13893165251) (lf 13893165251)) (node (lf 123709890961617) (lf 7674728330355460833316) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1695919) (lf 116559776374828) (lf 1695919) (lf 1695919)) (node (lf 11745468587) (lf 9371846811632964010042) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 936825695286984716) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941677) (lf 936845486496284720) (lf 1941677) (lf 1941677))) (node (node (lf 10256632915856606773254) (lf 1008926172358901850) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8855301943827497320592) (lf 104463939911706) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855446076609772716176) (lf 720658410730946582) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140754200477912) (lf 909834883848290372) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 18143888187405) (lf 1117004867975086104) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 720650714149552136) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 52232909840411) (lf 7453340374375221149722) (lf 52232909840411) (lf 52232909840411)) (lf 3277077))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 8338730055520019054755) (lf 131955623886960) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 7674539165976971395084) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369789603) (lf 8781505954281794551846) (lf 15369789603) (lf 15369789603))) (node (node (lf 14026940557) (lf 131953475846155) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292621) (lf 1026943873228472384) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 7231817312605183361044) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 972885284000301124) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10330573015638421438472) (lf 136354877988966) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 170428463505446) (lf 5903588682303826657288) (lf 170428463505446) (lf 170428463505446)) (node (lf 990910679573217476) (lf 936849887629803542) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141304358887615) (lf 972886378143219782) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 990878240020267148) (lf 864776894657511452) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027619828400288) (lf 7231916385199915925512) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101305051) (lf 7010510433512864399392) (lf 15101305051) (lf 15101305051)) (lf 3522845)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 14966579351) (lf 136351522848812) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 7305793433487435923464) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321375) (lf 7969849211738563002400) (lf 15101321375) (lf 15101321375))) (node (node (lf 81000834017446539126980612) (lf 131950455947275) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1368103) (lf 1008908577555300406) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 828759097855049740) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 127008828350631) (lf 891813892698193962) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7748434236364146507923) (lf 116561118552128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 9372026963314640552008) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 101165002719252) (lf 1712209) (lf 1712209)) (node (lf 132507192107185) (lf 1071978769453793374) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822190145161576596) (lf 1080962876816883736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102816351084699) (lf 666607518621007880) (lf 102816351084699) (lf 102816351084699)) (node (lf 999917878626533526) (lf 936831192845123606) (lf 999917878626533526) (lf 999917878626533526)) (lf 3187075))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 123705863954585) (lf 123157382692918) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172895966150788) (lf 7969930263337716285448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457315872) (lf 8781587015776552484896) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 385035) (lf 1080947482513244184) (lf 385035) (lf 385035)) (node (lf 12416589989) (lf 16644866102) (lf 12416589989) (lf 12416589989)) (node (lf 981897982156300482) (lf 7969849200743446724620) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040878283) (lf 999900284157935664) (lf 16040878283) (lf 16040878283))) (node (node (lf 99516339626117) (lf 136352864723016) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686383) (lf 139654621593726) (lf 16174686383) (lf 16174686383)) (node (lf 114912724066449) (lf 999880488116797460) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 8191327250706466537534) (lf 1859763) (lf 1859763))) (node (node (lf 120407194820755) (lf 1116998270905221144) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551866543) (lf 7305604282303086018568) (lf 140200551866543) (lf 140200551866543)) (node (lf 16711884953) (lf 7010528444612839030810) (lf 16711884953) (lf 16711884953)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671490523280) (lf 116561655791688) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1646665) (lf 828744804203675660) (lf 1646665) (lf 1646665)) (node (lf 123709622460577) (lf 936838889426518052) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2214731789) (lf 1144008871808172043) (lf 2214731789) (lf 2214731789)) (node (lf 11745452195) (lf 136354744188986) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323589) (lf 999876090070286348) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 1071953475720249392) (lf 15906676941) (lf 15906676941))) (node (node (lf 711652314142883974) (lf 1035951068658057312) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824099) (lf 104464342564896) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 7969732112650693017622) (lf 14295916691) (lf 14295916691)) (node (lf 140754200232120) (lf 8191327254005001420868) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 88521223397525) (lf 8855446045267516456984) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744825) (lf 7305649318299359805448) (lf 141300197744825) (lf 141300197744825)) (node (lf 122610379350219) (lf 7453376403172240179226) (lf 122610379350219) (lf 122610379350219)) (lf 3277079))) (node (node (node (lf 9740205138888510980100) (lf 3506545) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056227) (lf 1080983769416859738) (lf 12148056227) (lf 12148056227)) (node (lf 57729259970569) (lf 828750301761896460) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859779) (lf 882796793409601574) (lf 1859779) (lf 1859779))) (node (node (lf 11879587985) (lf 102258474139659) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577741) (lf 1080989267780304960) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 7010483405318030360596) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 936857586492899398) (lf 16040911055) (lf 16040911055))) (node (node (lf 119307280507029) (lf 1144046255204073483) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622745) (lf 828739306377019400) (lf 12416622745) (lf 12416622745)) (node (lf 990910679573102740) (lf 1071957876451164182) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1153061708850118878) (lf 8191291228506517274698) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2214846487) (lf 7379562406379015110684) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 792708308187611144) (lf 5033746499) (lf 5033746499)) (node (lf 15101305045) (lf 7010528447911373914144) (lf 15101305045) (lf 15101305045)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 1144008871808253996) (lf 35736342732825) (lf 35736342732825)) (node (lf 112713432342661) (lf 8191237149027105013768) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587355) (lf 7305793446681575456800) (lf 17114587355) (lf 17114587355))) (node (node (lf 112711552868493) (lf 83571943850008) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144912193109417990) (lf 900825483422728246) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 8191147079233580695564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846534) (lf 7969849217236121141290) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1243008891726479364) (lf 1035933474257109003) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16040452267) (lf 1117024662674341964) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 7305793440084505690132) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057660081) (lf 7969876249829001691198) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 116558433533976) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 828744803935240200) (lf 102816283967642) (lf 102816283967642)) (node (lf 1108007568218308758) (lf 1071939182069088278) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 3162443) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893777) (lf 116560716267578) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 972852293282758664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212121) (lf 7969759141945038684196) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1302673) (lf 1143997876691730443) (lf 1302673) (lf 1302673)) (node (lf 828759099600830600) (lf 136355548889142) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 7674728317161321299980) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723248842) (lf 8781505959779352690736) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 6641530511650192507012) (lf 136353133158476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686381) (lf 81373255860236) (lf 16174686381) (lf 16174686381)) (node (lf 123709085524113) (lf 7453178242589612261398) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130791) (lf 1071961172301643838) (lf 16712130791) (lf 16712130791))) (node (node (lf 981871590655615122) (lf 8043681219631762702360) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1144019871287689374) (lf 6493974564656153624584) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 136903762026697) (lf 828759098794573850) (lf 136903762026697) (lf 136903762026697)) (lf 3162383))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11476967587) (lf 136352865091656) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 6125012663782550487052) (lf 40136939708425) (lf 40136939708425)) (node (lf 8302034753247350751392) (lf 882806693175001126) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 3288473609) (lf 109963243479112) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 1144050657277231162) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 6493929535256949604372) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 936853188446388286) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48929945346069) (lf 136354475335776) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973740181) (lf 13960151120) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569923) (lf 747680008495218710) (lf 14698569923) (lf 14698569923)) (node (lf 17181802716) (lf 7674755370644922777670) (lf 17181802716) (lf 17181802716))) (node (node (lf 121506572230797) (lf 1117019161626460184) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115288670369) (lf 7305658325498614562824) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245066907) (lf 7969903251635556663322) (lf 122610245066907) (lf 122610245066907)) (lf 3162395))) (node (node (node (lf 10268844169) (lf 3219847) (lf 10268844169) (lf 10268844169)) (node (lf 125906229436579) (lf 1035951071677956192) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745161) (lf 7969714092754625363980) (lf 57730333745161) (lf 57730333745161)) (node (lf 129757741859012) (lf 891803992664358950) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1204243) (lf 123154362794038) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907596) (lf 9371981922920320254016) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 7969714097152671875092) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452495) (lf 1071965575314260038) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119307280507017) (lf 1116978479695626264) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711688377) (lf 5682263782215928414216) (lf 16711688377) (lf 16711688377)) (node (lf 14967054535) (lf 855766399552307222) (lf 14967054535) (lf 14967054535)) (node (lf 1148553160883421374) (lf 8781623070961850581072) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228112411) (lf 8043681221830785957916) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 909828288926007304) (lf 15235326147) (lf 15235326147)) (node (lf 14832803997) (lf 792721502327144480) (lf 14832803997) (lf 14832803997)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 53328528744465) (lf 9371810775139363586092) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377247941) (lf 7674737322161552801800) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587295) (lf 882793494874718240) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552966797) (lf 918817895927611416) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503581351) (lf 1035933474257109046) (lf 15503581351) (lf 15503581351)) (node (lf 120410416455883) (lf 891813890684928012) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108016365720617126) (lf 7674737340853250474026) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516339626131) (lf 1144019866924613643) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 136355549708400) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 7969885233938512265236) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919390896) (lf 7674737351848366751806) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85232590957989897477251082) (lf 7084387477402337886232) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 7674521149379438624776) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368585) (lf 7010483408616565243930) (lf 14564368585) (lf 14564368585)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 3457357) (lf 4630683653) (lf 4630683653)) (node (lf 123705863905425) (lf 900825490670551104) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490512067) (lf 828743704692031500) (lf 13490512067) (lf 13490512067)) (node (lf 123710025179297) (lf 855785095276511268) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1433735) (lf 1035913683047514123) (lf 1433735) (lf 1433735)) (node (lf 101166882275464) (lf 8265006138411358617658) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495237412451287052) (lf 7969885229540465754124) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130857051963562) (lf 7969885249331675054128) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7822230220957683957892) (lf 126458065109003) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460881) (lf 108861046964236) (lf 12953460881) (lf 12953460881)) (node (lf 8265082710607389065360) (lf 7010483406417541988374) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023655) (lf 8191246189211708604484) (lf 2023655) (lf 2023655))) (node (node (lf 1286173) (lf 9371846792941266337816) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 7305631303900850290696) (lf 1581121) (lf 1581121)) (node (lf 123709622395033) (lf 909828290133966874) (lf 123709622395033) (lf 123709622395033)) (lf 3326223))) (node (node (node (lf 319495) (lf 3178857) (lf 319495) (lf 319495)) (node (lf 12013854883) (lf 119860995981402) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 7010456379322219577356) (lf 57730333745223) (lf 57730333745223)) (node (lf 9445746396616225063072) (lf 999900283486847014) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 5436219409) (lf 119858847760395) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 1026932878112030784) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 7969669061156398088212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194319) (lf 1071961177267748926) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143619751945) (lf 16644866183) (lf 18143619751945) (lf 18143619751945)) (node (lf 101167217918100) (lf 13288407110) (lf 101167217918100) (lf 101167217918100)) (node (lf 121510599237829) (lf 7969786155846221561878) (lf 121510599237829) (lf 121510599237829)) (node (lf 210015244632126) (lf 7969930297422576746566) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 121506572181645) (lf 116560313417756) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194036617376) (lf 8781397851398063046664) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 999920078253867162) (lf 828752502127362080) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293467))) (node (node (node (lf 106507) (lf 3408255) (lf 106507) (lf 106507)) (node (lf 12148056197) (lf 16644866228) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614601) (lf 7305658327697637818380) (lf 114912455614601) (lf 114912455614601)) (node (lf 129757741613220) (lf 972868785957175334) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 10134659219) (lf 139646432886795) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 1008922878186094664) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 747678908983590932) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913489) (lf 111063023288394) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119307817394325) (lf 1026915283241369624) (lf 119307817394325) (lf 119307817394325)) (node (lf 1531963) (lf 828743704423596040) (lf 1531963) (lf 1531963)) (node (lf 14564253847) (lf 8191237156723686408214) (lf 14564253847) (lf 14564253847)) (node (lf 17249067201) (lf 999917871512141912) (lf 17249067201) (lf 17249067201))) (node (node (lf 10805829787) (lf 1026943870812553244) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 101164197412872) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034767) (lf 891813892027105312) (lf 53332690034767) (lf 53332690034767)) (lf 3309867))))) (node (node (node (node (node (lf 155659) (lf 3211569) (lf 155659) (lf 155659)) (node (lf 12819095707) (lf 900818893063913516) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 7969849198544423469064) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025195679) (lf 1071957877122252832) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 42334217805837) (lf 112159246352395) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565637) (lf 139654621200510) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013001) (lf 7969759128750899150860) (lf 119311039013001) (lf 119311039013001)) (node (lf 61029808136231) (lf 7969786166841337839658) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12013723795) (lf 1144016568389681163) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 136354744303688) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 891813891221798932) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792661942320) (lf 999917876880851032) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 119309428072601) (lf 1008905282778824728) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015911276715) (lf 7674512142180183867400) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577716375) (lf 891795196571336726) (lf 16577716375) (lf 16577716375)) (lf 17248952513))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 109963242962998) (lf 106113677910173) (lf 106113677910173)) (node (lf 7822338331541218279556) (lf 7674755336560062316552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332689952801) (lf 7969930276531855818784) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 918828892453707908) (lf 125354527219736) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416589991) (lf 16644735030) (lf 12416589991) (lf 12416589991)) (node (lf 13893198019) (lf 101164465848332) (lf 13893198019) (lf 13893198019)) (node (lf 16040960171) (lf 891813893100847152) (lf 16040960171) (lf 16040960171))) (node (node (lf 99516071190661) (lf 1035937874518523976) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783085) (lf 1117024664016519264) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178595529) (lf 7969930269934786052116) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023635) (lf 8191291221909447508030) (lf 2023635) (lf 2023635))) (node (node (lf 120407060603027) (lf 8265006119719660945432) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117051) (lf 5903651732698609958920) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101272217) (lf 828753601236353050) (lf 15101272217) (lf 15101272217)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671624773784) (lf 1035933479491911744) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15503777987) (lf 6051207673089068548108) (lf 15503777987) (lf 15503777987)) (node (lf 123709890961569) (lf 7674737337554715590692) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 927837191354318982) (lf 981879282806915083) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 136353670447162) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871749) (lf 8781587004781436207116) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 972874283515314224) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268893331) (lf 1035947767908483083) (lf 10268893331) (lf 10268893331)) (node (lf 12550840499) (lf 111061009776666) (lf 12550840499) (lf 12550840499)) (node (lf 1745107) (lf 8781370837496880168982) (lf 1745107) (lf 1745107)) (node (lf 140754200477880) (lf 7969930296323065118788) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1279039888305635348) (lf 125358553890840) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926222913568) (lf 8781370829800298774536) (lf 175926222913568) (lf 175926222913568)) (node (lf 190221820583962) (lf 7305793443383040573466) (lf 190221820583962) (lf 190221820583962)) (lf 3162391))) (node (node (node (lf 1630343) (lf 3342703) (lf 1630343) (lf 1630343)) (node (lf 1351717) (lf 16644735156) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 693631315408535564) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892579) (lf 7305793449980110340134) (lf 1892579) (lf 1892579))) (node (node (lf 10805715081) (lf 16644472967) (lf 10805715081) (lf 10805715081)) (node (lf 95119232770189) (lf 8486511185782886891584) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 7305604288900155785236) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735759) (lf 999906881764573252) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520954929301) (lf 136354877718539) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526453) (lf 6051162634893771505672) (lf 12953526453) (lf 12953526453)) (node (lf 990910679573217428) (lf 972878684648833046) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141304358756543) (lf 999907975907491910) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 990879889489035404) (lf 1144000075715231772) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 7305703361494888349704) (lf 1597507) (lf 1597507)) (node (lf 14832853205) (lf 7969741125347505913888) (lf 14832853205) (lf 14832853205)) (lf 3244321)))) (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (node (lf 14966841503) (lf 837764092583657516) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 7453367386077380771848) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202833862863) (lf 8191210140623480274976) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 95117487743109) (lf 702645113813434392) (lf 95117487743109) (lf 95117487743109)) (node (lf 30239724199971) (lf 125356808290358) (lf 30239724199971) (lf 30239724199971)) (node (lf 972888033719779464) (lf 7305703363693911605260) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 135805726941383) (lf 936849888971980842) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1220629) (lf 981890277923356683) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 1144050658216755272) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 7305766418486741418004) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363537) (lf 130854232637544) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7969822186296669536392) (lf 136351522684952) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104466155454634) (lf 5903633718300100444168) (lf 104466155454634) (lf 104466155454634)) (node (lf 1108007568621060246) (lf 972859989864153110) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3195139))) (node (node (node (lf 1409359877) (lf 3260743) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454623) (lf 15302295606) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167501956) (lf 8191291192222633558024) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1585320401457250336) (lf 972865487422292000) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 647179) (lf 1080947480969019403) (lf 647179) (lf 647179)) (node (lf 11879620745) (lf 139653278580790) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 8191210129628363997196) (lf 1679437) (lf 1679437)) (node (lf 16040878251) (lf 101166881767472) (lf 16040878251) (lf 16040878251))) (node (node (lf 117108525670533) (lf 1144024265575612488) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607919) (lf 1144050660230021222) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085556881) (lf 1071938082557460500) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 972881980096708670) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 9371810764144247308312) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866527) (lf 7674539163777948139528) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709622493385) (lf 7453250302382673575962) (lf 123709622493385) (lf 123709622493385)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 2617548835) (lf 125357748813896) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 7305586270103599759372) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345441441) (lf 972867686445547556) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 3288473613) (lf 12080037899) (lf 3288473613) (lf 3288473613)) (node (lf 12550791339) (lf 1144039662160953402) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 8781650055176219508748) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 882809992917844030) (lf 15906676909) (lf 15906676909))) (node (node (lf 1253401) (lf 1035951066443415563) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 108862389141536) (lf 12550824083) (lf 12550824083)) (node (lf 1794259) (lf 828753600967917590) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 972885278631592004) (lf 2105581) (lf 2105581))) (node (node (lf 88521223397517) (lf 1117015863091527704) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 7969732104954111623176) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610379350171) (lf 7674737332057157451802) (lf 122610379350171) (lf 122610379350171)) (lf 3293463))) (node (node (node (lf 9740205143287027277830) (lf 3252619) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15369281699) (lf 136354073051226) (lf 15369281699) (lf 15369281699)) (node (lf 57730333810761) (lf 7010483400919983849484) (lf 57730333810761) (lf 57730333810761)) (node (lf 1859747) (lf 7674737338654227218470) (lf 1859747) (lf 1859747))) (node (node (lf 14027071633) (lf 105557411676171) (lf 14027071633) (lf 14027071633)) (node (lf 130303739076749) (lf 136354744238144) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 7231844334202947633172) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 972886383511928902) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520954929289) (lf 810733705034432536) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622837) (lf 7305541231908302716936) (lf 16711622837) (lf 16711622837)) (node (lf 14967054547) (lf 7305766419586253045782) (lf 14967054547) (lf 14967054547)) (node (lf 1153061708850118846) (lf 936859780147445834) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4228128799) (lf 1026926278626246684) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 855785093397463048) (lf 13356277955) (lf 13356277955)) (node (lf 15101305037) (lf 828759099197227040) (lf 15101305037) (lf 15101305037)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 7084387488397454164012) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377215173) (lf 882780300735184904) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070879) (lf 7674728328156437577760) (lf 14967070879) (lf 14967070879))) (node (node (lf 95118293049477) (lf 864774700399067160) (lf 95118293049477) (lf 95118293049477)) (node (lf 88859811120685952352403462) (lf 116561117970486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 792710507210866700) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108016365720846502) (lf 8191210146121038413866) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 86321931657363) (lf 1080969471201902603) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 9372026965513663807564) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 882786897804951572) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419117745) (lf 882809987549134910) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 50031738724379) (lf 1008889885857595416) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 7010438362724686807048) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 6272613645666841002010) (lf 1777753) (lf 1777753)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938193) (lf 1008908583192756282) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736542807803314182) (lf 8781623031379431981064) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123710025212113) (lf 765702103586127908) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1433745) (lf 98966515712011) (lf 1433745) (lf 1433745)) (node (lf 101166882275492) (lf 139654620758070) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388872717) (lf 882782499758440460) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723248810) (lf 7674728336952530599984) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 7822122132367603810436) (lf 123159530496096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766673) (lf 84671790792716) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178546321) (lf 6125039690877872898070) (lf 132505178546321) (lf 132505178546321)) (node (lf 2040055) (lf 7453376426261984362564) (lf 2040055) (lf 2040055))) (node (node (lf 981886983952629915) (lf 8265042148516679974936) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9371810785588751483038) (lf 828750301493461000) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 119311307448473) (lf 7453277323980437848090) (lf 119311307448473) (lf 119311307448473)) (lf 3244303))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 12013838499) (lf 1144024268595511368) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 6272586616372495335436) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445746397716005191840) (lf 891813892429758502) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 5435957257) (lf 112162266251275) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131685) (lf 954873085050814528) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 828744804740546580) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143398363182) (lf 972881985465417790) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143619768329) (lf 1144037459110920203) (lf 18143619768329) (lf 18143619768329)) (node (lf 99517816152213) (lf 111063425695806) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 6494019608349008805910) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 7969903275824812474438) (lf 2089087) (lf 2089087))) (node (node (lf 88521223348365) (lf 1117024659184680984) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695665) (lf 7674593206973476683784) (lf 141300197695665) (lf 141300197695665)) (node (lf 122610245001371) (lf 8191264180520473935898) (lf 122610245001371) (lf 122610245001371)) (lf 3195163))) (node (node (node (lf 13490069641) (lf 3416479) (lf 13490069641) (lf 13490069641)) (node (lf 12148121765) (lf 1080987067951743072) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614661) (lf 8781370831999322030092) (lf 114912455614661) (lf 114912455614661)) (node (lf 129757741858980) (lf 7969930279830390702118) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1543675923) (lf 15301926966) (lf 1543675923) (lf 1543675923)) (node (lf 1062944631225090188) (lf 1117024661869035584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 8191075026037589147668) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 936859785516154954) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119309428007063) (lf 9371648634557661675544) (lf 119309428007063) (lf 119309428007063)) (node (lf 136902151184537) (lf 5903624711100845686792) (lf 136902151184537) (lf 136902151184537)) (node (lf 16577716441) (lf 8781505945485701529622) (lf 16577716441) (lf 16577716441)) (node (lf 17249067257) (lf 999913473465630800) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375596059) (lf 8265042150715703230492) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 936849886690279432) (lf 13624729795) (lf 13624729795)) (node (lf 14832738461) (lf 8781442900588476366880) (lf 14832738461) (lf 14832738461)) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 53330676293657) (lf 1117002670293975084) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289221) (lf 7969885227341442498568) (lf 117111747289221) (lf 117111747289221)) (node (lf 9371954918371161129118) (lf 7674737335355692335136) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 774704907479523460) (lf 116558434197528) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1035923583015338118) (lf 136352327270454) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 909828289194442764) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 891806191687614506) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108525670547) (lf 116561655423048) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446957) (lf 139654621462654) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858317001) (lf 8191246162823429537812) (lf 114912858317001) (lf 114912858317001)) (node (lf 9445818464107209818288) (lf 7969885257028256448574) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 87421711769747) (lf 8486340027006813945880) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705591) (lf 7969669054559328321544) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711885013) (lf 7231844337501482516506) (lf 16711885013) (lf 16711885013)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3490125) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454617) (lf 116561118920768) (lf 123708011454617) (lf 123708011454617)) (node (lf 127007083520195) (lf 7010429357724455305228) (lf 127007083520195) (lf 127007083520195)) (node (lf 141302345490641) (lf 936849888569327652) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1695879) (lf 136349911932956) (lf 1695879) (lf 1695879)) (node (lf 101166882259080) (lf 1026926280639512634) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724082885) (lf 891789699013197836) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974509) (lf 891809490222497840) (lf 1974509) (lf 1974509))) (node (node (lf 7822230220957885309060) (lf 131955623518320) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174817457) (lf 114358605185036) (lf 16174817457) (lf 16174817457)) (node (lf 8855378520966094717072) (lf 7674566193072293806102) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303956299961) (lf 891820485338775620) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143888236565) (lf 8265060162915189489688) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 7674566185375712411656) (lf 35738356162593) (lf 35738356162593)) (node (lf 136903761928345) (lf 936849887898239002) (lf 136903761928345) (lf 136903761928345)) (lf 3178773))) (node (node (node (lf 581639) (lf 3228009) (lf 581639) (lf 581639)) (node (lf 15235080355) (lf 123159530864736) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 7231817308207136849932) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504023779) (lf 101166210678822) (lf 15504023779) (lf 15504023779))) (node (node (lf 9731940489) (lf 15302295563) (lf 9731940489) (lf 9731940489)) (node (lf 1351106279510458380) (lf 136353670496320) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854109071898132620) (lf 675621314945531924) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194287) (lf 891820490707484740) (lf 16175194287) (lf 16175194287))) (node (node (lf 48930482233365) (lf 139653278654590) (lf 48930482233365) (lf 48930482233365)) (node (lf 99517749035156) (lf 5460866824533992112136) (lf 99517749035156) (lf 99517749035156)) (node (lf 121510599237781) (lf 855785094336987158) (lf 121510599237781) (lf 121510599237781)) (node (lf 210015244501054) (lf 8191291226307494019142) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 720662262378037388) (lf 1008905283047260188) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027620231119024) (lf 6494019600652427411464) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 999920078253801626) (lf 7010501426313609642016) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375389))) (node (node (node (lf 221195) (lf 3506559) (lf 221195) (lf 221195)) (node (lf 15369412773) (lf 1080990366486626406) (lf 15369412773) (lf 15369412773)) (node (lf 119310502125705) (lf 8781397853597086302220) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 999890383721447462) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 864793387331960843) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 125358554284104) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 7010528441314304147476) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913457) (lf 972891881070067792) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715094446217) (lf 1116987275788779544) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576050203) (lf 7010429355525432049672) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577667223) (lf 882787997316579350) (lf 16577667223) (lf 16577667223)) (node (lf 17249018097) (lf 1071975465952804952) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805829783) (lf 1117015863359963164) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 1071957875511640072) (lf 15235375299) (lf 15235375299)) (node (lf 69825498701915) (lf 936849888300892192) (lf 69825498701915) (lf 69825498701915)) (lf 3375405))))))
set_option maxRecDepth 524288 in
private def p32384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c21c419d80fe067214bc05d052d0a5602e8294828b016c0a2414380b6050a0a0c05b028112560418494811701f4045449981061262405c87110151f4e43887d2900321dc400401390de004a41ac86f10bd1f0e43787c28f6b21cc3da482790e620d2412c8271049205641388148fcb209c3f2485790b2215a425c859109520fe42c883e8fc721643f1483d90d620f240cc81910cd214640c88609087206442847e99032210a3c8c8650fd11e3e43a878e80271e44009478f8f1e004a80fc0d300b2407a812c0fb00b64092800c5f52001097e39b825e9fbf013c7ef4faf81de3eba14fc065053d112e033844a829b018c0a6407b80c201ea855c73520093ede0238fb69f0701947c150a98ef61d52831c6cd0ea905c603181ff02e2053280fd06300d5059e0ff806302ce407a853c66d0051200e4358802a08b035482250a58f123e22851c06303fe05bc0a650a18b523f1284fc7810b463f1284ec6472137193c3aa5099840618f412250978c3e42562a785e0a1271b1417a50918db61de43b9484f81de14fa40bc84f102d423e3a883de8f4f07e43d347d590e61f523f5c07d019e0b7401b808884d31ebc43787eb04d1423607b81510281422e07f80289f2b011c7ca429380ba0a4a3dcc061211502c63dc80b0a117169c2d1807aa11303c427d80c6a05b03c427e80c693d340b404649e393c60e744f45087865a031a842c0e9018d1f1643287c4a10714cc39150818c7a164283fc8290f3d41f607280a4a0f7039404f5079905620de43a8836a0ef01340505075861a0eea837c1f500fe41ba839c04b014d41c61b187a6a0df03ec1b187928ff71e8c3fd45318a62031a819c04d013d287602c815702851ed63da80b0942f285c50e839f14211eee3dd82928fe701643f9501d81a601be02c806e8fe700c403547a780b21e9c42787f305220034001901c8f4f01643d387cf206541b681787d88ffb213c3fe506b818a150a834c25505e9419e07e904a90672064419502da05a02c2832c30f0e31418e8248220a0c31e8c3d742c186fe0b0282fc081058141761cd83c0a0b721f4407c877101d416681787e68f671ff442787b2a087038c1759042a0af16540b9858a908f21f4406c877108d1e763ce880ca0ab081c1dd505381fe06ea828c39f0701413e27f80c6a09b142c30f5035a06a0f923cbc0df0f2d404e05a9012a097018c105814c8fef21cc3fb47ef90de1fba824c7e70f4721bc3d1504580ba41123c9c05b0f2521ee43d880ca08f03bc326824a8f97030c1dd47b7841e16523c9c0b10f6e1e4c3e581449f9b010c7e65045805e01aa3d6c8750f59410e025809e8ff321d43fc504184720f9281cc05d207140fe058808b205b1ed443987aa8fdb039426787bd809a028a3cbc041013d1e5641980b10f2e1ef23c6c7ed0fe61e343ca879f106240b281ec7b7016140b6816806c905b21bc416503b8fe6213c418503984a20a4a81bc3ed087540d610083baa06701ac00081408643022419088078f5a21d4403503189f2031a817c86f0f9520263ca8808a05b001421a47c790e61f1a815c05b0062034c0ab901580d602c480a879e8fb721943ed502988ee10a2813c317077540960f98140a04721cc3f647d790ea1f5a414c873105120e63ed88651071408605887b70f261f2c0a1501f81fa053280ec14100d6406e3e388730f3d1f0643a87c0a0331e543f947bb8fe602c43ca87baa02f04140dd501590e61ed2809c049013d21a605b83ba8f331e6443443b584fe3f721d9c3b501820eca808c7790dc21dba807c411201b17cc2b2425f8b3e1d2212ec25d04be1cc2805c23b20130cf41f241c7832e071a803c77f0e8d40163bf8744a0070964014479b90ae1e6c41183c2a003151c2cf8fff8262159a3cec79d10360f0a7fec37106b93fee2a385a11ff317d409285669fef01e42484ff5868e04ac1ae4ff38bd21d527f8c78306ea1d227f7c7330edd3fb608581090e613fae42588591025211643d884486870d0c19780c68a8b0c4c169453b8a7602e42a24fe98cea3f9e3a985649fcb1ddc3a34365873a0d927f1c017004a109a7f0c25704aa0e527efc357020204d27d2c3f71f493f761b3835a9fb33f646168459183d3f6e3c0874c9fb33f4c618845d18393f5e3be87549fab02e406182449fa711bc22b8c229fa33f242c84fcf80ce1cf42254fcd80c2039c0bc807a8f9b21943e64fcb868e0d6a7e4c2030e76187a7e3c0bf0051096612b82590e61163639e858d00ce14042254fc58e6e1d127e1c7190e460c3c7e0c50b018d3efe2f784de9f7b1c94395858e9f771e0c3a64fb98e6a1d2a7dbc0e700c20614242807a9f6b05f42e04fb381fa04da126c0b301760922123c24d016a091a2ddc5bb0e993ec639987489f5f19047d6c4fd0a853eae06082489f5303b41a24fa7861e1be27d2c5010959164e2c987270b193e8e32886490ea93e8631f86370ea93e7e27e8543016a187a7cec27f0cf93e6e2c7858d0e7a3e627c9c3f11f253e6627d806708ee0fbc2254f978406190427e861e9f2b0184075848300f53e4e25f8f9189f212b27c7c5510aa61cbc1ad8f8d851209d40144f8b8bee1d5212dc25b05a53e262f787548a6b149429a80c690f321ec43c4f87821606d27c2c54b0a9a00a2384c31f0e113e0e12d8311053d2c4628a85191621) (ReplayFast.packedGroup 6 0x46fc3a884bb224546fe4b391bb8e6e1d144b344bb897646ec49e51bd8efe1d528ddc41d12b1210636387228977100c03e8083126212ec49e84bd10821f94087807f00fa072c45e842f8262238a212c425003610ba8dcc0e5014524a61f88426897724a425d893ca36f1cb433d44bb870a25a403f808300fa46d44a3919b0be617b4498894f0a261724424883d097546d62f385490acd46ce2a4856aa363240c8d7c39b070546b61b48360a35706a40f2516b8da61d6a25cc38512d201fc041807d22d617244a385e70ad6100c20b841d125224c428984b8a35310742b551a78f0e0cfc38d51a58a8e15a28d1c27f06c146863c28754a33f1e14299865ca33b1cac33b867500a60fcc213519b8a8e159a8ccc41d0cf5465e1658394a32b198435a51938f1208e41f051918bd212942ed518f8bd606a42ee4fe9882e3fa28c6c665005117262ff85c8a2d701fc041854922d5462e3c3833f07c9462618983b6a30f048c45551858f0e1d528c1c21f0c654606097856a90eb199443a4385870a1ddc4b3517f8a1a18ca426c5490bb518460d485cb8a9e17721c2c3850c22258c2e58849107a020c03e89590eaa1b343678931119612ec286884c870b0e148b4894e909b172c42687e51092200c1c2894f00fe01f404082df063e24548bf82130472072445e517f870a253c8b7c60b0cb1184636d917f22de1dbc1cb8385129e183c30885cb1092454c42688151006222c03f807d01020e0c48183ad22ae031c38f833b063a0b7c465517f8db643128bed1530ea945ee37480c6a2f308dc11480c6a2ef12ec498517582620d7a8b9c31f05bd45b640188108b970e144a791690b9645b44a3517184fe0d6a8b6c93d22da45be3998966a2db0e144a786050a92176c3b686a50ea9172e03f80830b9545a62f6893c8fbf21ec3ef516785961ada3f0c6610ced0e161c291610ea90e161c2916711790e161c2891500fe020c8ac87e10fbe20f4422916922d7172c4a35169a2c2020c03e85e91262458c25d89630a1a1b6c38c43858e7601fc041838512060e9c3b8876f0bf61b6c4b19169128e173c2e68b46a2d301fc04185c9109220f48b189310be624f28b3c5f512790e1603f8081070a01fc0418813109624f42e585e7128d45962da9004a2c7020c03e915aa2c31b044ac515f8d9a25628aec33107bd456e28b84baa2b301fc03e82190391455e27e91558a72031a8a9c6c712b14156189838b20a9454639d8774a29f0174418882d203240f40048292a29b020c27987b4a297038406351498bd21782884c0ef2211451e1f68461228b10d483fd07f00b1450e33386b4a28317c40f3513f8bca17bc0da8017014144f602080a08c27184c89dc54f0bb544e61028105036544de36884e08cb717547c346558cb61d4432a513582d60532899c1f906c60502898c54f0bca180c2ed408d81fe07f40e681b28073034401c84b7011943ae36090eaa25f031429f50e98c961d52853c20104953db687486f89eb319bc8534f559eb213ac27a8f549eb33db42748f588d1f1a243478730a25b17d43aa512b861a0d12894c3fb07f21cc2893c4d7084d0f6e1ed8754a24b13ec22551238a8e1592890c6e70ed9447e3cf84eb0f694476031820b018d446e320824a8fd31cec3bd860b0ee114763d487e90a3944660b58134a22f08340a651158d861aea889c6f10ed944463308674a21f1afc36d86b8a21b12bc04547158e2e1c543aa510b818a14f2884c6410491441e3be876ea20b083c1d851038be61d52880c7550ef20ee287fc37f03ea066287ec3a5018d43ee186820f205943e63648f8a9f83083c7e050f7826e04fc080835aa1eb1be433386baa1e716742a3900e90331b7406347f590321fd2878c4d7085543be01681c1203d439628590e4a1db0bf434186ff0dad3f0618d8fc0a1d7198435d50e98cce1a6a873c6bf0d7541268248222a1cb1dac86950e3816e02d41d850e18be6159a088c1c30221437e27d853ca1bb1e7c82250db81ca077426880a0879b0f343aa50d987de109a86bc02708514166312822320b2050a86ac47d0b25434e18d86f8a1a304741368028a0db050c836819a9fa73f4c3df50c7a18e0ec2037d02b00dd433e12c828aa19b1424865c3ef089543261d983b10e76431e18d876ca18b1cec3b650c381fa0532860c6c505e542fe3618754a17b1dac18d83b88fab008c083835d0515088607d81eb0f561ec43ea8791033208841be83bd076142ee3d1806aa17307ac0df802f203d42de1f78428a16b0fbc21550b380d642c63cf87c710b142be8178142a037406c03550ad904a0f0a846c5ef0491135e1fa83f30e610bbe02582ef09ae028a812c06b20364092844c31b0eca0ee27d8c7771f6141be1d883b3063640de3bd873b0c161db2815c79f1fa71f1c0a14a1d8efe1d324f4c8570c550c8617e80cf006e0b74190487781de14f243ac66300511fc63f888738f9a0512438c0fb02890c8603e832090df01f44f447bb80ba1eea3c6c05f0f1921ae0f6902a8b1b16342c742c181020b02433c30520dd2196278903690c307b4846485f80ce422242cc1ed143901b62388fd280b30164036406b80b201aa0ccc07f03310a4602e8290811b01f4046419b80fe066a21bc05f086d10d602f8434811301f404444978106125a219c05f086510ee02f843a8873)) (q (ReplayFast.packedGroup 6 0x48be2f581e6a45b0fa42288432a457093c914c3070525448609d81350ffb17d42b247dd8082037c03d47db9f8e112a3d9c50908951ec63bc91208bab1bb4333869485f71324160c3f1095906662ea81ba801b0dfc16c82c10332000400682fa85831f743ed87fd0f620b04001808885f70bec3d9487183e621c2913c55107fe1cc28f7c0b307e20144014472186060a5a38ec71d0e9e1c8224ec5e9093a184a836c1f301f606fc0a8906ca0a7078c8299140a3b71dec2cd91e123b6059c8f75225a2f2486a911c7330e894886370921f8e721db290ec7890ea9486e2f88658a433153c2ed85010b29485e1ba91f4a42b1d4c0f181e10092028a909c4a509c1484632f8674925319dc33a80531251483e33082c50d6d48361a5812106bd482e368809d05e94826204841b0051481e1ce83c2a40b0134053520384ee0d82900c7830b721d228ffc4430d35356e6ad8e5106c63a8a808c739202147f63c191fb8e6e1d1a8fcc5a90e9943be0f590eea3ef1cd43a351f58f061d1a8f9c5a50e9947c63c482dea3df151c305873b0b1d47b611f83e4a3d71b1c3aa51e98bee137a8f3c33f0e45479636c871a99c316ac2c74c3d99d633840e08c3ca3c716bc2b251e18bda166c8cd51df8a9217828a3c75303c518be42b862e98cb021c6324ced89de451a671c65f0e6130fe6718c3f19da070c6374ce399c636728eec2af07c9476e3058656a3b31cdc2d687830e91338e67181c518b930fe0df81c1187d475e13082630e61475627783ed087641e424c51d389e60fb4343843aa3a3020c27887b4a39f033c06c8b64a3970da40938360a393038c17280a2a363081c1c581b2a30f03b45a3506f81da080c0634ee59dca119c77f4ecd86120b8c4b1c25505a52566022807a8a4b461c100824b048646c429291c912c61cec4ac4963840241bc1bd91bb12c60ee405e8317061a0c4c1ca81cd034a0d7c13e826d04ee09fc01491cb1d9a1e148e6c6bf0e353b367668b28a3971cf433486969d9b2c0458f8a2115be2c7436a8ecca3930dec8dd8963040241bc30583b906260e540e6835f238f09fc58d4ecd863e1a8476651c58d0e3d924a3c5510b060fec3984525a30e0dec4b182010486092c83785a30a4a182c32083b9017a0c4c1ca81cd034a0d7c4a3827d04da471424845258b46080483785f1238e031429283b90ef6194a8e3d1bf0402454c1ca81cd034a0d7c0b8827d04da164c8e2c43d005146fe0319176a3630804121824b230e0dec8d891bb8be2166c7ffc5471ffd46c6100831b0772461c4a086f1018d467e395869a92c71ca41a38962a30f0804125893d8e6e24f24a3c2b106be251a8bec6bd0d8612b28bbc0670b2545a6284876ca0ff13a422d907f08711a262ba83fb0eda1a2422547b385b21eca8b1c04f02751ece04487b320bd4586349829e92c708041d88963016e092a49ec5a512794436065802d2212190429e81bd2219457e01e8112a2a70c4c06350219f4a1b0c35b4ffd821206ea5a3c201018d2cde02d90208ff71fec82f496984a2417a4b3c0530051258e1d883b30636182c4acc77b0ed9253e30583b2928f0dec39b893d8f021d12498c0e7030a01ea48ac4f70d0210d2403c8070645140628091be9207081c1c583130761238e1c585449197166c2d18426917b038c051487b8bee02740f34845908a0f92424c50b1f4d211687d865c907b215c43f452b86620f9225dc3751f7510be091835c870b09dc1ad42e182560da41ae42df8bda1d520e5c5ed0ac904fe07f81b2827304fc00b81388393259c17081c90f0210bc0e5894e83930b841c28963085e1f8c03e82df117a01fc0e482130976072c4a79169233d10be3f1807d05be22f403f81c912ce20f44a7821710890e16170883f0fc60b7c45e807f010601f40e48213085e12ec0e5894f22d21974286852b22ed072e3f1807f00fa0b7c45e81cb021e212c1c289690106172449e91b5128d10be170807f01060e144b4884b107e20f44a7842f0b92458c4a38ff3126120f64b385b1127912f63948ffc85c34584402807d0102256447186610cee099c14282e111950b7e16f894f12ce1e0443d91ba885f454c8af896322c624c216fc93d010601fc1c2896905be251c2e48849107a21ec2fa842f097922ae2b2872b0ce912f625d808300fa15b42018411097a24c243dc9670b3e24f2422c5ad11550b7e4b385eb22c21d543c189150f02253c1c2896905be01fc040884512060e6c1c1880f103a0f0c471821f230d21164b385eb22c21d543c0894f05be471403f807d03522cda41dc549201d12e618983b8878b15242b242df8bd6259c16f917d12c50b7e2f58967070a25a4445807f010601f404091610eaa1e0c16f84b9122a232c0f281e7034606a40d3821312060e6c1c1880f103a0f1418e87370a9e0be417a827904b20b1401483b7095632a23ffc5b1236912e62f58967070a25a403f80810f021e0c4a7891505be232c04e893122c620ec43d8b47035246c216fc9670f0624543c0894f00fa020418f82df0ffe2014422883f12b212e449e51c58bd6074c5a3517d8efe45f25a3c967168e1dfc8e1c6bf0ea92d1e1c2807f010602045a384a50d8617842ef8daf0e561ad418a850b0df12d1e4b1862100fe020c498851716922d1c27c91c181ca150225dc4bb127946fe1fb844a8977) (ReplayFast.packedGroup 6 0x221c0a7927312663c1c9338d7924df055c70a4933912602ec059806700ca018c0108015048a092c0e681d907b20f2c499875524de10a46bc8e671e22219c6e349338eaa1b343638932a4e7221c1e48473113a019c031927302a6361a939c89d079211cc938c0671a4149be364896a910f0f2444e851b110e4944239847100ce018c6c38f651a42061c01780f721663892928c893116146a62a385f3235124d639e9236911b129435a4887879211cc238889d112622c403381831ec90f2644e85131126019c03083c90b2e16643148935128222c45de85f302f6466a1e4c5190a26227403080671842221c287851b183e49440a78183030e2e0c5de806100ce018c5cd81ed01ee01945ea80bf017a02ec59b830706060c1417e8c2517c2300c5f3876b0792187c1db85c3071641b45d6488780c2019c05f80bb010601fc443888d18362eb436485d724db187c3bc8b62a4a3019c44e806100ca2f540318b9b0a1e146c05d80b324a22ef4122824b0796300c0fc8363060a219c5d681cf039a2dbc5c1807d01ee1e4a928c44d1126019c44e8061183e018c5cd8c2308ca30349338b8302a222c2456c6d1013a138a44ec519113a224c4b5489d889e116c22c84570a1e144c28d850d089a224c05f80bb00ca0184010801524a22ff461a926917b6305c5b288ad084e17040a7889d0c3e1de438c8b630ed62ec44338c08915b116422d80611126113422b8c35089e305c9338b8d24a249a405f80bb0166168493687870ef2092c30f88ad02a22272936c06108b2115c22d8c35089e305c2ae844d0eaa2d9601080150d921b1c214489d88b2116c0308893089a115c61a844f182e499c5c6926924a202ec0598b65115a061c12285c1049622742fa83d90ea9499e0c185610b812d960f685c301ee41b40a18bb10f92175c41b8b651855492e39c924aa0f3061c1254ba78d0e24ea5bbd07909292d961f6849496c702ec00e8f8b03692d7e39d925c926f247c5bb8b5f03822dd248fc91f16ca070c5d3491f838a06fc5b148f9a4c22fca47ac8f911e9224e5e1893713d2224c2d4859f123e02ec059814f0496007400a9267115a49a40a8914502760dbc935c06700c22fcc22c8bfca28b019c0308b8d08b22e0a001c01100064512934c06700c601845d184591735499e033806308e6116c6c381571c4922b60338061178a11645de489b8b3e227a449c937113616b4449489b93d2226c49b91fb0efe16b4456489b926e499c2d6889aa4cf16a449b52658d8e19d244ec8a3115a144c364889ca4c7019c931845b08ce3452931c06700c22e0c2278b80a4a7018c030925291f3146447c526188b6119c76f525f8f3e20a4219525180ce01849278f6708e63082927c45b08b230e2926c6cf0ea92f0e39b9216926f24dc4f48bc3249a019c0308c3308b63d8a926c73724993c1e033806308b6360c0ab8e20915b228c28c88ac978727a4286925f1e0e24dc05d80b300c6018400e801511362f0c1ba836f0496493c6a08bc102a61cdc67a925d02753c1e49b837924a23c1a49bc9e90a1a24dc033806306f249442c94937a4be1cdc49b525f80ce0184248517780ce018461b8687183d27a68bb873713d249366f087770e8924de926925d126d493692e889e9bc302fc05d806700c6493430f4d4d9a9a2f3c0ab8de0a4bb019c03185470b2124de49b8599123d45de03189e922ed494605f80bb00ce018c3a687770c3e1cdc926c54f0b212f0e05d80b300c6053c5e1925102b6058c9268d3aa4a32f0c0a780bb0166018c6b38157249a38025e1c14f017602cc5e1924d9f76092a5e1d24d00c601845d0cbf902b22e524f4d25113d216a45e18ba0a4a733ac9298b7d00c6018492dc1511729494e0318ceb249b01845db4ceb99d6055c0ae8cd699d733ac0a98d3aa4932e740a88b86978702fc05d861f0b3e15dc92d8bc30e8649741ba92490bd2494c3aa5249829e008400a842724be4924926891ea493053c033806302ae4924927525f80ce01845df8c31183a3044229924ea4a702f436480b30da20d14032806106de494c15c525d817e02cc29e8e811fe5496e05d8577029e02cc125837517853e060a98d649743167c5d04f6982ae380a740c0bf0166150c67bc6c90a792e862d489e90e6e2e845e1c14f017e02ec059874723ea1dfc125854324712e862d489e9029e018405f80b3003a00543a18f69178630bc5d085430a7a43e409b4bc386ea053c00e801519ee39fc5e14cf780ce018c6c98d851a8611849274bc382a6055c67b4ba180c601845d08e8117853da60a780bb01660dd41254e8182a22e2a73fc36f027539ce7b48e7f1ce61a047404f699f023d9c3418f689f031a143438f8093d316b444991fd112a228c92888b30b2e225c1ce875f13d221fa92cd2530ea9495e1e09255904a2202449c36f1125494e00a801f0d9a1b4414552519fca0dbc2cf88d899a7019c032806302ae05746698cd90d0a337a927c9231136087c4844cdb82ae057466d524d9c2e11b4715524b80ce0194370869ca4933604923c4611b1949162658754a4871d542fa85f7084d49062f587549fcb1ccc7f2523f80ce018c030923d9ac62fcc0ab8dfca4771b3c14291b7a36e0d6a91cc06300c235945fb81571bfd48de0338065246b197c34d52338d621acc34a523185fa1eea3c6c78d0525))) (q (q (ReplayFast.packedGroup 6 0x114c5f84d1f9826114c61a4d1d88da3d92619c0671ec12e2e2f991228fa71f4c23884731ec91f4e7ae84751ec113ce033806109e62e0c3e98d1b16ef11cc69047d389e605943e94b5f8be621562a3856a8fa701840338b831a3e348423a8d1d0c721a76449895489e7059422680bf01660194279845b08aa118422f8d2b1a52345c67e8d2d0c72150c29e8e81095e12fc2658d2516ee2534343869d1a5d13ce279893d112513ce0308b8b02ca1f4c4aa806300c213cc2d3818a8fa701843e9845d17191f4e0308b8910aa18e43e9485580c22e2442a87d3a28a2e1a279c63d0c822e2422b8b8682cb018431083c909e6224c3e98165170e2e2c5c4885500c22e240328b791716019c5c186211126113401080150b4215dc5c684530d0a2e04215923712c92d6e417882d0f9a40f4003814290ab113405f80b30a7a12bc2a180610b8217cc2a3856b097e2e14030806516f2019c5c18b8d16ee099e342896482cb1f4c310889309e60f2422680bf0166019c032806104ce059460e8bf3183e150c74081830b82157c8c288550d3a1a644548913843e244a42ac06100ce02fc31080b3089a30742a18e81183e060c2e0855f00ca019c0308bd518461a743418c248fa7188444980bf0176019c03185971282164c5af861f24ea46d2133c89324ea099c27983c9089a224c05f80b302ca21543e98b5b1cd2150c74092791866491293cc6d300ce019434086991152087c8d389129cd30f24279826710aa1f4c5ad806500c22f5c619c68718652d6e2268893017e02cc0308b5b0a8639a46164b5b889a224c030927924ce17042af8c1924fa2d6a93fc453182149f6740869c983330ec2298c18a4f3113405f80b300c200746168bcf186e14f4740835922c61c3c881524580ca01845ed4c338da6224c03380650d3225923e9c4f300c21f4a42ac4f300c221543e9c7d317f9215627983c9089a224c05f80b300ca01840c18c2d18662f6442a85430a7a114c34284af182612fc6148b7712c92156279806118691f4e226806109e62fe40328bd11126008400a84530d0a2fc42b0842b126a25920b2c0610c6221543e98165248a22c293ac599116249e44a05245a48a2fe40be8bb6a48b060c0bd8bc084cf13cc1334eb78cbe19da133c44d1d6e3a0405f80b30a7a150c133806500c2491438b9275057549ee2af8754a4eb1d5400e80150be617dc93d8f70a4bb1cac3928590a48b0194133806105713dc600e80151f1604da75bc3c900ce018475b8fd918613ade03083c917ee11344498e69a4ce2d6e608845318610c860c180bb0166019470b8e6920f209141ea81d71d6e0ef40de8321196924ce8a6879e917f0c1483844f389e624cc1e48893117e2d6c4a08d238e7a49725aec44d017e02cc22a845f1e9e3dcc7be85430a7a12bc25f8b771ee12d6e691844d1126499c5ae845516b52d760338b5c9a4701940338699089a224c031847508da11846919275017e02cc0338f631eba150c925873d1bc1348e05f80b300ce49fc79d8f5d0a8614f4740870f248922fe27989330792113405f80bb0166019c69188bf08ea11b493e927f1e763d7471085430a7a3a040bd92818496132c8c2527f912602fc059806724ce060c79c8e150b82150c740855f207d49f6236844d1126019c031927d24eb499c0c192751af149f6069846d08ea113444980bf0166019c0318d831e763d740ab853d095e133c65e802d00d61e843d6808b037a22c400e801524f249ee1b6813ca4f304ac47348bf889a224c05f80b300ce3d842a18e8124f21664235894111623cfc2b1812502f622fc7128219230a246293cc0671ec23a0405f80b30a86018c6c388931eca060c2e0855f207e389493ac1571161348e22a84611a462d6a81fd18520f1348e22f8893089a24cc279926708c202fc05983c91ee614f42658e810a86019473e89650d0e1a747bf44f38792113444980bf01660194279845508c234a467e8d2d1a2e150c29e8e81097e132c2578d2516ee1a74697868712c9334e02b8cd303da40525bbc3ed09de02fc05d867f2496187c2e18b77087513ce49983c9089a02fc05980671a3634842a1853d1d0211d423684af1a3a345425f84cf09963464620802d019613cc691869d8e1e1d52279c08300ce34840318cd900ca33ec02b86d3060e1a0c2798699234e41e44898cf1043207b481f46998d3a1c9434c523f8be6466a83cc0bb016641e2499c0671266341c2308d0c926724cc93a817d247d49d60339273a4e611d4936c45f1de548fe226889300ce49b2499c44d1126018c499814f0b3248fc22a92750b82158493bcd6102ae37ea93acd6702ae3802499c89300c601844998191116149ce77784611e1124ce226889300ce24cc936c5c10ac236866d08f0788da11547794da19dbe11847744c739dda2e9e22a8ee292670f2422685a112661184781844d017e02cc2a1846108aa01940308021002a3ba421589351cbe0af43898ba71e1d24ce05f80b300ce018c7768d631de237f429e80d3126636ec07d88590f9a1e94035802d006632742678ede92673a0405f80b30a7a150c05d926d017e02cc29e854300ca01842f4889d8e2a0af21e4c06700c222741e48bf3110f11cc779451b8a3636840e18c728a3707140df8c6087930f242338471113a143c289851b0a321134449806700c6) (ReplayFast.packedGroup 6 0x14fc0fd864d0c8a38740ab888300021c5475c4495a50e113405f80b3004200544508495084e158441b845b08c220ac694483780c211340108015084e158405f80b3228a2e1c415c8cb0a7912562268887250e12540c18561003a005409d8359004210ac6c581650bf6336224ac165114211349438b77092a17bc4158461116634a2415c4af09ea01940308057170e2de45c684bf0d0a2e1443283ed105512565bb81651142221c2269287092a118441b4b7587ae1d5241bc495095e13d405f80b300ca018c6948cfd19be133426584bf099e150c6928c4301060fb401680cb105610ec8e98d2f0e26340c17e8cd3207e33e2415c82b106e125a24ac061095e13d405f80bb0166019402b801d170e2de426684cb097e133c2a18b8507da2e343428865105620dc24a85c30b8a2dd40da903f03cd2dde450806108b611645c648a180ce01844508cfb1a362ddc5c14cfb910e4a1c0b285fb089a008400e80150ac2362c0c1842b02760d6466cc67718e7019c031872b0e4a16524a2c39d0eb92286943844d11421914459c4cd21d1228622684cd00ce221c94381650bf602fc05980630a8614f426584bf128a336468c81fb09e231cc2ac85db0b42019c0318cd900c22e0c2fd903f19e216540ab873b1142228c2ff88b298e7019c05f80b30a7a25142678c4100fa132c266875500ce018c66c806519f601845c180bf0166150c02b87430e2e1704680814f000125160c192670e8631ca443c44d250e02fc059806500c2251444384cd21d2227644e8542910f01844438d071c862fda683c88708b649aa443c06100ce2fcc4438eec928b1134943816500ce008400a87530ea2157421385ef099617a42628b6325224a3c6838eed1dd636ec93785c502fa25143138dfca52301843a98021002a157421387510bd22d8c26284cb0bde2fdc5be8bf5175249bc2e2817d128a189c5db528f889a008400a92870aba109c265845b1c854a36397928b8e5216520bdc0bb016607640bd8244a50f0594941c5fb237d49f605e80bb0f121dec1dc400181aa0bf43da8b370f3e00040354f7d88ba11a46064f4d88b63bfa68ec4711dd91a76033806125124a0a279c4f31e7611d479f44f388d63472201c45508c2117c7a74165889a13cc34e816508064a1c22d845508be3df493e8f4d0c6e3d1a7bec403250e1a740b28f7d2512117c2308455089a1d542668f4ea513117c230845b1ee54a1e0b2840300ce1f4c34e816508064a1c7be844d00ce18dc9458f6508da4a2479d5039860640e2945c40308ea11ac34e8165250e18dc7be844d00ce3cfc944c4cd0ea924fe45f8e74899b02fc05984cd16ca14fa486c90d063e24fa943c06725113df60338f7d250e18fc944cf6308ea3d9a943c0670fa53df622d846108be3df431f8f72a50b07e4838440382ca019c03084031fb2308c033806125073f6461a806700c23f6422b8c30a4df008400a926ea4fb008400a856324eb17bc21350638d0e22a2201c69d02ca46fc22680bf0166019c03084030a7e418c93a845d08d249f46065275a0c649d422680b3017e14fc93ecb651f4149d60338061248b308c2288c16a0c702cc22680bf0a7e18dc31f806100ce307c2268755186a2d942298c129c3700548dc86cb0ea9100e0b2806700c2100c70d8e239a3e307a70dc40300ce01846be8c0d08d2308a6bec0611af921be01b886e9afb114422e8c1688071a740b291bf099a3e820b2c69d09e611340338061004200540b284030c72192c5fd8c21030630e42299275182931ce2b08e228807059434e84f300c2100c6398c3909e61a740b2840318e6113431a863b1afa113c70d4e239b163dc270dc0610eaa305c6c5c5611c9135f6201816500c213cc34e8c3118e711340308021002a11642298c11185e2fdc2b084271c9218ec0c18f708807059434e84f3089a019c0308021002a30745f98c21030618ec201846524ea3032201c16500c2019c61141658d3a13cc0b28d7d0b36115423684670806019c63986391ecd31ce0338063003a00546398f5f1b02060c31e813b026e387c1ac81bd01a6055c0f68d8b1c8d35f634e84f302ca019c70d86391afa060c7118eed1c8711847814e2380ce116c4434d7d8d3a05942798e1b0c7618e42268067004200546be927524c23b8a6bec4f30d3a059470d86390c7a18ec71186351afa166c069844d00ce018c00e8015027604dc1ac81bd0eaa3924922845b1af2418c721524581a6018c6bd8e4520c707b46c54e498042005421586cd084d388e2268067004200547118e290ac210ac213818320c538a66ff845b1bf9388e70a845b1c2d386e2268067004200547248e2308b638a470d924524eb1584937c42b20c6109a922c18302fa380a70dcf490c9a386a714c64f0c9638a2711c0670042005479e8ef11c46158421584270306193c831c6cd1ee139266be806700c6007400a80d320c63cf47788d850ac2060c0f6813b026e0d640de8d8b1c91418e226845b08c23ddc322864b0b363d44734c021002a10ac83184269b1741243f94d7d889a019c0318021003a00540a78d7d0ac210ac21381370d9a3e2c327864b0c7638a40ab8d8508b6362a714ce2908b6388a6bec06700c635f422d8f3d1af218f49374d7d9afa3d246bd863d02ae385a6bec6390c9a35f40ab8e1a8d3b059434e4d2d97fa)) (q (ReplayFast.packedGroup 6 0xb541778be106460b9428c851117ce222417e80b085df036c030806700c62e6c0f680f702a2050c81787e70f921fe40328bd501760074040830304a22cdc82f850f06fa088c0d981bf175900f60308067177a02fc059853d0a861bec17783a1006a00f45b784cf18190e8625787ad00c2019c0318b9b01ee01945ea8057028a2dbc2678c0d09860c8c60d8be107d60e82191c0b3002a027c16a806500ce01845ea82e517ce0bf406c8322828b07140a242ef895e1f043d6806100ce018c5cd8bbd02a203dc0de82ef16de133c8af8c0c87430204128878e85df00d40a2c0cd0115044e03380610156307c0318b9b01ee113405f80b302260bbc83c83d9028a307429e8e811f15051683c83bd00c2019c0318b9b0796300c0fc806517aa0f545f382fd06c605143e7881707421d5c08980dd0c861e4c433807d175a073c5b7464380c2019c05f80bb09d6143c27385111842306c4a8861f0b9a1afc44342ef80ce01840558c1f0c9a018c5cd864f01ee044c2f8844d0b3639a46814113830e0194033806117aa018c5cd80bb01664264121824518420f541e5864d03f62f9c6018c1d05fa03741b184eb110a1e4a088c643237d02ae030806700c62e6c0aa8597021e02ec00e871701562dbc0888bad036a07540e7818b2336227a088c06100ce018c5cd8155021e1c5c0558b6f0b2e113405980150222028404f811305de1b4403380630b261d541ec864304990bbe033806109a2135460e84631819044e030806700c62e6c0aa8597021e2ef40c581bf111d0446030806700c62e6c0aa80f703e6050c3e487c10fae02ac5b78597021e02fc0de8113033600f401d8c0d179a0bec60d85c5184204440c5889f0bea466a088c0b305de018403380bf0176008400a81db0eaa0f6432182ad0c3e2f9c8cd8779121a109c04e88c4815701840338063173603dc0558bad03e63f4c08840ab806a01840338063173603dc0328bd5017600740da81bb037a044c3df87c30f8e1ebc8998143180602ac1c5808919b22f8238bc59700ce018c8da85930bf6180c24ac8931281044601a81108307008400a85ed24e90596395856a8003113405f80b300ce01840b29287092a000441b8d150a7a150c7408d1711162e0c030806711422ef4611818300ca2f5438b882b0e1e309434189129057060c415491380ce019434c871b129a22a43c389128e2f060c38b882a9117113474080bf0166150c033806500c6018427a888b17022f4c5cc8c17030622840fd8685177634945f287130d32306493c894c9a4b1a1417e80d9229e10ec00580112461222e22684f5017e02cc29e8e810a860194031806107d2114c5c68ba3030622840fd8bc517b6222c387882a9117019c03280610d32306402b83070d0e2534454888b087620b410e903c9a332d7c2e04d178002125467ec06700c233f268ac4950002340a683c06700c22eec5df844f1779340e03380611a02340c6064d019866305c2278c30906f000424a928700ce018441b8d01181a2ef43268d03983a11946114d0180c234045dd864d1866305a680c06108a634043268bc49a03114c2278061186120de000849500ce018441b8cfd9a5a2fca67dc64b19a61d5266cc2d905b62f9c1568bcc906f4a1c2cd883699a71d3c05f80b309a6386c29f4b7780ce019449cc73d0d3520de9438495000205942fd8213106e2ddc3a786590d86113405f80b30a7e1b1c49c4837803a005432285ed0be220dc0c181369887018c0308b99089e2e72619c45924fd2dde0b285fb18e6125400092870eaa192c41b801d030600542cd813b06b219ec49c4897889e305a41bc06124c62e1a3c8c06300c200ce5cc845317450006943803318660004190c64b0c8a1d52000cc3300660c842368001250e113405f80b300ce150c41b87911a422284712483798661134019832108da000424a928700ce36840338d21017e02cc2a1853d00ce018c0c18d8702ae20dc0c188a316ee17048c288970432223c098837a98670c842368467000230ca5c2c15716f341240354b77803a00542af81370be21702443d1a1207d00ce190846d00021e4401992708f2312544434033864200cc236846700024a1c0b2844d00ce018c00e80150306361c7b081fb1d02232c3108e2501a6055c03587a50f22088c0de859b026d232e3268e808643000424a8067064222ce79c84731e7d14961e585248643019c24a80011dbe4a1c68a80631af2113405f80b3064214f42a18e811166055c4508e149167060c45888378e8620ae93d8f708643019c24a80011dbe4a1c68a818300c635e400e80150c9a38540ab88b10b6239fa0bdc0671e7d0006230845b08aa12547a5846108aa125441b928708aa1254230817b0c9a00040ab8e1c82f700040a7882b08c2116c22a8495250e113403188871a2e05ec0ab8d7e82f702ec05988b30642385c722817b04960f641ac9258916702fc05985431d023874450c17b207d221e0338da0800312540338da1250e125422a84610002060c68b400182ca125422a845b08c220dc0fd84f5110e3d2c441806700ca015c73680011d721c4c34c90631ea5221e24a845508b6118405f80b3089a4a1c43285431e9521962d288b0906f018c6bf482b88c2116c22a816509ea1254943844d017e02cc033806500c6015c6d08d171e9635fc73681830a7a) (q (ReplayFast.packedGroup 6 0x359c72d882b10c207b407b8ef909de0fb405543038002018c3cf87c7007a116c6ff8d6503da03dc0a140ab81561e3a0bdc0610002043c0318189089a1e843d6803d08b600bc05f80b3099a0c8429e84af099e0c0c0bd85fb13d222c2181cd3b028a31320bdc0010f3e1f1c07b817b1c0609360fd814282f70c0c00040ab851e1ed201ec067007a05ec6d083a1007a0004031806702f6358c0a980ab005e113405f80b31de611cc77684cd0c9a14f42a184af0996133c64e80cb00d61e843d6808b037a461412643a1807a019c939817b815600f400080670a1e05ec1d08ebd08ea3afa1d0c17b0ff202ac000803d0c7a019c22680bf01660e843e985111f4614f231ec63d01ee054c06a810f089a02fc05d80b300ce019402b87d3101220ac32184751cea3d6c17e90450f3e1e843e387ad22663c841e5910d0ff63d9a321c15301aa02fc05d80b300ce019402b8e710c863d5c17e904507961e7c3d087ad221a1fec7b1482b8042005425f8f93102f46d42134809997e11d465e47fb83f6474231ec06700c6360c23a8d8682f71134000803d01561c5c0c3850f00ce01940bd815301ee220c3fd83cb20f218f440484731cde3aec7af904503f640aa404c15300ce019402b8e751ec23afc7b382fd01ae41140fd911e8ff705ec03380650ff639d47b08ebf1e420bf406b92848ff7019c03284731cde3aec78e82fd01aa4a120bdc06700c605ea3fcc0ab007a019c22684f30e2e191a3fbc5f510a91fce18f83c68f8319048df47bf86ce236238bc0bf017602cc0c388cb0c9a091429e85430bee40fa321c0d500ce01940318d831ce23c7c17e92848a1f143c1ea844d00ce144446586430c8f22cc233846d1ec1190e05e80b3004200545b283450da21b3c2144511889a019c3e984cd09e5143e033810f089a02fc0598021002a144428787d309e614f421384290c92159c3958601855a19da287c3d520f2191c287451187aa0fac033844d0a1e1f4c05f80b31f461c542a1450f87aa426c83c43eb817602cc2fb908c87431f4c26784f2815702ac0338b4e82f736042398d86822703dc1d040ab81560bbc01e847302f60004069802f02260faa177c62105dd0fae03380631b0d0f260f6901e815702ac01e800100c6019c6c080f702ba0c8e069802f21650c0e07b90b082f702ac01e800102ba034c05d80b300ce0194031801d002a06f40e281bf02f639bc6c08cbb1b9e07b404f81b305aa0df4191904305ca391c74e87f3049e0c0c3fd4323803a02ec0d9837d00c6019c6c080651cde3aec1e4904520e21e7c78e87f7236225a474e417b807a019c03184731b0e00f4239806700ca39d400081bd007a11cc19181c500ce05ec65f43a1a1624112110c55d084d05ee05d801d036a00f400080b3002a028404f83a120860b94239846700ce143c0bd84c907d6392c74f8083044105ee239846702f5143e03384eb09ce0fac26485d71e790fae0338f5a874307b400e80bb036611cc0ae80d300ce0f2428783eb0742139c7ad450f879202cc00a80a1013e1b4405d801d036a17a40f6846702ba034c03384c90bae3cf43aa862709d641c41d08f1124fa22221f5c08101063a6c1c590711e350f26033801d05fa0c141818eb123623a121d0c1ed02ba034c017805720290c8e0df80671ba50886181886a822707b45c240b185de22e2055c0b103da018c03381f11b0a00f4000815d00c2043c22681131f4218e431b80ab0316334c0f3888e8227018c033815d01a600bc22680bf016614f42578d8708da35e403584cf0f42313c3d68144816300f4000815d01a600bc22680bf017602cc033801d016214f47408543095e0c8c08983a10bee17a426581b50a36088423683c90f5e051465f43c982ba034c01790ba844302f405d806700c632cc6bc8dc7028a03dc11087af1e2240bc89943a1895e0574069802f00ce015c3aa87150e1e0e84236806b0f3e1e843d68145191e330465982fd097e453465c43a182ba00bc65f8ebf028a41848224113817e02cc22685431d0214f426784c309a20574069802f00ce015c3aa87150e1e044c18383a108da3cdc499806a87430c1c0ae80d300ce015c7ad8ebf229a4372191c0bf0166113429e803d00ce0004032832318fa133c733846d1ce90c8e031806700ca354c07b80bf016614f4257802f028a1ebc817885882273d042368f6a816300f4000815d01a600bc05890bb0fcd02c6310803d000205740698223015702ec0de801d00ce000401e80ab0a3606d42f281c5089a02c42668cb308da32fa058cfa10eaa192c8df40ab837e06f405d80b3003a005405085ef099e130c0559131036902ae033844d1b8e33ec2358dd0807b019c0308001089a018c5f98b9b01ee02ac60f8113177a05440f68143205e1f9c01e80b1183a19141d080cd06450e86322862100c2019c0318b9b03da054411181c5064733ec5b740b18c4201840338063173607b407b8151028640bc3f387d1108602ec059801d002a036c11181bd038a06fc5b78bad0142027c0da913f0da2170c3aa863b184213ac300403d80c2019c0318b9b00022fcc0898bbd03da03dc0a88143205e1f9c3e788090f92113401e8c1d01b60bbc11181bd038a02c45b742ef8c4e0f22058c0db00c2019c0318b9b03da03dc0a881430f9e20243e6806517aa02cc02b8015013e) (ReplayFast.packedGroup 6 0x3632019c2130226004c01e8001021e113405f80b300c60184010801503062d840e280330a7a015c5ce8427016215740f340338002004c031806103062d840e28213022600f4087844d017e02cc14780b1173a3a042a18303099600ca181c06100c601945c880670eaa1c3c5d186990d0a22ea147c5f703cd060e030801300c600f40bd806100c6113411080328227004c01e80010226060c23086390c9a018c147830303e2364a181c0631a890a3e230864d00c635142308455089a018c1478d7f00c60884629428f82ba034c0178621038a2de20c1c113002600f4190844d099a1e42089c06300260184089817ba4d22e72089c03d002603de031845b248d015e0318c4308aa116c6bd4013807a05ec22a845b08c2015c7a580130156113438b828f000205ec0a98883007a118422a8057002603dc087844d017e02cc03281830a8614f45af85c11126387473681fb09ea034c0898b371d720c1c3898f52849b17cc2b54183800205ec0a9803d08c211540178057002603dc22686210c723874069824d030505ee02b828f00260004055803d089a0184181815106460e84286864d02f50e8602b8d0282f705ec2298bba8647043c22680bf017602cc19185c10a8e15ac2fa85f3048a14f46834323889a01842cf88931a0217ec2868c7316ee0faa181c057051e004c000844d06060c8c44d85c08647043c05d80b300c2007400a85470ad617d42f985e7048a223c0da80a1123d0c0e14788650025099e36681418bde42a202bc3a1089a004c055803d0002019403080570282054c0bd84950b3e0c0c191826717650c8e226806500c21c5c1338bd68607054c226849501ee043c033806500c219fc34c8323092e13341818bbf184e13bc1f691e100ca01845eb9079079610ec602882f03f20d8c4394323817e02cc030843106462efc3878542892f054c22684950aba1d5224ac021002a10ac49a83ea8863192c3278bbe87d70194030817b12761a145eb8717176505ee0308c310e2e2f120a0c01307d6167c147889e80af0a3c0008151116210c4310800102a2084c226828f002602ac0338063004200543a08743112617ec2cf8595084e39242a78b630eaa05ec0a08056886300040a8828f0026228c2d2800102a20fae14788b0874300f4030845b08b22cca191c3d920f10c0e0108015098e1b0421442ef8bae06d2147c0ab04470de41b688e6830707b407b8183205e1f9c11181c5196d093606982212036060e1268f508283000407b8322822317148364013807a1a7408880010026054c087806300c205040c591e1113d05063e08111a50600f4009800102a602ac087806300c2224c458818b0d3a224c226845f08aa118422d80bf0166019429e8e810a8604443aa8e7d16ba1c3c4b286871efd044603283eb09960f2c7358f1506c623ea009c03d0d3a0004009803d021e04443e0844d017e02cc29e806700c6164c91f85fb092904460aa810f089a019c03180610316164c2fd92510c7e47843018d7d0042005411084cd00ae2d8c2134057821e018448f81df111d00d68cf85908027000401e810f00c6018408880350316004c21888a91a46227a009c11100c200040878063006a062c5e0806517b200f422680bf0166015c44a8363180e050461a8453182620ac1108c2916e20fb400981c5095e223c8a0853c82830184000810f00c6062c5e0803d089a30b422782ef1826228c0c1927d0cb900d601e869d00c201945ec80ab089a02fc05987c10a7a3a042a180350f0e0f2c603875506c617cc4794035889a02fc0598001007a04443e0853d095e150c740806500c22f6407b80ab017609241f581bd02822dc401a828f0f921f3c3d690190116033c5f58713186e45dc156922b179d0a3e030806517b202f405d91332202301a0a2c3c70c66215c411414180c211341108d1e82230184055803d0002113405d80b3029e05445e081111826113c61681410f82092a0a0c10f07b20504324856d0f7d050605f80bb016614f47408f8b04890446030800102a22f040a7806517b202ac22680bb0166008400a8141185a0444122824b07b20f2c6038363248611345b288f4822311340c180610002043c0a88bc10222466c724411182221d520a0c7c1099a02fc05d80b3028102ae000806101560514147815302aa2fe2147c145007a018c0308b9508be359a0a2c001021e02ac929814f00c200f42268063028a2e5422a845b1ac20a3c7c04145800202ac0a98cfd00c202ac0008153089a053c0879253028a0a3e05f80bb0166232c32681418a7a4a042a140ab80c202ac0a08145a4d62fda0a0c061015600f4696806100ca113405f80b30606132c1d0889c802700d403e80f703da051406687af0f5640bc00987b5051e05021d0c303095e000403080ab089a08845b6803500c62e5407b83a1176e07b40a290af0f5d0e8632687c086070004087844d017e02cc01080150a7a47842134221899a02fc05984cf0a7a14fc3c281830ea902ae01e844d017e02cc033845b08c202ac06580d31b4249cc7818ca71c0a133c326853c82f7008400a84d5044102ae000802f00d600f4230845b089a02fc05980670f3e209c6d092731e0602ac326853d095e12fc77e84ef07da125a055c79f0f8e1e84000802f007a117c087844d00ca018c03080570312220c181817b1c02))))) (q (q (q (ReplayFast.packedGroup 6 0x154421e8400a1370db4217508d868e0ed2845c369085d421e3bf90a0a10709fc33c507f816a12e283cc12d05120d7a838c36f0e8d21b642b886ca0db406c832c04d03c912e61ca84b90721418e20d8678a0c30c241c7505f8e9e0f9282cc65f2091414e14d869aa093110c05550458d8e3ada81fc6c70cf940f632f91fea05f0dcc0c9502b843e0f1a80fc753203707840f280e10145405600c8027084d3fbe140867c8c2318543084fd9869a0e3a3d3c30506c6054c06a87a69497145c28c8a4a9fa7140c2828d629f033d041c88f71840207827b1c59f10a93d7e1a683909eb7151c67d4f279eb63c9c3148e0e9eb718943118e0a9eaf189c7604f2d9c1a3c943138f2c869b0d341a780289ea70e9c1f04f4183c20794070824a9e7b0c543b74f378e9e1dba78dc77d074e1dc277ec34d0cca1cc277cc2a30e8d3bae92b875c8fb7199432f87da9dcb17d46e3c5471b8d3af63668f8a9d7716b47dc405f87220e54189805e9d73197c33c430380520d341814dc78b3e15926b1c7771ac52e462a38b908ee71dcc3be8dc69d6307340da4e9d883a3a6e36686749d0b08643164e818d9246f273fc59f21552e462cf8b909ceb19ac3984e718092038c04f4e6d88de11a422e8f389cd71cb41c74e698bce15242b291b507e2399e02884289c97199413786769c931cf43984e478bce1524722c053009e15aa721c6c707fd386e3638d609c2f014c2154ca5810e32926e8c7290e5a1a526e3c3a70f7d36861a087229b2b19f433b84212319364e19f83de9b1741943914d858b5a3f126c1c737200935fe1a080c69afb0d048434d7b8e7a110c2c54d79843208544c34d638e661db2671c73d19c535863bf87189aa71d1c153871a9a5f012c0504d2d857e0fb417c4d2389f2141438f4d1f8aae06c42ee4d17a15a22024a6c3f112991efe3df87709a2b0e54683c38f040e06d2681c3b9071d34061df8759123933f60b3859299f71cec3984cd989f2150a669c7350d3d272e10c8215139532f619882b705720dcc03d4cb99f0a15942b383f1023e00a2489c91313dd32ce06183b8993b15942b383f12115323e2f9841f230131f607f8134811b023432b4c738eee23d2629c001125924260008908989b0c4c10383b69887009400d813a9867008c0dd452d8a5a031a614c551005130863be876c98331cf42c54be78e7a1a7a5c8c7370b150ffe1ff8b9097cb098c12a867697a7169c2c54bcf8e561c942c54bcd840a04140da4b9981de150a5c8c3f10ce91dce1d38772971f154c07e8594923f0cc448f4b859f060ada5c0c7350d292de639b873096db05342ca4b6580520d3c0ccc5530e6101b60cc806c96c73b945fc4b618ea21c8a5aec7850cb12d3e3bf8a6696670cdc17c47738efa1dca4f4c0c1049526a620a84e292df1084143867a92d31b543ae495183fa031a4a6c27b0cf5235600088d4927709ec33e493584f619da499c33107b9247e13d82f89227085c4d4490d843e25ba47dc07903151dce358877291eb1ccc3b848f384f20be2465c33305f1231633e8a60917f416c3ae48bb8be2414a006c2ff00191a262bd8688917309f486848b383e241623eac0fd0fa900e627a8038915b035c83f464381da190a24ac50d092900f6362803c89e711846194403880613ca454c5e92425228e186918691431e14841489f82ba42e244ec5ed23c51fee2f587fa8227082408942ef84120bba44dc5f711592256362920e86ef0ddc900488f8416409a445c0d5239d222618c9160910f0e743af4885841e42f2308c5eb0c21220e101910890e71b1c3f0486b86ce468a2ddc7810b75219634381c890c30d1c1c748598d824652085c209021521563bb922290871e048f948378ef24882417c37723b1196e104865a9057012486d48278eee3fba12dc31104b52026159871c80071a1c00147fb8352177a3fcc5dd0e5e0e523f3c59d22451f4e28587c7862a031a3e0c027053d1efe394838e8f5b08e490d479f8c06168c32947958ca6195c0b38f9a8f231cd490b478f8d82237a3c6c5ab0b251c8639d91068e2f03f400b802508561a7691f84288c870f54124463f8e5a1a6a31ec6610d8219da310d17d0d6d17660ab88be8a230d1c1c8443787d210da001c0030f19143e285820f0ed6187a128c2510e41135639d854f0c2a162a265c6150b95131e2f68566892f1a84594449588b6191a218c65f0d2906660cc8fd880db0664618806d1869066694487d28217042c0cc4291849e0c1414843ed81be44f21f5c04301fa05a409b43a18a921772191c209027d0c0e39884d7044319ac01441f78f0e1c7a0c1c395077505ee08585d90375044e28185d70c3d03de361866d09461ad2058c0fd226902ae39e869480bf082c1dc405784a60a7a01ec2cb05e500e603f805f03ee1e54916403387d213a401c87af105a10ca009c68724510006031803d00260004019845f08c2363a019c06300c22e7c22e8ba28003018c0308013015600f4226800100662e3c38b817a80671134230806301ee1c5c6a240018226018c009803d0002043c22682130066115422d846100ae060c14780b11b1a018c05f80b300ce019474085430eaa1c3c6298d551b2a1a640e28687117502c603180b1099635fa0c1c44d08aa118403180f7044235fa058c0631b19015e226846108b6018c05f80b30a7a) (ReplayFast.packedGroup 6 0x3d4a278c5fb09e1390e35f8e428dd31de43745137813a44da8e9c5eb242d43762fa90dc8f5b1e243d6493b8d9e24ea8ccc6cd233122a636188a891eb1ddc47a4b5b8bca496a3fcc5eb0ff10f162f383c489bb016c5ad44db89ba1d4c26d42958d0e474c81d8294a5bb011480152db866a09dc15f52d9866e0c9c063516f8ef645ba96bc0511fc604da47ac7330eda0c6c47a52d584f63ada969c04300f54b463bd87e9206e0eac1d484ff018e03c41f252cf80a2109a966c34b06b9413e077904e9e7b1dbc18a8f3d072604240da517b84824b222d9c5b3098d1b9e373917aa5970c3c83752c987560ea406351db8bda476a685cd0b17f2054c6b352838bfe1d7a599c09116652e7e026805103bd1f8636387e11f3a09fc941867706da1cac39687250cc6468483c835f24ce04743ed921a8fc31f845cf85f70d8e392c533841d257e19d4395856b023e23540144e238806388a963c501224a1362962c59115aa163a961c2b300d91b8e22486e301550cb619686e50e393fbe393872902192e7e36384211fdd1f863638b9f04f61f82960c0df01454afe331840f0ce94af649881e6801b033c00651798bd645e295dc67d0cee198c213528582ba05445c94b9fa576299c2fa86c70cc219d433b840f084609bc5cf88d524b200a42b092848f431f5c3d046918d221cc24c8c39b132145e68bc85e10c26082406352bb8d8e468433086750cee0a041378a670bea103c8c288d502e70d340b9522b884648aa0b9c5f51f0a05cc01452b9816e27a295bc1fd03754ad60f381e301fe458a57cc05102752ade55b8af8a56715ec89452b1805206947af4b198aa21002144c2891631496e30185ca99d733ac5db925b16f9390e36c86b6973f4a547218d4104aa2e7a0ccc73d03313a1e12d92229c731b1c33b4c3398660b4a71ace911d560b646514c87841e0e4263ccc791d0e324c16d8e3898f331e416b82dd190d31e663c82d91c69283e1ce839b141d4abe091824a94670e6451947f9834e1fe2956c309061e1ada955c6610d8e3adc36c8ecd0d6d4aa64948858a54f0c2416950b9816a42e2952c0530ce9479636391e49eaf3d5c6f952a3868e0d727aac205020a053267ac207037533761f88028973f03141694b89973e33d45c4815719b9390e33086c70d6e1aec36e8d419c8612b25cfcf55173e05746a04f5582a2054c5e044f189e23d52950c5230e3d4a7e1fe84aca53b08340c5529b839e074c0c94ad58a0e112a0cfc19f03c207fc0864ab795aa0e6455b52998376078294bc39b07854a5633086c710b21aec12a9280a527128426c4e299c522eda948d1250f661c72947c1a30bb905ce92c811f034a04340f081731f0149c639192710e3522b601888ac96333e3493d928e95272a4c58c528f823a0d72544c39b15114a261f7927aa49f1b1c94088589ecf3d9c9278f76a50f11642398bf2a50b069c80d52838cee1cb41ad52818d761b7c169527f8cee1cb4331866506be49f608e8028a4f70d241a58028a457103c91552798186112a93ad275031205240dd45738afe15cc3985275828e0622939c54f22f149c627f853ca4df13f429e522b826249aa85dd22b1e812c66561839f153d27264e490bb16310e0e1cd875f20b60e0a935d20d06be0d2401452699e0a1d6476a526382620d8292cc5f51f0a00a408f8566a34317c48d05251813a47a258bc12306c122fe1cd88bf07052aee76b8eab077e38024d1c39913452a5e55d839f152d2a4e1ce839b15252c365868513162d491e08081030e61490e0838730a46f02e4061824aa4631cd434d522b8406078289bc5f7226d45e62f585daa28b198449ac6c512693a0674091bd0bd612b2872c1070b2125be1cd8968929b02440f148bba2f2031c04888ba8ff3155c2ee40218cc21b1416586b7004225340d485eb0ff222141c9494d92de253252cca590a26294a4b7c6c50596027413d82f68043198436282cb0d6e1aec282922900421ca44b781a90bd61fe41c991851f8248dc872496f929a0b2c33086c50d761adc282922900421ca42fb896f2416128c8a28fd7069a48dc7d3494d8596198436286bb0d6e14144a684aca1fb0e8c87e43d18be24872010c395071e06840d483a3018e00842568ebd07a2482a914c091066e0bd2911c73d0d2d48861f7921b8b22445c2c5521783521782114c229039a12e2909c1670b21483e05b80b5077145562949154a4030af44ac82b6a3ff0d9c8c551f3861a0ee28efd16106b547662a892270801474692a875ca39f0e7468b89448dd30eb4374876e9e7b0eb479e838e8a5f14bc29080c6901b17d42b345c78bfe221c43e880d0b8d46c63c3834307c9467e118915ea32b111c34a518d8146078a8c3c73d0e6208863348220a0a719ac8295181881615aa6c9c7871b2545f62ce919aa2c309b413e8028a2bf0dcc8c54801900220728a6c5510cd239228a2c78721f144fe03c848ea27b1de437088370e3643ec38c51358c361db2899c77921f1447e1a085370e3944362cf919a9d0317dc74051098e6e167c3a251078b521d2a880c5ad0e6e43a61bc874aa1bb04942dc85668e130c7c3848799078114b600c80230275147e28f852ca1b717d40d491dea1a31ddc85050bd86de3f9285dc59916011e663cc8820a173030c29e50b381de092c858c0c30a8142be2a88cfaa15b)) (q (ReplayFast.packedGroup 6 0x1dfc38c86dd1b161c8c83786d915c6191c2398e1f01a61d542ae8635124239bc3d1861f0a1e07a41068f1d0bb236023d1c4c501a6170c2f585e90b9e3f8c2128dcf0c7a43ac0f5805320863b3465d837d005a07040ce87d90f4601ac0a7815d026e346a262c4c50b9a4cca490c2a10c7a0a7c00c80270855224e49e8ae30e6e224c2fd892300ce018c000892f0bfe16542a7892095c71afc3bf88550db62b8c6b187190bf618e444953558432071a9a9c5471c914d463a884dea0bb209482e50a98a2e18ca77cc5f12151247e367891e9b3316bc2634ce799ce221a2dfc5bf21d131063bf91fa984b43d435c4bdf9bf2055c6af4bcb82a634125b5c4610c8d070e6748c6b038636625b4c6851849146e28d8c4096cf2da45e58b6705ae2daa5e5c2d905b62f2a5e4c65f0e6a1a6c77c8eb69273197c49c463f8e5218fa5b4cb6917920b745ef46958e72199c34a534f8a9e178a9a6c7370e9536563668d94a697140489284dea693009c0128350a29309dc58b41658be610740b291989ceb1ce473a4cd5804a15548a48cd50bb54d1e01481b11ebd4d16330802505960d3c8b390eb072a14140d884aca6870b2c01e934185ee4c1607180a0a5ab09dc17952978c2a43128e8c39b23a24a5a965c0e712b14b06281850b0d69495626180e509f214fa916c2390cad44862679076a1f70a7c15a50d781da0be2851c64109211ec630d87b0a07705240c55039901e4142785c231205d3bee2ca858f0b3a1eca773c6c50cce1ada571c6bf0db61ddc38c8ae30e35397e72f8d6b06c63b6a757c3671b253ab633386eb0d6d3a9692380289d270e9c1ef4e8da2920c8e19185da9d07199c22186eb01550b1e16383948d2b1bac34a4e5b8032435a72ac049014d2e0642a85751701390e36782f89bd71b3c33b4dc381ce09126ddc5f3083a15926dac50b2595369e3758d628ff712943fd4da58e7618743b84d9b8d8e1c62643c209190d349639c86eb0d2d316e2a7929e95eb0e541aa834f0275007e013801f00323f62573c5e70ea92b8e6b190fb104d2b0e2fa9304808301049604ac1809646e24d5c547233615940289118933f47842f6859b106301442b247bb8d9e4b52177c6c505960e4c1c7872d02120bbc35d45fd8cce390a0e2c1c51b36316a26ac6cd0cf911f62618049237110de2fa856a86ff1b648a141c5838a316a17eced10d0a394a01cc16901fa445c075804502d201ec23e848705620a941578f951b4a00e210dc2fd0d0a1eea01cc44d01fa018c7aa814d018207a421b837f007238146f58de31bf638046fe8685245a40ec81c4039843a441c10d8eaf1de63ba472f8dc31e12036417e803884370dfc10d8da71ca6395c7288e551cb6036417f80388437086c76888311d450dfe12a80290aa2448413b851105a5086e1c9821a843b1cf482993130051086e1ee844d043608743428dbb1d1a0dfc561421d860a26ac54e87e909aa2b9c5718625043a17f43dd8eee84370c141df8abb1b6a3a947538e830d0a00e41bf821b133d2a7657a8ac1073e2a72418c4f51a4910de07e814d03d2380c72e8f0b1de23b9c342843710624064756868520723a4c69284f709de3c343588efa9b4b03f4851400389ee000a6cfc77d25921dc2673d255240d31c632980ef0cad16c63c085b10e89317e62f81c3037e31c262fcc5f038a367a620cc4119e207046734c5b98da06fc62d4d9b8386366a6aec1c5038636925f5c35907c92e865d0816302ae359a5c9cb9302c6055c6ae4b93972605645f5533f804604d299ec20f077540b633086c120594cee9238134a05b4ab4816533982d6445a99bd1d705a54cd6694845b1a414cce28182c0a663170c0da532f87ea10a2699d1d70a8907be0f78d32a65b03c429f511981fa4462995c0b5018614fa942c0172655335610481b296f733549428b7a98af020403f8c56a65700942145329804e00941a884d69e5b395c1b18ed093f7039c0ff824a93eb27ec4fb85ff13e93c9e7938f2ca64f3d040ff81e0a29f010c09d4a0181ce092a3ddd14f086a002c00887ba92ef25dc57589af042e27ca4bbc977140208544e84977843e08644bb53258d8e469a978c6c125e14c8e3ee82b4a64312948a4531f8bce132a968c23f0c164b4432a531d82560d82883c737220d4c6e1b791faa6330dbc13f835b0e521cb43a3874f0ced4c5e93d802902320d7298ac69908fa0af2989c669088e1a6a988c12b0b6e15a2987cf550b294c362f591bca617140c25653098e5e1ca42c74ebf9f060aea74fcf211d7e32fc2a282d91d3d4c1e3338696a60b3e142b24d239a461b7435a53038956176a980c5530b214bfe19c878707c54bf60298cdca383130c8e052fb8c2a49ca97cc0631ebe041401452f78d0e1a0c77952f583fa03bc81841db83b61d52916c4f52459066e18880c681f303e40f5819aa5e70b4c13186b499ab05740ab8cd4a5e3198435b52ef8db61c6a976c6db0d6d0e862f383a0a5d7396c1b18ed681ab035402c4ced819633b2974c66722cd3da639b89189ad335a47b48bfaa5cf11547a552e580ce01940318d771aa21a1c6b752e3882e4992970c3730321255639b88e69247248c4aa52df82a605445e24923912617ec00089230b5246fa92dc6cb0f0e0ce438d52318cbe019c0329230a42f459c1658e6aa2cf1b148b34f538efa) (ReplayFast.packedGroup 6 0x38402480a09a771d443a991e69a17155c2aa8f8c99af1e148e14cd3a4f61cc265dc6db19131cec3bc876e98f7031418783090c410bee35d82f70a0a0bea623c6bf0d8a0d1261ecb07092f125c595488d8d86223260fc02705a60c5407b4c1b83020f9a5f1c36d162d2f8643a867897af1b1416582f68e0b145c3824bad8d921e147c442df8f0a0b7a5d0c6bf10e6014c8884b9d825a14725cac6db0edd2df636c92e890331b7c40c4b77a4f60d7a5b7c6790e5a0d7a126c41f04992d1e32f9062966f1d442714b038cd2465257ec6d105f12bc62d1859285b7009400d813485af0b6c64b8c7b05ae3222570c74f07bd2b5e6b28d0902a62fda568cad11eee1bfc7614ad18dfa1c047654acf9a162b3c66b816117292b3e0ad815516f92b2649f8467183d2afe35f8859265e1ad255ec0f11f591f265d087c8956f151c6dd4ab38b42466a557c017023a406a554c6c505961aea54cc8a9081600a433782d115312a760998e470a392a662529114952300a47c2840b086d2a3e3a8874f09b241ec2704a8d83fa30cc95180ff1d61267636892508fb30c6c5a3418383061f641ce839f13390b6e5468e8905b638ea546c2dd05b238da544c75103cd286618787130689285e0268cdc942b1be428286ba922b1b0c8a1451d868e0d7a219d25d16ed016625f853e8027116c02c400f88e2188c28e8058801713a40f6815908ae004c005800e8027056422b81ed0865004681188290026004448a4a0f8cc219ea0bbc177029926be36282f88d23240c82a877d243d0c2e185829e8d171a2c34847698ed21abc39844dd8e4a1ad2219c4dd0865259e3c289670cb90a461b1829093471c4c2a1499b8cce1ac434b49678ea61c8a416c06121091fd626b896680b3035c02c443989ee10e23f7c68709ee20b43f784350022004a149c7f50525265617587ec932742042ca49918122079a49fc93f1826116c7a3493f889e115461647c18d260c6428487c1089524862a38efa912f1b2c19a92d4838b071461e4893953a2b441cc8ab290ff2abc5788399159d21c64388a9b073e2afa438c39d07362a3a433ca9d073a0e6c54848578af615c43984853942e283c50a8399143120e654982508fb3060c4d189ae8faf015c15f47cf9a7e188c6a141838306266a3e4ce01176e056c69d47a380320a7a3adca93156d192654c839f1579191e32382db05ae312a323cc4705b2352a318c5eb251d18b63bc8da4827b014409e462b87e210aa2ecc1af0a21173e39a86d9260d003e59b84dd001e10ca2e6c395040e0e3a260c22d0ca90f1e3248876865f08242e781b6830726444c94031878e1dfc57180310d7e3e8439b87450eaa15bc27e889303061c6c92d80f106860cbc93784c10d6a1ae43968c8725e5060e35f8fa10e6e1dfc3aa84fd0dbe1c4c2ec86170b9e17a443b83e30776060c2e6862a83071cb435781828c571cc41c386ba8bb33e5c28783e2878f1dfc39b87450b5a17645718031041a1afc7d087370a1a17ec534877f0e8a165c35f8a5f0c56214c43c83c7147d17663bf931a878f0f1c443821f13290f1e318885310b621e441283c7063a45ac38d44ef8cce334a273c39b073a2a3221dc10903650f9e07592d2852f0e74544425195522b241cc8ae0841b1dfc884419d8d7e4ab436f871a80631dfc7e2893d0b5a1afc3bf87190b2e00c436985fb15c61cdc3a3859f13662c0c3ad887f10ae2bf4316821f06ea2b5a018c77f0d7e0f9c39184e70bb200c407480470b5a01ea018c6bf0efe1c646c587230db20f9c0ce84e70bb200c4106846108b2191c1078209180a2ebc2cf892117ae1a14182836310e21f3c3e890191066094414b8be300221ac421d84ef184d191e3bf86bf0e321c8c36e8d8b112635fa018c6470efe0f9c0ce803108c211645ce40318c8e1dfc1f3819d0062116c5d146478efe1afc39183e70af2139a106c8930d7e1dfc38c872307ce0674018845b041a30241a08fc0841b1dfc1f3819d0062116c5fe88930d7e1dfc38c86dd1b161c8c1f3819d20de00c422d8bc501b613a41a082a71f862f6c1048867176100c644986bf0efe1c6436e8d8b0e4641bc6188e2b01a63c0c3238fc31f8208341048f291b1a376c0ab87a3055a393401890248f471c8c1b182a71cf1191e3bf86bf1b4117663bf83e7033a176427986351e961154618463588b6225a2ecc77f0d7e1c8c1f3819d05661764781844f1dd1176622984591dc5139e961874c87cf15d42c18744833b224c35f877f0e321b746c587231afe06747b083e71846035c35f877f0e4607a4106820f0406361c7908e2502ae3bcc153893e87cf067435f877f0e460acc779419d8d7e1dfc391819d1b0a0f9a24cc4651eb90f9e074807b0566011c76f84651dd9067644986bf0efe1c6436e8d8b0e4641bc36c8ae300da176460e8bbd08ca30340ce893d01b6187c287820d0412167c6018b9b175a248407d8bd50c8e0d8c273887118361f2435882fb0fae2f845b781c121fd067635f877f15c61c8c38c8d8b0dba1b6460e889320de2ef40ce83e704120d047e143e7a12a1294356859f06fb24a4212419d81b6157431a84c51242306c5ea84e70c8e170c2f585e90b9e10945d6863d21d607ac02990431d9a109c5b7837d07ce070424c88390339191e30f850f041a08246018b9b10ce2eb22ecc8930d7e))) (q (q (ReplayFast.packedGroup 6 0x3222260c5a70981037637e87031d9103460e0800c819f033c65080dd1919033e06780d11d513d9605a90c29c5b10ac2138d318d9a3ada631c3b118420eea24cc4530931312e7a78f65089e3dca622c07d0106318a2e9c5d30a064a7a5f6c5af0bda15b25f4cf850ad5036621f8dd0819b033469c80cf1889033606c80cd18952bde094856895a73e149884ab58e62155e2ab855500511e8655a8af707322b4a274c72b1c59086e554850522cd03e607c87a126c907e6274821a83eb07d45f68701186107d637e86ff17d107ce362866f05921ada037c15b00dd07be0ad8e3083db056c6f341eb83d607cc0f681f91b3907ae0f781eb03ea34f20f7c1ef1a6118e631c853a97972f2c5f7537f8596424a9bec1b126f7155c0865379840e0e2421d49eb8196000a4f2c0b50186150a4f1c9e313ca27aa9bbc66d0cde04a26aac3a7071d27ce4f98fbc80bb016c02e8d549d4b01840218ea4a6eb06b430b85caa6e7153c2c75371987a3c229b7d2a307654db633684ab0d793a867508cc505b23b129b5cf750dfe3b029b4c3b3069a12e2917d22f03bd4d9e0ef81e70bd633d29b2c02f01a60574035522fa45e08129b1c0f10a85320e040807d19054bbe3bc92eea6c31cbc2a5854d22c245d268bcd1712d140ce26f903309b14d7e1648264907716dc41d535d832e1e729adc98526b6297a714c1971c514d6e2cc8a4ca6b3112c2ca4feb9fd617223cec3990f3a38a29abc73b07de45a422553458826405a562c2971589432637591429f2f141425643b786360eda751c2c50d7127ce56a925c93c727944f1494f929e43224f3c26b04f200a24f2c9e713ca27ca09ecfe3027927961cf89e494773e5c51d41cb8a8e072a51dc5471f36072a046c59b011a4782519ca33147538b608682209c530e641c049e787360e644f34dfb99f24b7c6a24df79bee37c437f8e2c9bef1c0c37e8df69bbb3b5475187011db9221e2a78ddc907b20f44434ddda68a176a6c3c54f0c2a132c39d91390b1d27de6828df902a2357a1f4d2850ad500fe6fd8dfd176e37746ff8e2907d200fc6c349ed92e227b410f89f6a68b153c2e591390b194c4e7c1829f06324bc2976c4811f32497243fd2190af244e42e5487190e221fa046cb5b0c06023296ec6db252d45a630d9168836706cc2f05289873e1d7a094c11b025200a287fc66721fd465607791948017036c005463588b218d266ac4a119a9446e101911a9a471afc691513da27a4042006c1f5001948b62db9288934703c44d151818f1248b275dc3791d752e563bc8b9496071cf45814a1981e228628a4c5f3230134961b6914893f7199c692416f82de27ea8e0c73d262506fe27c91c081f306fc07c51118d7e4bb20cdc06503353b0e3bd8ec2909b179c42640a183ae028260dc4871835405e36091108f631cec3d8437f8d7e0dfa62bc07d18ad267e2a3899e840b081480b512181ca448279ec3ad1e794a0603092dc8067113c01951798a9e45e2925c6bf25013a0635f8e80852b0c1c14a513da49644f265cc5f519711f5600b87d4a52717a494947db8cc61f6a99cc3ef07f215aa3e3c6b50d7614243e347d78fae0af283bc0e120ed400e0279002a667006c012814d016a10f403d532f82fe0f9a564c04d07e21324214405989f20162459c38b016a02dc67a8c3301fe2642403c159116502260678807011124fe564893f08be115c2288c1095932b24997846b08c63072997cf3908e23032564cac91e7523e647c8eeca63704bc08f8220a0530fbc8144837906e39bc808530782562aca0a2c21902893e2e2cf8f8b04bd3a16365912c907b20f474252c3867a08d41f24eb18efa3ac2947c787067e21021b2c5f50fcd0a361b2828d244548d639a8eb7054648d2944c129083215a292fc77f1b0921163c485f1108a464a92dc4430e7a151c2c5522d8be248b2928c6d5239d479e39a8744a32b13fc3ec47958f2a072a5f0c26f17c145ae18c82bc815713fc0554ac995923d72638cc710a7e194a6b6cfc31f060e3a5efcbdf17dd2ffe7038d6d02ae2ffa4d1c4ff134544168bc84a9018e18c630b8630a1ff1bac8a186bd0d8a096a863c10706a142163a8836f0e8e1ca41ae4e8d894a3a342ab813700a201244544d498d761ad418a86f8989315846a446478c9a21da042c0850c8e3122840c0ed049541be9a49128a0c7164407e921aa04b0b44132502380a215847f1813a9a9f16b43a54bd19bc6353c0ab8bd0a0330ad47e1c317053d071e0cb82150732071c3ef83809f830a8438d4eb19d621dc27c5c547233615940288429004a0fbc2c593390b213e263618f8a9edb0e9c7588f1a9df7048c0c94a0f8d82283a749c77d1d25395e30a854f232139467298e591bc6395c7288d4f05fe002a76fc73d1ed92dc60ab815916e10f260ab83c88e1b1c4438687549d974b2431686e69d871ce430786f58dea1db226ac41309a93ac63be83e107be36d43b74d5780ce4a220d9c1b3037208242ed4d4980a2310c2154085810a191c6a482dd1aad3a2600c8023026d39be18b91049c77008c01390151b2a10aa71bc05121e1373e1ac91629b7703840524da1a18e1dc256dc399073e2b6a6c3c01309d2497a6c0c04f00960792614c103185135fe304865509f6164a68ac2cb268a008468a4d4b8efe097a191c3232129350e07f81b48143) (ReplayFast.packedGroup 6 0x496c517780024b228b3c00122f5458600092d0a09f0004827515f80024bd28abc001262d1b9e00086e69b6b00046da515580024ac28a9c00122f1452e000927e82e700040b94cdd80023372144c001051143f600090fca227000492c510f800249ea87fc001245514be000852ea1b700048aa50a5800249aa45dc0011175147e000851ea14700048d85099800245821a6c00106993d7e0008f5e860700041814d958002365264ec001193932e60008cb8a0cb000490450418002454a451c0011145402e000914a9ff300048ab48b9800222e21a1c00106853e360008f8c9f1f00047c740c78002031a29ac0010a6900a600080289f0b00047c24f598db60b2c3cd876c9ea319b48574f45924a459a791c76522cd21fe39d887f1b0d3c6e00080c32656489276fc6c30d7135561b3833104ee3552735c60f0f593996368809d05ed31e618992f318f234ca3cdd10f0f3644426aad203057e3f341f24d358d2a27ec7d290fe98f31c9c94f85d32225314e072853e97c33d447a285c51b952f6639688850d6d2d9e1658e6b15512a6600081a921b612ac7af48a980022a6420f88a8959f029c90280490ad527ae95680e3068925ae1b68fca92cb142c84b492d8bd600040d4892d231e04b47fc495b8ef24b724a0c0010aae4c0c014492d8a3a0d1c0d487fb1b02465c80d492b843226da492c0011eb1248e08c88d891cf1bac97448d98002477a458c00104da45843368ab490db0eb4379876e8f3719b498547738d7e4bba382cf1b0e4e17943b985da8c671bac90f44cd8c2a31ca05fc86d0e0902ee3628754816718542c740678f3618ca032c00117c1018e33386eb0d6e1d3c90f4061a56e079a00ec40b20190056000812d24f90006000801506ea00548fe8000802b250462980150bea1f9c4ad8c52802b24ac000833f00ca02fc0318061003a00544738367116225ac4b288d900ce24b409b87c90b36248c9b185192471019e032801d002a239c000836711b204dc2a38965017602cc033806300c209144c9859b0bda072c394921d099a0ed4036892491b302cc031806106ba2b3c929909911b1259600088e706ce019405d80b300ce018c030801d002a259409b859d237e1f24851824492cb02ec059806300c22b3c92985a30489257618389ea80cb00041b9806500c20aec4ae827f11cd257e1b48789047e0f824adc41712b9255636190a4925f1e1c420492b91ce0004032806106ce0af248cc789208123de3be83ba91e304c48ba872f086d238609891750e5e159a46cc06700c64a3246ac6c92309229e3ab835e91070d1c6aa47578e5e131a2dec131086d13be2f28cd68867179c8d944138ea21c7a042cb6718f2056c04241258b8612b205ec08300fe34d2000c0bd000216a42ce8940817b02f409242238d9e44b205ecc5306de235201ac27722e90006111806700ca018c00080bd0e7200d205ec06500ce1a6405f80bd1dbd0dde13f863c800300044b28001024a0dbc4704223824a13bc000806700c610cc4b240018826360c2098855000219fc1118757017e02f405d86f9114e257c4ad88f707720e7468b92e502b2055c1bb441392ba000603380610002123c20b8941000216f403080670922123c20980b3017e24f42a045bd8002019c030848f082e04944a084efa00a0dbc4aa400180021d5c05e80bb18a6215449788f107720e742778d83125513be497867f017e02f403380650df613bc37c8f351cca1a14791437780ca01848bb8bd88447088c0924191813a2bf2092c91920ca22c42de8125201602ec05985ab22be0ddc124812311b1049680580bb0166018c03085b706ee064409282488b7b0184031900b0b7a064411985bd00ce018c030878d110612428afc06300c216ac0c85065a0ca24644734d67a5d6359a832d06512322502832c14f201602ec059806300c2419412582430b5e04c45675065a016018c030859d0f91402e48c8c529f3b04c421b8f2d8e5e0d72493c27f056913be03380650da61b5427789269233441c05e80bb1fca0ee43ab80011231246e7968d6e92333f94033806511e224bc492839d2462246417e89268ca717b4329491980ca018c72f49098d8e3e723abc7571236242486889189ed3105c80b4de1911a1cac8c847579212402c3ab85a912311d5e3ab91bf1ed23782805c909213e24624a6c23512993fe6397855705a20e527f4c05120c92b4e36282cb232e0e4c396820f0eaa42248b3438d8e620e3499b42e18b420b82480c75318c918d69648eb08a630dcc8054495892a30c49738f6085c304ac1b482e106ef0184031818e85c304ac8d682e10e5e15a402985670be60da47fa8ff9069646d42d986350e520ddc2988ad30052103c4804c658d6a1aec18a933692031ca41b489010a7642e48af8d93047621dc8ca926f018a318a480c369240648141a581b916462c4c5838a0316422894289819718c918d6170872f025624047f44495892a18d46114901825646b402983691fea0b84394834b0e5e14c4940802900022402940c2e10e520ddc1b48ff5081e2b32480c0292502018c48085b7031d3fa62d0856895a748b498b840715a514c61a482e08a47148c29848ab882e16d43a2874f0ea222aa77ec7250e4e16d47f44ecb9dfa2d92764d2470ab6400a646c73b26ae1642644c66504a619da381cecb2592)) (q (ReplayFast.packedGroup 6 0x101c3f353e7840e4222862c20b0ee1341630e90c481f336e47698bef1db237e468285c501f1124e2488493087e10b29f2c3ed05714f8e0d793e30bbe1cbc64353e3835e17829f0cc870971224e1a78553029606ac086486790ce224a9efc73b018e447430e858ea1471ec438180b5046a428a316c3af0c594f7639683490696419493253db86ce4f5a9bec34f26f94dde19f82bf057a015c18c831726ed4f669bc8207027e0d729ebc1311f3a0d749eac419080e443a9e9c73d088616742a3906322f9181e3038d7ca7a34f1c13e826d27892db6318854f0ff22db29e7c5fb24e53bee03c836d1df54f362a8921aa79730a483153c98e5e0d2c90d53c786b60d84096910ea78b0054887835ca787083c1058592a62b0cfc3c38d9307ca08041dd86e5053a4c54196539b845e4e6a9c8c30d20c14e16988908f270a1c8a2dbc5b7078940f639e903ca0fb41f49c853c18d96225c13b83351f060be415c82b706da1f729dfc147272534be69782f281c3038417a50ff8da2440a0e5c65f0e7a151c2cd899f0396103c7654b6f84fe43fc5b74be384fe2f8a9dec40f06924bd29ddc539018e4ee6306879496d7039417a44f396d613cc606846518394a1e9438bf708c23bb29a3c5a1264d459e0948ab28877151c2f385db0bc24d1c30b843a9a6309fc69850099d6218d48b39008a76f0eec9dac0b7053a48029d9c369074a43f411d90a2a763111c88745598ce215629d7c0b906893a6e2068e9aa75b4bc487593ab8de212b29d4d247026d4e9e30a85e724314e9629c88409b2b1b346ca513b8c2a44ea5b7c27f16dd4e8e140826f00514e8675b8e4b050200a22d9cf850b653f9e33c867d0e563f9a5b7c67916de4e7e331866525e94e7605b80c50a8116ce09485b2a737181c32c539990ea19d29cbc6dd058115662ac8730a72b03f409a804f27290ede10383b69a5f34bc17a53958cfa19dc21188749b2b19f42068d94a727198c4f949c18172030c124497d92e62704043897ca72348140208492a5df16dc8da92ef07894e3e4a38ad4a71b101c889538ba3ae0bca9c4c5e50ea94e1e18c9200a70b46541f253838a8e1652318c54f0c614e062b384810ad54dde3c38ae10e354bce97986b8a6d315242f38322a6cb2be48a78492a6c33e143985357816a02e430f53478a921cc25b0c75316c1149e2938537018d32764188c9c8c6f1e143a986370e314bd609992f4a64f17cc99385670aca102c09453278be6152c7c28129083e15b298dc01503cd4c5e3c287530c8a1c6234ec69d0ad14c0e4cf9302906320c42b353118ea61d4438d53038852072a97ec40700514bd60908028a5df101c09452eb823e2fa2974c36725460d1c7ee826d04fa199c724cc291c914b9e2a89186a5cb090480452dd81fe04da96cc4a3151d4b4604b8428a5930d1c1b38384a56f199c9a951a7867e469c38e86c910ed4ac636c91a6a53f08044348244a4ab166c0e547958bda151c8f0859b0f2947b62fa8ffea30312ac35a505d826246fc26350398bd6172a6aac5c11eaa16362c9858d088e140243ed03910f92b6e1b39202958b1e248f64ab9863e4172551c3671a4a480c13b83311aaa04b415f874f166601ea422d25522811bbe11c8845230108ce2f8823303c208140c646ed8dda1bbc0634a95987a3b6a14bc297152a0a5c56d8ab8852f2b141cc8297154535ce6b98c0702ae3832940c087167149fe9428be898f31de436d86bf18f22e523cdc6db0e76151c65d8c211a661e6a93ec5f523853d663bc8f58a2bb1de48e14c7998f21e6a302c37322b9176630285d88deb1ce437a85318a6218d293dc547230d49ae7c28566a4b308543f94fab821a0934014487f8c2a21fa77bc0b7225d3b861928333018d329e05b831900f60ae264fc0b71f55326e39c86eb0ee900ce7798ca71e0600cc77442438172030c12144b58c36031a259c9250d7912c625a8c9f096612c464d4c9f9dc212dc64f44b599423bdc25a8ee2a4a7006416946f58e76186c37a406180c2079291cc1312545126e24d9362a4632c1c7b18afea4574ca42144b93972637ca912ce691099482693c90c2a35b082c2ca4f5385763d4c15b4f7185760adc0238f5381d201ea3dec0b50f793c6e7aa93269d930c3c8b5482d856e20b415d42ed8fba0bb415c4e938182030c10382011e3646b42699146951b081c7b847038f621c0a441c3a706d21cec75845d9874e0d9c4418e931ea6176419e82448e0b09040634605910618143824883874e1444441834706ce3a4c7a9838506562a32071c0e3014900060008ec897d300045f447d380021f4a4a8c00112a1148e00085228c6b000431a4ab580022ad22abc0010aad13a600084e895ef000457b51df80024dda765c0011d95400e0009002a37f00049b049e78002279a094c001025146ce00093688f8f00043e351b180024c6a882c001220946560009194908b00044224eb180023ac27b6c0011ed935f60008d7c96ef00045bb4d0b8002342a71dc0011c7530a60008c28a35b00049124221800208828c3c001230d334e0008cd29033000440c470380021c0a818c0012061285e0008a168feb00043fa518f80024bf23ecc0010fb12a460008a90a2f700049a34875800221d25b2c00116c9367e0008d9ea05b00048164ac380022b0a10ec00104393f660008fd8a2f3) (q (ReplayFast.packedGroup 6 0x2a249b383e29d27083c7494f0b82624e7a63ac30b057d314681a8fff08492dc66288b7118e921861688860986b048c785436986d2436c23284671869436e616846d1ee52c165858afb0a2e2c1281ac5f50bee10924dcd2df174526c64dc89b10a2e26da7a6c64d09293b0e397854b25ea0d7a68ecc03089e3012652c9630d761d3c81a8ae0939b4fec1f8926093870af427987d71f861e24a1549bf8a762fc24bdcd1d1e9925c64e189cd0a2a26fa370c97b136232944b8468ba3fe08bc19f8eaf04da1e247e183171d861b841a390db1f861a2c38e542d91f22c1aa15d1b707b950a65d38b06a4c3443c93049c38a2614644e1527788164bd28d3cbf1160d3cb67968568a2d3128c97e50ef8a8613fc07b92fc97bb43f42a286bb0d7a1d3c3ec83e4862b109421583f10d8603dc012866d0d760c54169813725452f5687791770c1f1bc41d5860f18c5245629d89e5134640c448a4b6996d22f543408bdc9e0f3c1c93b4cbf88da32fa877d2a70f960eec29f90d322d218826e9c42519ba4452259c53f09fe40c42594cbf88aa38946e990ef197d465629d89a301ed40665888b1c9e9b3bbc7a68bf89f77285435b4f4f862a0b4a70ec06d160d372e49286b69b1f1254583436b86d61e0c1f24c139f9a0d82373ce2f186a055c6c743699e9e3d1c2398c1284570144215417986d21e1c1578179158a0f941ef807525460d7411587291b961c7418d86e70775372e8ca91a7018a13f46314cb79c3a372c65b90ef182d2da63418b6898db0d6c1a490188197032c0698c6c897b0da47dd91f5030212f2a13c3ef00d95096012801b026d508e87b8360a36f02dc8db48698f9627944348542a36f0304122440d8d9a10348db541789f64d8aa09d18f07e209d4215402d805e00b459a44f3857a3f0c1ef449589e6125280cd01907bd32d665a846708e632da65accc508da32d2972c3e5253e0f7a922c403248949b69368bfc9dd3116c7bd4bf1a8263ba4239846517e13ba65fe84671dd14a1e4ac807b02660d827d9c78925c92e9e943941691f323e47d98ba717ed50862b0939f88164e7aa0fc5f30a9a40342b3840b0242507682988d89a3b34745fb845717e5347622f8d1ca8372c9c2cc89d6a833107429d40dd81ba3dfc76387011ee5505e5fe8f0308b63bcaa0ac72d080119ae39686690cd6498697a835c962b144c58a51dda6c62e641f24fb3a4c2113c5f847cb818a1f2a77ac35b06ba013c7d94e619dea39843428f0e82f305e48ee54139e062fdc2368ee2a81348ec1429071a8120d82275c73520e1003e01684eb001d1dbe18c876e8167153c39d80b2a82313f42c953078be64c1a5c5c5a1171525ae13f896aa29345548a48028a81f35f438f540d872a17346a14bed9d363e346ca48a797da366413888a6a73f414c1ae539b9aae4f22949c40d25254e4e32f9352a687111c991c5c1243546ae7ce840f05114666207910ea29704bc08f8874a293069454691b2a0f3226c66e899c970b1eec13d86cf170a0bca6bcc729279210f488744b58c3a12d226ac27f09a934ae6958c3502ba38ba572c6c720f2452a2ded1bf0b7924366bc890c93bf1de474249cb85e60be47c1932282cb46649cf81649227277c4e5891315c91a268a48688a0a71cbc8294923868e248a8b4c5e52735220e32f93928bb3220c2ec408d8bca02328b0c5eb235523862fa88e08983183426051498e7645a266ac5e919a9446e077911a9d37198c74d4c4580fe31127c5c54b22913a7e16a8e9e85f70bec35b4e8d8e6e3e2a06bc5e91d19003e06b800e9e7b030479e51058a9e441271dc0191c7527f6362934280070c1c00149ef8b4e4582144c289278d277e4f78973043e27f2486c90d13bd502e7748ef3089e3c0aa04c05121ed501e36582dea61f169c3bd87e90c16253c105930891971b4404a88ca9aab17a42a78615261e44ec6aa84caa7ef0c842714d038b9a340a9dbcf211812115478b469f8e7a1cb434f910ea76b1cbc1aa93f6a6c3014421653158e724d8286fd20d20231cf422185470b3a486a6c9d1bf22924f4244ec39d1db520de6cc889c8dc3364c19f9315276d1a661b38d9323fe080419f925b276a0eec37091db0f62469a196c7790dc23414808883707621a6489e80b7065a110c36490dea80b186c298536184424d82935c26d04fa0d649355403868e4a8c090927aa80319a4857469f888e1a7a9ffc54f230d4ff66ab9186a7f709f40288360a7f31cbc9fbd14920a54fd69e8840b1f391bd63be86f4a7e74bd484c8360a1e30d1c8788e3704fa14729e6c025088e4f329e5c4472791414e1a492f5049a443a724c4430e7a414c72443ad875e0eb4063530f8e72110c2a7930ea6d70a741a252fd86da443c9f9454d86ce1cbc2a6903d8a9623626ccc419080e4bd47c28d9891e31c8430d917681bb03749b54035806a23c4906834908324bf2724d3c906ce3f741ae827d27952d1e45e827f06be2d1c32f903d053639229f9d15700462362298c77d0e7614c29f8c27f117a0db41ad505d8b5e41729f7c77b27dd22f639683490696419484142eb85d622f29f7c3671d85496e2a3859d0e7a110c83193c906b940262ce925a9d871ce4761900892470db449192a2a39709f48e54b4785022d1a987c615261e172a817c23f205d4fb66af815b17dd4fae2ce91a4a7d3) (ReplayFast.packedGroup 6 0x2a3c2794715853a0d9c223871506c20d741a590988e2b0a7437a83670d1b0afc027835704da50d434682bc8deb0a740be8367282e1bd41b0835d20860d2c34c84db07ee426237ac17d09360a7437a850106560cc47388dd304fe09f485a84db13ca217a37ac29d08924d8c14e873d093605f41b38d31160e1bd41ad8e3704da09f4a1684688deb05f46988b07053a111c24d83670d32443c8e58714853b05f424d829d0dea1e1c3648ff306ce47fc19f8eaf040231b4136827d1b1e4a8c1ae872f0e520d2c9918c8d280a33526c7c6c91f6a1e6c0b38c290a1e4a847e84cd58f96187a55ecf6b1dd230ea37ac49b053a05f41b386f506ba0d6c1da804f04da30f472c92fd157a363c15e87d71ada3f0c0628cd507ba3f246464d8f86ce1bd41ad835d076a30f472c833d009e0d9c8779428957b0d9c0be849b053a1bd41ad835d009e0ed461e8e5925fa09b461483851c6e05b49138a8f09e62af46c74e598b82272478446f586ce1cbc394834b068e0d2499191cb25fa335472c84f3057a1f5c3be8fc30182031437a4e5986961ca439793232396374c19e90ef04fe0d9ca144dd386ce39648db429d82fa0d9c14e86c923fe0cfc75792e9227a080481382bc8deb0f7430f8c8c853b1cf424d817d06ce4ba46e9827704da09f4783835d0e5e1cb41a593230dea18fc150829d22d23292783c73d06ae30a48c381190b82418a6e9cd3125d21cf41b3836106b61cbc396834b0692415c991812725fa05b466a94051f3e3c1c19892a71ba6363a783c2b507ba0a7499e48698efa21a224dc49b02fa151c1708367283e50842bd8d1902421a7c783900306ae44a2783c2e106ce0d6c1a489c31cb30cac96f469f888e4a7a335cf0717f9126e0be85f311aa0b841b3941f28423464090866b093609fc136909913860cac19e8d8f13ca3eb40a6903127061c9458c449b86ce507ca10854705c20d6c0b2872d0692414c58384011386126c24a466b82fa0d9ca0f94210a8e4a7c33584a3080108766b28ed506c639620bec36723fa1a7c195821d02fa471c9d9542d8b82215c1fd9156a84f170487b801b27372b5422591a7a85e163a0bed39b06ce509c136827d24c20fbc0be827f0a76469aa13c21d0d3e0cac9d9c36725bd05b60b68594a4131254904806ca7370d9c34f832b043a05f496f827f0a7650a296fc35b05760d2414f421d82fa14ec1b3821d088e4a7c96f827f04da09f42128b0722ae1c5296fc36706c20d6c967910f1d72049c38a8b06a53f19ac9a9834b06924fca10ec17d0a7608741bb9213884a363a10ec69f06ce19ac9a9834b06924fcc00d921305420872909c3670cd64d4c39e82e1279205f429d83610ac23ae4a16469f82fa14ec1b3869f24264a7c4358b07084a2fc294fc53b06ce46dc13f84250fae0af418b83dd160e3ed423452138d3e05f429d836724260d841ae886b04fa1094583910f088e23e2909d1b7009e0d5c13f826d1852461c08c85c1139224da8dbc367057d415e7da921282db05b42c5469f82fa14ec1b382e120ae0d84951886b04da2c1c570869f13852b867ea83e507ba1df43e5469f86c209f41ae910f088e0d2c396872904da2b6c95182e10d3e096c14e8b03092a463c21d91b715c23ac487a51b78a1e412c9c1469f86ba0d2c396872925460d842a382e10d3e46dc8c7843b253e2b84632529fa21e0d2c82592dea36f151c2b58751211e0f94375929ea0af415c1b38357057d415e090813305c20d9c1ad927b04da270a0becbc3067e05f2646c79b06ba1cbc39490568f37059c7da85928d334fec6ab41f78bfa14020bec36703ee05f43c383e507be08ec38187cb10ee08041dd831b0d7e1c7a0bec78707ca0f7c9d992a3024e05f40b38699088a4bf234cc78724ba348a0fbc1f70b82151c3c3836707ca46dc1ef8201191a0eec39d879b04ba1a647e1479b86ce1e1c1ef8c8d27b207dc2e083e5040246dc1dd931f056a09dc3cd4c8d86ce1e1c0fb85c12546157c8e141f78f0e0d9c1ef83e5040246dca1383bb0e764b340fb93fb191a4e6c1ae4c8d8e764b5c2a3812120c64ff464641f78f0e0d9c1ef83e5040246dca1383bb259a02cc39d8fd510ee07dc4e485f923d60da458341f78a8e15942c787530a1e07da966c167259a0532a13c36725d24dda4dec6e1136a26f42ff89b6a76b509c21552678b7a1c562e08468868717c438a83430f59195e32e865701e21c5427e853ea48b499c2e093b506bd48262b092d69efb19dc75b92088687183430483429e2b16644ff4e239e4a119c78a4c2b8b8a30aa6fdce2b08b6389268ec4c90d660bd266fcdfb02ba055c66f411198722e340888bc499df215c24a4ce580da4364234d43106d211d4234846f1821100e71184031efa491262fcc5f1a3a11542338f1c98bf3c4c600845b1e212cd622584949603199ca1a49378a762c0228dc51b126e115462f8b3519de07046724b01884a2c02a1bc6bf0e4550d60cc92e7005150ce28087b310b133c61608d4899df33bc22a8cf0a16f15a485b806c82232ec46158111174550c61b4943108d6118c6185431982e11c47a552098e561cb4392866311060d7c9049062a85f030c861542b89b2140424a539f804a10aa9b3c20320994b7e394869f088e143c9c150db8aca1d4c33d4b0186d22c02609d2cb182540d67e583ba9fff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a941f283dd0e9e1df415b8d2d05f24b543e58fc311961f74820844703024f0a118c23123fa097c951827105c22c6a138c111055e0114609807b07ca0f7405b80b511ed097e088823123fa09b415780451f9a30a41f283dd0e9e1d4412f87250e7a30f4583827105c201d40c0811922ae05a414184450a022f72141c111055e01143cb93c30b263eb41418425282640ca141c39718961004510850321fa410474f84571d4109c639e879707ce01ec05c82710af6112c01283ef0aca04da138cb07187a502c13884df24ee18aa138cb07187a3c0c5888b151645097e0888231008a09b4614835704be06048ab81692252164212fc111046201141368c2906ae1cc41578fcd07ba0f943be91fd00f6419c05b80b501720eec974866d24c2112c2e08590846304441b0835b00861ca439682310f0620bc12f93a884630d6c08883610086443c1a487290e5e3f347e5823107ca0adc1ee877d1f860c5c44783bb088e1eda118cb0706b604441b08043221e1ca4397879701d20aa403d91c105c206040b48c3d261216447d686990a02136c80c8f0282fb1b0c7dd4111822205f41b3919312321e241e883431d2604441b3817d1232464c18686ef0b4e4f447d98231004a154406383b5029a1824222928a846304441b3817d1232464c18686ef0b4e46ec9e88fb3004a1544063814d0c1211143d685950a5e40c43928425163105f6118817c84834f1c1388283278908c6551811082fb04441b3817d046247f43f0423182fa42340be931902220d9c0be8289004e3e3c8d58241046207641b5827f26260ad21b5c11106ce05f48d582310b82089c966823506560ed406387292612141c9e4424182220d9c0be8289003600947c7824107ba0f9424d874f0ea21df41b58fff151a07841dd8cf5016e4a4c051436b804e46ac09181d91f86249a120c11106ce05f4144801b004a3e3c5f6824102462c5c0c482eb245d0906088836723560764195827f25bd0766012873d268505f6088836702fa09043c390a307be0f9411a81d90f961f6438d8cf70e39076695181d9238509060be811106ce0904845835d06b60474098812d094224941b589c90b8224dc7c483a3039a0f4c1c843a386ce04441ae811d025a0d6c1ee83a30cae461c3eb46578aa222e21b5c12d0e6e0dac39881cd1fc230a2250c11106ce09041ae812d0262422c0be91fd0b822c1c224849b17323ebc27d879a89370f7443483e488934ed4234424182fa04441b38347048208c40918b17186a06241ee83e5151205242bc87510efa012c0f083bb221e49d405b92730942028a120c34906961ca4397811106ce09048fe89c90b824c8c58389370d3217dc93384fb191a150c5cc844701ca4c6a14ec01b0e5a1ca43978b190b2a044c30f85eb0942406a120c349068e0d2c396872902fa04441b385f502623e7493189cd1e161a648368f55270608240dd92fb057a096c65283190d7905f619f8241053a05f4088836706ba04b408e908b27a24b9c8fe89c90b824dc21f0d0cd00d905f6120829d02f90da65e58d5e82fb0d5c1a3834b0e5204441b3832b067a09f48fa817d046206240a4922f018e0bac24e85f725310a7608883670bea04c47ce923906ba4fec785842907e20cac19e834b05d6454c0304241867e0d9c088835b0e52498c58b8361023a47d40bec7290e5e2c1c4e485c12646505c34c836882230d9c0be829d158a1e241f282410222195c136827d08920d7461483e088930d9c0be829d0cae1e241f2824102222b1439783e18d16480214ec33f02230a740be878906ce044456283e5045e4b341f0835d0e5e1ca41a5834913261e241b39099088e13ca1f0c17d02220a740278367158a1e241f2822f259a09b461484f30e7a126a088c44902fa04442d3902e82230d9c0be835d1f660cac14e834b21320f841e7937904fe0a848e092a320861e241de811112aa2352088c843160e478408884250bde45bc32c860d20e9044661e8469092a15d42be850119d6044465b8973196a119c6ae8d2887c31ca4397878912be0f8411780c7259a11144c94449853a05f41b3827f10be0f3c224866b12aa1092335c29d10be0f3c195817d06ce3ecc136827f009e210c33585a722ae4b8488e844508062c1a335c36702fa0a7442f83cf08920cac13f804f06ae410c42183bd1dea04dc07f890125d20e9461e8b070e2a19ac65b8973197e2dcc5e281c1176124060be8367053a217c7d9827f12aa210c5838bf111ab4cac29f84ff206e41d242fc32b02fa0d9c7d9827f009e1e24421895f07c2059c11780c70c121e5409b802508562c1c38a8f4d0b251c5642f8bf08d1b166c92a83ef26050a760be83670cae0cc414e465786b61ca439783610f120f94636816709371a344c9429d82fa0d9c195829d079e126c2d389ef25c2052481a449b86ce05f424d829c88931e242cd941f0891126e7e593d916b60f3c1958fb306b60d2439687290e5e0d843c4895508924ea400d8bd527de40d43e5932b0c1a12b448086588893166c2f68656853b0cac1b3836106b605f47d987290e5e1e241f08167045e264c063844925bd05f61b391fd02fa0d9c14e86c911aa126c37ac7872709126e19f829d853a126c0be86f50e2a2a3a646c50109f63e648ee85430e9e1d4407284e0951f14041b391b704fe09dc136827d216a) (ReplayFast.packedGroup 6 0x7dc29e89cd127e0cf41ab8572836700942f384ab036503e603980d704da09f4930866d004a3e1413f824701f20d1ca0187310e6e30f41b582310fba03ac05a83430bce22a41228b071e0625c421d8f151e1110ee4b8843b042a2d4221dcaed0a2a2b721b5c07301ae09b413f827d01f20d1c951816928063e14930866d0e621cdc61e8d6d004a091c15e836b1ce246544dd83d30686179c45482450aca0fbc90443d3818202d41a24343836a12e20b4cf5520ce0e4207cd261004a091c0b4835d1f161ca405380f908760f4c6758231016e02d405c82d3068510ee33684ab08750f4e0c183b3048e06e461f897281f349847c580a70a760d740128f85029a3d5488b80b5250e03e46ab857d0ad103e61d9824717222c1c19e8cdd10e203e219ec3b30a36278c62f4169a4c219b40128f85048e0d5c19e8b010e621cdc5838c3d02d20f4c1b5823101d602dc05c82d30df209c481089cd28150f4e1d9824703060ea64898e1082d305342bf8589016a2794943806c81af0d841ad8fcb02021cbc394834902d2035c80390f700864c8ca1382bf254e17f206bc16920e2283c1b090f70086006c0398fcb07660d6c1a4872d0e521cbc0808247075202dc05a80b905a605341e980d70a761444225853103061822298c53b07661532288c53b00e6283c7e583b3048e14440c185d909d60aec3a786b711121822288c0731f960ecc3e485c109d60aec3a786b7111215321e9c61f0c42165444482ba8753283c1d982470752035c29d851107a616ec0c185310a6a0314225860998be2bfa2ecc53b160e17044e489711e4916ee29d83b30a6214d4062844b0a9b23e414b8bde8a6b0d1487d45318dda488c9b582be8a230f4c0a643a987a6144406283a88a23031c63d82be87a703041d4c345057d05a61ad836102d24ef4507416986b60d847e5834925ea0cf439687290e5e05a435f8c65094e128c1ad872f0e5a1ca47e586bf18ca3e941b081011a962c1c1d580b507510eae0a6861f27050ea61ad83490e5e1cb43948fcb0d7e31944e692870a7a23e20b4c35b06c204047e5834925ea0cf40b480b7016a02e4169814d0687187c1a143678e9e3eea1a1c72d0e524e0c1fb84470df21af20b4c361250e0d6c1a492f506c204cc1ad834900e605a4223834282d30d6c39483612792167c2af8561160e1e2c0b4434398ea3d4a0b4c7550d8614ec47c407380e604441b381691f660d0c8c983a9075645dc29a8e6a868701cc1b381691f66176439d8eb10c6a0ea4307433d89564da20b4c0730efa04441b3873b1d620ea4288816906860f4c2979177067a3a0c3eb452f8e761bc489a45118e763ac41d583a91eda501429886f118c5134e30a92970aae4d3c25586ad097b443c67d449b8e5a0c5c88743d39eda01dc1578ae10c690d0e13b836700e61cec7b68eb104da151413e83ab02224f44012866d1ea210f42a8814d06ae16543b583d285c316749308d791ea101ce088807327e20b8424d8342894325ac58d449b80e616ac08843d18cda0c5c35d8fbb07ee0fc49ce848a847f0b4c7dd407386ce08fc088807306c20d7413e83de8473058c702407380e608fc136823906ce09fc088832b8b762c6a11cc1110bda36642a691e280e708fc08883671fba3f2c39787290e5a0d2441b8239275201cc8db81111fba1cb411f872f06920d9c7e588370e5208e49d4807306560d9c08885a31c924b7a11ccfb312320cc43c49193123208e42f883d120ea081c10781e3242a134c32c43df8b4635e21eec7290e5e083c8d643d3862e4db46e58cf5203d08fe1b3811102d209fc13e823f06ba35e439491f50b3a2c6a1d1c43d09110c5e2519114850716742038282861b04c458d42718cda1af2122c27d04da22c42bb8940847f05a411f813104fe0d0c0b4823f022204c413f8294847f08fc0b4835704da09f41b3811107464ba413881371dea03fc1ca8511062e0c4c18689c300ee031c122844107ca49742c9874f25810c360b4823f04e209fc18643b58952184a138c16904fa09b46148367022204849f984070b3a09c421e83c50ea2423c5f590671faa3f4467e43a382d209b411f827f06ce4b943a88783163609c61b3811102424fa49f9423f82d209fc138811106ce441c11f436b97fa38140ab8d6a862f0e94288427182d209c41b3827f04da09f49308317068712ec58d431782d209c41b3827f04da09f4930830d82220a562d48b1a84e305a4157827d0222009409b840704e20a0e21e848e84e304440b4827d004a167409b416982220d9c1ad872923ea22f40b4823fa7b62c6a0b4c367022208fc0398168847f0d9c15f836706b61ca48fa836706564b7c1ad8111117a0d2c8088b1a82d30d6c1b081111af2167487b411182d204441b38fb304620b8456285a7047e0abc154832b0dde0d841ad83eb261235fc306882c8463256403d804306c105a61b3816882f33dec73c8f6f052a3d820b4c17902d2044411882e1097a097e5f18b1a84634f4400d802502f204443ee8c1300f602dc05a833d07ca0f743a787510efa0eec0f192e9035222cc4928fba82f347fc0888fcd182605e41b04169846204441da827f10d63e3c394872d06923a9412f818102d2164434c867884bf3f3402193a900f6103c19e905f0cf508c6118811104ee0e1419892c915b61ca439683491f9a)) (q (ReplayFast.packedGroup 6 0xdaca11827f054a259c7ed851107290dae01f8137182608c4075824300e601c405a80b70bda0dac13692611f0a0094263856506ae27341fa82770bda19743a7861312c61aea1b5c35b241a1cbc394836b0ac9090e09b8231016a01cc038853528460a9413f80eb241e00fc42182428c57113c78b460f88b2114c78942438a222c1c1ca8bad084a090a288c347254612c696e84b8872b2c1c121842b23821d6c54a42438eb63b5476d84651d9d04de01f8843072a0d1c95181691f9609f401f80730962090c09b942501fe12e41c88c870402144432a4243807e17b466b8395254604847e5826d068e00fc2f684b104fa3e142b292f507de273400e80730486183c9958613a2620d0a307c06d1375090e1ca8fcb04fa09b47c284b125464bd400e827f068e01cc01f85ed0aca0fbc0b487c90486213c70e44b1872a0d1c9518fcb04fa09fc1368385007e01cc29a8137284a08ac07f8b5b09722c040619013089617643c28bad238612b432284b111f22bea2ecc0c107a61f5a2ddcad915420e74587454d88d22c1a288d3091f7a164c46c8199224907fe0ff92cc872b0e54421803e872b0e54288827f20e2283a288cb1b072b00fc29a83950eae0d721cac535007e17b409081330b7615942a685d908520fbc1ca81670a22210c51d8609a4122c1a1cac03f0bda14d409085bb0aca0e542ecd3bd22e116ee397903c872b048429a803f108649542a685bb0729117e61e8c091e42117c79745bba186445c9dc86550f0a4caa2a6c40b283914d62cd803e89674cac29f80c505a612ca288ce6926d1138e39493ca89372aec6b38a9e8893091c4898b4c872b1f244e9436ba442443a14bc72d0e5e4ef486d41b99256269207cc0b7053d035e06293ae807f01cc06b838504ee480c362872f0e520d2c1a3831525b603e487b90712812006c02482f705f20b14199803f052e2bfc12387c903060ecc394872f0372486c1b3cad5261106e67dc8915139206e214bd0c320c6030c4f2844b1f7227245b18b068373388c603403f80e6091c2e0803f03720a5c1b5836715fd0dae7d691250b290d9e26d850111f10a5e2758915166d06e64df83b3052e2f7c4d9403f8b8201cc86189e5007e138c3a891fa807f3afc86189e50afa15e47aa83b3048e48cc904934f052e06e401f8db9038232620dcc2470a2103e606b83850e5e0d24901813324c21ca439686c501f206e218ac2310fba03a44d741b9a0c60fdc22284471a9103e606b92030d8a01cc2af87550b3e1e2a06bc0f901ae06cc50e8394836731042e040d781ae09f40dc833d06ba03e409b80ff004a3bd4361827f04da0c54039836703663ee41b5844907210dae7dc827d026e040c012851b0e6e418a1b3c137020603fc99080250d86170439b8b010a6a146c2ca8f9f26ae256447c8afe867b0d1c8878c1f093506e61ca8c4101ae09f407c839503720cf47dc826d00e61cdc3a683670e9e443c014835d0aa603fc29a851b20c50cf677a836b0e521d3c3a441b981ae09fc29d8073072a09f405380f904da0c5439b833d06ce443c014835d1602154c07f853503722bfa29ac4b90186321c9ac41b984fe14ec03983b30a6a08c405c844b037114d629d88f908960314298c0b9068a1f5a28dc44b0f66140406292f286cf09fc57f807304fa009409b936f254619b429d80a704fe09b418a851b0a6208c405b91fb05a60d9a298c53b048e33ac0c1897112fa32aa28dc44723820a9424a433d848e3d5477a87d50af215f4396834706ae443c0a683dd163202d42558959067a0a5c61f851193ea27b470743ab8bfa199c36c8e86872b035c13f827d01f217040d986bf06d62724136831500e6091c1ca910f00520d7458080ff08920eac5834449a36649e49e143ab87560f9c89284028757112415782a507550e56012866d026e0d7495187290a2a0fdc9e4436b9dea1cbc394872d068e443c9e483f718c906ce06b827f01f209f413689c90b8206cc9b841d993921704951936f03b2060c2ec41d986ba1ca439792a319d608c415782a5016e2aec6b393371c6a28420d9c1b3221e2c020d9c9c90b8215440ec937081f3035c13e827f04da01cc7c29261004a19b407c86bf06d606cc11882af054a03ac05a920f0e4605343a88395068e0d0c39889410aee2c1c12383ab13a6166459143ab9ace2aec54d43958cda145458383f7037321c476d8ed108b23b520d9c0f901ae09f413692611f0a06cc1a386bf06d609f4122866d04da500c0dc8d6d09562b9c35a871105790dae8de8a1d0abe4212122c40b25b2440a0dcd2a300e600941a383432026321c336826d04fa500c6b68169048e42e40dc885707de1f2423489bc837300941a190b92026321c0b4866d048e164c2b0840111f22c3c0dc86e1136e17fc4da41b9990e35a45e881b9040e0e543588bff16121a1c91e41b9871e2f7c358875917fd06ce07c8d4b01ae09b413e92610cda00947c2827f00e6091c0d98b070372091428a89cd094e128c1fb80a706d60d7419e872921720eaa1b5c26d0cda14541fb84a300e609fc6a58b0704fa3e141ab8b0106d602dc1a087d686d70ecc1b581830a21145635f924b0d691446336840118be129c29e443b99ba492c55f436b8cda1f2442b8561080223e425384a30a7909163368025048e053406080b501860b4c04f831721ce) (ReplayFast.packedGroup 6 0x3c843158f2887f303ac2a041dd80720fc416c849883b332c479484b71e2d01d601c8075080a07649e883ef0909076601c93d1007201d4202802707f622240ec851504ee0cd415b41d980ea009c444803903b20fec202850903ba10fc7d38d49057a1d3c23f874c83bb0fec00d84050a1201cc22383690df23e9c6a480c10e9e1d4c3628d850e6e028c118824b2252077415a41d980ea0fbc0ec82d984fe283a0ecc075007201cc0ec8d2505b201e421f83fc85b300e40ec801b1a4a01d420283fb07f201cc1d9842f0e52319435383ef1f3a14242238c3d06d23e9c0518a210eb60b620ecc075004e22241fd801b0072101428481d904ee1b1431a8f5283b301d421e803900ea0fbc7ce802711120fe400d80730a122c1c2e089c91ea6118c020933318264dc40ec83570d1d10161fb93d0830b3c7c79284591e5d01d601c8075030a12149fd93d1004e00941fa84050a6a09dc83c89a30321121689b93d10cda307c18b418580ea00e425193d080eb06148838074844b2b2c5758399155501d60c2931900ea00e4112843ba00210921b4c0b701721be2112c48506b60d7413e811d124a12849e8418580ea01cc01c8185085e2f8c692872f0e5a0da421d80791df63fdc1128a1922d6413a21dcc5108750a5629d8c5105290da60c285ab007206145f1842f00ea0da4242c72d0e5e10ee20093d086d33fec212429d8cda14520c2c039030a47b48e3803906c20d6c08e872f0e52486a11fc30f068907761ab81e6830b01cc1d9807500724f440138185070a09dc901872f0e5a498c20085c1090a0c2c15f92db0cfe1e2c36281dd05ca094432e8eda830b00e40c2829d27ae08fc2428909163508fe01c829d27ae08fc01391c706150a760c2801b004a009c01c85c11f3a0fd421d423f830a00e4334823f053907fe0ff814d0f7a48ba14ec07300721d6c1d985c10e7a1f8409892630bea1a6c78d82a506d2274a0c2c07500e60614336829d163212141fecec90a621be214ec03900e6170409885f5237e0d7478d87290b2a142c42486f9016e4e1a0c2c039030a08fe9eb81b3968e2c6a0c9cd7123aa35ba0c2c01b004a00e42e0853b16de498c93d8b070c7e05d61528ba680eb00e428293d1004a006c0d9842f1a4a048c3948075200e05d47dc87490df21d4406084ab0376406a0bac1b30b5a01d601c81b302462f8c9e883f10a0a05d414a913f0a7a21dc03a819282eb01cc01c81b3085e1ca40918d2517c64f441f883fd003614141d985ab160e21c40ba8c5f237242e443b922f053905d6020818502ea077c0898594826f04dc90941b383660e1439493c9047e16a40d9803927a21ac444b853b04ee0c541f8923b1f3a125457f423f836600e43588897240609dc03986b10f161b140eec2f703ba1d520d9c6ad00724f440d9835b047e4f4413f83f109310a5624483d1160d08fe1f884a083671ca49e4823f00724f441f88f9d036622f414a44999f3a2c6a0d9c72900724f441f88f9d07fa009428293230366126437c80c10956413224cc11327a201cc2758751095642ec826935706ae0f4c11882be847f1ca401c93d107e23e741fe801b004a009c35685951eaa07fc0a680c1016a1a9405181e3245e1d441ab867b052a4c8c0d984eb047d118e672932d05790f461e88e6d08c63d2c22b8f3e87a3126462540398072184c1e8449989323d1c22c8f3a88c7118c2288f608c2716b49a644a18e6e47621e8c3d100723fd425043d187a20e1439689350c251a666048f2908b63c82345cc0b1e32119c795461380720f441c287291a9e184a335cc3d1e69197664c8bef1c7a3b44769803719d919661fb8dd08caf4d041794635887e3522309c03907a209dc98e8b1a89372b345958aef165a25bc594425184a22a5c1cd839d15150f461e8849b26990c2e15f830b0575126e1e885ad00710f461e891c7093514d636191151e9e1ad224dc35b06921cb4394872f00720d84093811907a2126c58d45118a763b54263cb111609126e50786c119ba31921e8c039074704ac98e826d0b420e561ae872d0e521cbc2b38f2d0ea62734632403fa7da3b5a01cc03f220e00e209bc2a50c7d00e609b827f00722c6a141c43d0b29090e10b821515d104de01c803f06b641c4396910721062c6a01cc03f048609b413e803900ef3e1441b4039848609f4136803f00e601dc09b8283055e0e541ae8121007205a497a8f85080e15941e287530ea20d0c3918c8721a900e6121803f00ee04dc1368283055e0e541ae812127e601cc1d982a5055e2874123827f080e10f4244803909360e8c0c189131bf10b6674c8eb305b232c21d1c3b3048e21c46fc81591abd0e5639783571e5a159c2418b6085070e541ae828325e901de039824304fa09b401f813707a201dc1ca835d0242131c97a8f85003a101c1e283a30685131e2a3803f026e403c03983b3007e090c09b83d1072a0d74090826d27e601dc203843d091200e4a08854087a304dc121827d04ee09b401f8073072a0d7409083d125ea3e1400e8407078a0d0c05a83a3818615041d143d1a5ea3e1420385650ea6007492d843d09164e7416983d0872b0d5c9ea8f2c86d7273c10c89ac848700fc1ad813706c204cc6bc41378b3a00fa038cb2f164a2ac4502883d15e500fe039803f026e08c460980e9016a01c490780eb0486))) (q (q (ReplayFast.packedGroup 6 0x2dc46a682dd1725064e761801d25e905e690783fd0a7d01c601c836d06de01cc0c98c3d06561f7415982b1055601c40bc85c1026216f42fa8fb703cd05e60de91ed1392393c6648ec71cfa048e01b87eb05ba093c1344071875201c409181790752151c58383b30fba1e2c1af920d0c1e1ca439683490a760f142b587530eb60be41148484878b011c2ae807b19ba1d5405b83690d7a1b1499b4179960e0ecc0218355265e04842b0892510ae1d6c242412380e20ea43ee812306be483439787290e5a0d242b48567008e1d4c66e82f918c9048e03883b3075230f43c5932f0c1e1d6c79781231e5101c61d4878b068e14749068043265e05a403d80b5241e0d0c1c78ae700e215841a3892505a21aac42b8b1925e901c61b4920f187a1e2c1e2860f1cd2489421485fb07de05e4091807082f305e47948e7906c63632038cf7f1cfa471403843a98a2a0d1c28e804300f64b7483f432b80720dbc0c98c3d00e61e2c1b6832b075204c48f6854107662c1c30785728a8300e41b78193187a01cc3c5832b06da0ea42fa91ed02623c6c2de83471f1214747c0853b1cb64a1413e81a102e61fd458383ef0aee3d9c4e986690496483c1b48541157a1d6459643a98f1627242e08f89126d0cae01c836f032601cc1b6832b075115ce29d875b0a831a642be865c87530ecc1238c3d0eb60ea2195c32b00e600e41b6824706de064c61e83470a82147413e8b070b8e274c3348f550ae612e40a589248b8f09f41368f8524d617cc29d90b68a830d1c61e878b06b204cc09085410ac2183c4fe89250a76215c24a85bb160a2c2c56c8709143d0dae1b589748a8304cc2e3853b0a8210a41f78e1c8b8f1e2c307432b80e600e41b6824706de064c61e89c90b82244c717419380720dbc0c982b105560cac58d91750b7a171c31f432b80e600e41b7836d03260ac419586348b8f011c6ab4515848e0ecc4e485c104a2244c706432b868e1474021807b016a12e418680ff016a4ffc0da419380720dbc039836d0a6a171c31d85bd237e17d40988f1b160e0ecc3c5860f256e1d5429d928506a61b1483681950cb2170c4e9875b159a0e04407881d0326084c1e18aee832719fc0f38ac9009a4ff428a832b02a2064a334ccdf13722e3232ecf291812344c6ba815312e119660ee804d00c118ee03985c70c570ecc01c836f06da18aa31ac3b30c571d6c224460f8be642fa2e3c347256e14d22a6cb2316422bbc55685c71659150629d854c8a6b00e4298c36f163514565dc8e0b1bbe22b4704450b86aa4ada284c347256d12de25b93b688c725641578462896f12dc60084611e2112de236845318051286a12822a8933011c03d44638a721c8a228c13300ed111695683448877108c8cc442f942a0a641324401876621c478b8f21090a4edc2288c1b1e5d0f9e7aa857907410cae6878d1108b62dfa119ccd909c108a6280851b07f611146a44123960a2c44a0d40a3a3762c6a03ac0a300c100e601c80750be2335c1198fcb04fe00e491c80750656048a09bcf091c0a05646b54123845200e411992a3023a3f2c13e8925068e10bc039807504fe0e149e892390246210c5838c3d026e03dc1f38231241e3b6a1f3cfcb04fe10941a3826d1ada09f415e9391087508a61198347072e0e3c1678039254604747e5827d124a4f44091826d1ada10bc0398075045209fc1c2923910862c1c61e813701ee109421d83e70802502a21dc38500e61f5c1a280b901e233bc2314401928e215c32a423380ea210c01c823306ba04c48e3835a87bf180c4a0429593aa1b544ec423380724f4400d87290e5e01d42f88233052a2c5c01c807502464f4400d834907be03e214ac35704ee07761a58061067a406c051c0a3016a06ea07cc30b1ea603e41184137824601cc0ee41238072048c1a38fcb25464f4413e811d25cd048e091835b04da09f458041238e7a01d401c872f0466048c01c93d1007201d4271829506ee04da14ac01b067a1b0c2518321133904de00d83df09c6111c581872f0e7a46ec42185f1084a0a5435283210eaa484c09b863b0f720c542008f650b2908ce898860327a20fdc5e98b6c8247048c2d38232882706a42f5855509561782202c43d0b2501d603a834700724f4433692391f960a748e343fd818a32ca14ec55116f107761b4823107f90366869831b196501d601c93d100ea00e40ee829d223e006c012802700e603dc35f866d0d6a372c2558405070a09dc19a82c501b20a7c15b440581460b4c95380c12622126214ec1dd00ea0a7401c440180824af214ec0730d7e19b414e86b5070a19649e0429d8036009401380f70d7e0a746e584ab094e0b4c95380b70182028c29e84130931077603a80f703ba10f420081dd07f60fbc84180391f3a1014013807500e60ecc35a82710e9e1b1416992a71f0602dc9008d85187a2a9c56f889d163d100622381dc852b1cbca0a41dd803600940138075007201cc33681dd10b21ad4138874f0ea61b1416980b70182028c24c855508020a548fc843a852b006c03a866d03ba1ad4362827104b6009c169875300e600e405b80a3273a4a9c42c83b3052a4f5c41c8ddd163912660dd8061255e078a14ac01b057a480414a89310246079a0eec1dd220e00e41f88f9d0a760b6403983b310e22bfc242c4850c1e3c442328f1c890b) (ReplayFast.packedGroup 6 0x50940f8417d85622024997851c81ef002c35f807700e600e41b6834700be0dbc0be835904da09f415682a326221c7483d819301ee2fa47c28f930d6a1ae455f866d124a0b3c7d581ab0a4503de123805f139217045c480f6832709f49be9099124a460207bc5c113921c7498882470d7e25d407b90b9084a0d0c0129291032503de07b934b0856064e20181b9032505f601c836f00161afc03b836d0a3a05f490681331b9624947c182d10d6a0ae497a83f7094e0d0407b853d0c1105f628e803906de01cc00586bf00ee0d1c1b6817c846f244c5568b2d19ce2bba114c501271e21320f8d1250b25064e5e08df31c62379c7108e19111611540014185935a090c4f8417d80be50942e089f30d6a14042c98c87022612e203bc00b0db2199c824837700720dbc596803906de0db400586d906fe199c91182a72622335c2fe82d10546142438e851d16fa11f428682ab06ee01cc1a3805f00ee17044e4824702fa064c509839d0309064e12789d2830b25fc5118183843e019a0bec9ad049e286a03bcb9d1601017692b896880170ddc02e800b00e600e41b7836d00ee0ecc29a875b030609dc01a84490d8a09dc906817c83072cac596849b159a28945778ab9110105f62d788a706aa04cc228892503e60b242174077801601cc1a380770a6a41742de9175080e1064136817282470d1c0d493e11259036e21e8af0807b0d1c0398277059600f41928d0280ef01cc01c836d068e017c02e800b06de14d402380d90a3a09b413e8077165a244c5948b2b155a4944577404780e600e41b6834700be011c28e843326fa101c84c4047953a179c1a3803900e60d6409089250fce011c81282d10532340a06cc34702420d0c64385cd05a24bd42ce840480bf3d5402f409f813e058c0ac8b96813f2ee40ad8d3c80e3199c824405d801600e41b685350e7a167422193c9256d01560788444808f101c97a400b80e2002c0de803906de121461e836d00e601543ee82b305620aac18691410a3a08dc1d9807b008e16f41288e411d66398c0918cb080ab01c400585f100720dbc2428c3d00e60db406c8b0700aa036c136827704fa0d4c02e81852292064c26b806d0afe46ec21290bf0c9e027a06dcb07187a14741af872d00ba1b140ec80db06423e8c43d8c5081b70ecc2f8869900da060c84e86691eaa078202ec3b3187a1d6c0be869908be1fb4326914080ab002c03885f101b201cc01c836f090a2c1c61e836d00aa09dc362851d06be1cb402e83211f46100c43d89910a024cac3e3405d87661254234805d0afa42742a04055801616f403885f101b201cc01c836f090a2c1c61e805504da09f41a980db22920ecc12884b7224a017206dc5f10cda0cac06d84030c9a211458c40db8cda140427d894710ae35243a786c318e101565838c3d0a3a0ecc12884b700ba13ec02a40d9801600e41b7848500e60d64098812d023a2c1c06c822b1c7610941fa84a30d8603dc88a8d4906d23e0c27f82b920f208fa06cc00b023a04b401c8355090a01c406c86c5124a0cac19080db08050366005813100720d541b78485187a01c403980d90766094425b8c091e2e0174892846b07f60ea479740d9823a04b4098803906aa0d641b68073124a0cac19e82b91f0635b41c78af5004e03641fe81a90c41076628090cd0d69064e01c848500e2064c8f08424832717bc3618521097e0c846a4926b0e4a43c20c2d1e1216905f68f082290d86109206dc50109f63522005c00b00720dbc03891e11635027e33489d280bb302478b84671e51002e01c836f090a30f4038836d00e60d641aa805d0fba0acc0218fcd265e01ec05a80b9241e0da48618573013e12842ad920d0ac2249432a87310b06180c1a1875b1d6638447908d751e5219ac0c283010015027e61e809f24aa12c4200409f8a02112c26d868d2849017601c835506b20dbc242807106da01cc02e82a71f06036c02481790ae6027c053907b06d217bc361942b15921ae20bcc6c525a9036e7c18c3d21260b5c2b980db09420144906856102fa01b40c98e5b02f235b4429845e83271b0c25f89250d7505f628090cd1dbe1a3206dcf8304d2036c9048179071e214c25b40dba4aa5094744844b018a0a7a02ec03906aa0d641b78485187a01c41b6807305720174738804905da0b9419293051a0605f42f78b070cda19bc97a84a1258e100202ec03906de12141ac82b906aa01c41b68073048a1b1417b8b07059201742508051241a15840c992f5124a33741f786b51a9213fc904405d8d8a2f5c58382d504d2138484e832124aa2c1c24a8575076630f4a1288710f66112c2be8e411c221a2c0ec8e6319623ca479984e500ba036c0f8830710dd09162b98271094201442f6920d0ac2091472d842907de482419e80f1096509163618245124a4d2c22280f100d915ce4dd85bb16162b645878b0913f2085468b427184d213841389209064203c48978c4684e309c405c92b3089509c6280823f068a0314184827108951386201846909f64cb2134c5ef0d8609a427085010805150633481828a2b199c14d935e867b03c48959061068901561af8055067a46e4427914080ab015404c8c528a170a6c15c448580e214d401c850b23c10f1617c82a713350ea619586450c96215c85f8179096d0cae677846884d317bc36193f6849f)) (q (ReplayFast.packedGroup 6 0xd40988f9d16de17d455983e9014e41b40ff81f0814f0d741b0827d03b901e601a8039006a01e47e580a70c2a1cec13e826d068e22c40d881c2814f00d401c803500f23f2c13692a304fa30a41a3940d04fe3d4467d92610d5e1aa481b85f90eaa1ddc58d4079806a00e401a807301b609dc1c292030e5a0d2403c80b3014e06e439d85ab284a3a9418540a78c2a1cbc39d887f0ea214bc3b88da10556112c1ee4079806a036c1c2872d0e5e480c13b873b05be3e0c16280a70302061403c812725fa0ad421e8178830b036c01a83850e5a09dc16f8f830e76480c0538349284a3a9415d4181806a036c1c28349240609dc1c7830b06660c541f58181096a4c220bcc333096a05b2053c349263a04cc17080a681b706ac06d8377217a2c6a06dc0db0e7600d403983a30a8e05e40c280a30b3a082c090813320c6249421e84bc8417167412141858b3e3ec20bcc66105120b6206dc7e9206e0c6c305877b006a01cc4a780b5041605e42d180db05ae4c242a988d882f31fa4039877b129e02d401a932b098208c42ec412d8e5619b4214856a81f34eb41f890ea814f0d2407c40a3987a029a01ac0a304ee00d41a3851d064a0c3201ac0a300161cec03980350c2a153c0bc83551ea233ec09683230ea2368494b87710d5a081c2f14179806a028c362827700160db4039835f069606142f58ef905da18c41da8ee102f1061605182770c7a0dbc005803503722c6a096c35504ee04b408e8015124a0b241908264806b028c13b863d06de002c0c280a304ee0dbc01a80a482f309dc1af872f00161cec0bc89af1f060b140488097057212d45bb82830fb900d600580a304ee0d7c1a5872d0d8a1cec1b6836f00e6476c11b80350bea16f4176806103b20bec0489383058a12d211bc63d01c5028e11b834701460db4005854f19f60dbc3308245030b061458d4245868e002c2a78cfb0cde3d4430a851d06a609f484c8f550387091468f40a386de002c0518359030a029631e8b1a8147028c11b851d04fe14c2051c2370a3a002c0be800b23b601cc1b78237068e151c67d851d04fe0ab4158827d06da028c49280a5048e224c1f4875107f603cc0e18aee87d3151c8be83e887f71cec79e852f018d070e29d859d234a4bb47aa8247140628944898b2b063e070a11bc36f046e0fce1bb8b1a846f0fec1f9800b06da01cc09885f50b7a2dbc8be906d1e364a140f8823687f70dbc1bb83fb16350c8e2a7861509960c8c09f82070d5a45421fec1b901c50fee1b7800b03720ddc1f9807306da038a1f9c36f00160ddc8ed8b1a8753336c9244395853e3f0c3b7438fa7ca26ba1adc7252221071e5018aef155a2c840e38acc86a714749be909881c72bbc4898352814f091c4898b50814b41cc0718797014a029c15c80b70f450d0688b834086a72c845018acd26ba2ab2176cf1b20960bb40a6433d867a26b21a1c6b70d7219b42564341a0961dc219ec9a1073226620cdc19b054e26ba0cdc6eb03e6199c39c819b06aa012455a419b8dd63b9c1af8b770e5e023c0cd86191936487c34887510bb90cae0148c2901fa163a155c4ab05550c968cb81d317ad0c861538178861b27f40248bd685db1d446d242df8d8a195c35d86b700364eaa16bc77b0fd2168c29793de85672dec6748bb502a634e2155c3230c321d443b893d90bc50a664b889b0851310ec7ad401382a6004c62742718cc21b04144835b07e20fcc3948c6484d3206435b424f832e002a122c75109a5018e33386eb0e72096c03186b71cde3cda059c6150e76361c0598751218a3682121c36104da0e520c2c54706aa04840c2423780c20896026807483e317d40d381f10e76185490c41f18b7a04c420393d521320d7a0dcc5e71b0e167443f41ab8ef21b6c39d895b18f21db20cbc6db0ef21ec46828d7d0ee5064e375903682831b0c0a041858266249467d417d855a1dca091c1a51f01028e13e826d068e002c0398f5102e500f615189fa80170ddc01c836f165a00e401e800b06de028a005c03906de2ab40be81230072002c01e836f159a280c10a879d19ce06540cb85fb164217942e5417d80720dbc1b689d2824701cc01c836f15dd00f601c836f00e6002c3ad803c81b308942738648807b00f401c836f01b2165c8f68b1a81b3036401c836f00e6002c1b68b2315de0ecc58989d3043e019c58d8b590a26167458340d980720dbc039800b06da036207bc4110b7903664e98aad165a2bbc5918acd043e339c8e885fb0bfe1b4c6f08b2080e31b6403840478486061410f89fe807b01cc315800b807a0d1c005804701b209fc57240d9808e01cc01c836d068e002c1b786bf0246468429a85f502623e040ca854c80ef4cd45c6404786ee002c35f853505be01cc01c836d06de011c06c907300ed036628e8e5500ef091c4898b13144a4a04501404780e600e41b7800b008e1b7c1a38d030a6a0db435f82df0d620b4403b8f830be6440c386870f01b21364819827d0816483c8bd817c81b30ae4391879726a1011e1bb80f70072002c1b7804706b209b413e82ad26221c7458d8f852701011e07b851d008e14d202fc4b927860e42023c07300720db41a3805f008e03620becb23046e2c842ff8b2c81ef0ddc01c800b02fa01dc039836d068e017c35f80f70f0a335c16f871b0e324c5c31b82ad0a3a) (q (ReplayFast.packedGroup 6 0x384697430f90764bbc2a4801905af096416b430d83fa4202087c6c70cc2043c95442fb8d5e1ac492742f38d7e206438c4233846614ea176c66d034a24944f3809717ad0aee2ce82ed05750bbe2fa812f1fd210da176c12f083210da175c01d2226107c097856c85c319b44f9423f86d208fa16fcbb918de3794704895d1c250b662638b27162a2c2a16bd1d70cad0b46027828a85774e3456141a7802e069c08b901a81db03b44a840998bee02644d442b585923992155c6c31f7e1ad488a80930fa50a3e251802885130964014427784d609e497589e6806b00d413e872b04ed00d636185f70eaa06a401a42838bd61fe44a0427f9eaa163a13ec4a523a509de2fb84a5111a1fec0d493e312c909c60359216813717d40d48a99025e3fa421940958d860b2c5eb809b012a093c1a68fd90b9a0eb4035849f0d7100f63bc86db197634148ae803d076109b625285e90d86153c24e90952322082413684df012a031c40c8ea284db1b0c3878ea30a45099e1d3820a84cb1afc19f88a084bf1afc95841818f1206041f14065803201920e1c7850385093e3368316803b152c00e424d9dfa22aa122d3950271090e1878ca6847b002c86742378d8a0bea118c73b274d08b632f93be844b0e1c5ec420b85960bbc3df411d859627f408e830d002e006c21981ff0e5a341c8cb41ff9552086c25641418d8a05020fac6c523e107c63c3927c83bb1e1c8e141c781d649c20e1c5330bca1e7a0d9c61b1dc106ae2a385a115ed066e33086c10d764e5c97841938e56452c21b40618bea005c0978060830b50d4014872f088e16520c0c22f0e0905e61988b8482db1df48964165883610248aa41418c622ccc2f583b5220a45e416282f281d303a417c41278c9a3812091ced11daa116c5f741198aa6046208ec9fd009a2f5a08cc73b21ca33ea08ac73d16c9043e116823d103103de3c2938881c717942ee40db816a42c205fc2c905f502ce36388a0814f14043d986b8814b16848d2408b9f0e2f342c7407985960d6c7ac40759b02406a039c5eb034e2aba035c6f30de2031a031c04b05d500f636580b706520c4c69782f509a21c7a01cc72d09d100d625285e92642177c3958763111900b6244848f09f20fe2009c0bf2151002e00590bd005a0d1c0098377256e2c6a016c013005a13ac3bb800a805b004c39e800b005a00e42a78615006a049c08c816d2762461a01cc02d00723fec12f403980e6004c005803d065a00b401a812b021e2c7403c80130e7a00b400580390e5e049c887844702da01cc196812b06da34c49f8843115be2214563851107322a9a01cc013024e00e201ec02d006a049c005801300e64c3c01cd40125f900d6016836d23462c6c016836d24060e8a016c00b002601cc0168035007a00e405980631d061702031c00b0c2a004c39e869f07ce4e0a01cc00b0c2a004c39e93d1088e2db201ac01300721eec58d8073002600e43dd8035021e04c40534039805a002c009803900c601ac9e8940109c606cc2e0406b80c600d401694251636004c13f91711a6222f49678eb880c701cc01c8035005a04c403180e2807300d400580730fd2476c3bd894f040202d41038b1b04fe022a01ac02d23462c6c01691a32406002c03991db01c64fd42de85f507d24fec03a906c805b004c39e80390a9e00b41aa86670e6100b6039800b007200f4009806b1aaa00b413b803480d701cc0058039007a185400991b5086640240168277248a00d201ec7e90ef62d6c103894e805b002c0098073005900e601c835507e6002c0098547024204cc73a931480730fcc035800b00261cf4039803d04ee0d7c90680db0b7a17d478d80610122025c0528d570dee00e206dc013007a1eec039806b01c5029613b801316062dda01ec00b002600f4035800b002601cc05290df01c616f42fa88e1241a4914030822520d90296009865f05123ae2045c0131d6e34c475c8b47242a4b5a035c00b0326004a031c01304fe45c421d8eb8806b004c00587390d8a1bac7738d352286266c25484ab033500b603189fa8027002c85e8013006a002c016873b0c5a1ec437480da805b00d4016800b00260d1c84d85f700e61b0c0a08f511f1201ac84c88b9024501ae28e8b9d023a005443082d10eca372a01cc4b5270500b60058013068e00b47a88922805b00b458d80a5001500b60058013006a09fc4b584d50d9a059413385c11ef9004e1f98035007217dc039813101ee46fc5b785bd00163e2c91893f91b26093489990a525fa426424b827705620ab407a819f0e7646ec78d8f410d8642fc28d93830c361d9c3b18013039e133c334833d0d31004e2fb8f1b037a12bc1478b99049601dc34c8abd01921e840fa802d022a1f0c3e287af0f4a022c0358013198900e601c800a82cb09fc0b240db8d921de436d8523281d00e61278038814f071c4e9407995de2b345018b211646036c3ef93548073029c01a930700722c6c13f9171081a01e206dcacd155a38a459040a787e602961bb8073006a43cc8ed80a280f31b34396910f084219ea01cc36d006a01cc01c827f02820ff458d40398c7a2c6c31e807306da476c1fe4035806a00e403c8035014a0d1c7a893d0814b00d401c8035014e09dc7f28079006a498c05240a7806a3f9401a807901b6029c58d40db84fe09c416c40a780f2) (ReplayFast.packedGroup 6 0x35f449481af074100561ba86bf067e1bd48c2400f8efe1c6a002c2830d8e000c06683ff001e3e9498584ad202e18f405c80c30a0a014c0cd82f30e3a2f9476682e3055e472400a878705423d7c97c89c1055a350c6758189174e001415580d312ee0d2c3139268801f1b1c001800f0e3a1ab433b86d900c6094c98940638d8e000c007871d0d5a19dc932805307fe03d403185490742032413a8cd31f1a4bd42c38fee8193000c00788410ea21dfc38e86ad24ca018c20b87e10d8e0ffc35880f50cee014c7ec86d3125e0a0c49a83a10bf615243ad8a870ec222044128acf14920f0c5a28b3b03822782031c2830006003c38e86c707fe1ac4420877f0d5a141436f80f514ce1b1c33b926500a6109c2268fd910821dfc3a88d0b050a334c9ee8f8d155e177483993750aee161c2c180c709224dec06480e706b207ac0688aa7163e39446ad8063123608740fc8e5e81a33aac76b8e91194638040688dc081eb000c007871d0d5a4994420877f02861f8407a8935240903d60668003001e21043a8877f02861f84497871d0d8e0ffc14186ad0cee499449486b100a63f6408988870b42091c2b0913901ea0ac4005819515262a1a0cac9f7131d03d6363867701e603d413441438006003c38e86ad00164b8c5a7884081c70a1c1398028801f18f400785d1019a0a0c08986c707fe038c68f93a281db37ec5e240e38c7a3b3400785d10e1a4bc2007c6c70cc219dc330800301da1c3469d800e80c70e7c563400f800603b438886c707fe1414573892924820334071926500a63d7c031828327460abc6be82ad0296094410882470df616ac5f78ed919323b540078ed681db1b1c1ff8661202e1adc0298f5f1d99038e30b85031af9033600186c70f0a210438c8d8b0a0a1ab493286770582014c06685e50bae03b45ae40cd8c0e038c137855680071b1c27c8661202e18f400182c107e2033429987850a720df40ce83a1206203d60d693a2819b13e4330863d202e0b041f8805301ea065406690170c7a014c3308142832b342c6694143832a0d340a1419584de2ad20a1c257218d03360669017090203d400184f926e60b02082cecd0e3503d60668661202e18f4001826f08ee1c9c24084f90582463c07a85dd0ea20674293814b0b2503d60828592819b18f413782830d8e198480b863d09f20b041be854900060e8403787370e7a0fc40ca853d01e203ac2f38325231e459c0d8800b0fae0dec99286d3019a28e45438a3110fa1d72066c00b14722a1c1cf8a3080df1cc412c8109231d000e33082b300061e140ce8ff8800713e480b82c100060fc42eb84c5064a405c31e80530cc21b1c49a91c31ebe1c3c4b186b680070acc81684f9202e0b042eb863d0cc2174c14186c7089a11dc241848125c614cc29b8527103209a4188819d059a22541678787231e005483e82490006161c921400381ea07ac128809f00063cc475a8c0b1aee222c037400385be000c0a187d10f9a20cc3d2901d180630245b4843880072e5c6b78d51019a000a159c4f9202e185c16042838d8e1de484886db0a06405c38c871b0582186481641a78cc249920c9c1e703c603fc8a741658b22164c2a79356822f0cec4a8407397f617145d44015802a09f4029804506ca01148438b1b002b1b1c8d0804504aa405c00a8477090201cc16781652786149a03ac15902b62f12039c0151582011412a901720ca014c363819300964a543a887871f260a0c03981a722364ad200ac045202e095400a81651d9a0bec38e4015808a1b1c12a901720ca10240c988e300ea1b7408b87510e46018c45181df002a42845334117a02e014c36391c3230a422405a8201231901d638c871d0ea21e1c031807503c6045c10090808557394c5f78ed11932257476e4045808a1f84005804514f90a2e3d991250e3101163bf80450d8e43e489690171742109c1f78fe3006246846c186c7233a1dfc8fd82ad0e8221042ca90b902ed01163bf804b127a0112025c25505a63b3436f91cc808b0a2c005827d0096013c02280530036005c3bf82cf24fa43e48b086bf15c642e47c8837f224a015c155814d23f60ab41ba9271077203bc4e3866905662bfc25b8a3f077e0d1c229846d17790aae35f919f06f20af48038a1909b90a2e3bf9437055a47ea13ec25500160a2a07bd1970e5a2aa206ac5eb0d86129413e87fb27c61cac7d082aa81970dcc295401188861cf483140058c7a1b0480b8e0710b200440028dfc8023216480b83f10c7a4bc412a8e0700a61b043308e050022488c08a893504b500467c181d91f32378c2268dff060e1a0c37e84ed0dae1a8c41a8862800b13dc7028005176e0a946f182af1bde43b443187ef089a11646ff80eb09f23e4c25f805901ee14f2002c68108c2001435186ff0dfa37bc6ff82a1132a378c0658002800b1a0427b885d10a220a43d48435000a00446f182a505422edc06a8dee86b70e241a843558402080c6394353a46e0da44f486f8869727444cb839d134d027e04f8d7286930b1417b43479c2a11845dd4085810a214a186c1e7061a079219ec017273d0cb691384ac865348dc5cc4325816e442a191ccf3177e054c69f43218ea22a240f281fd1401034e5fd8e031cba3c3477880d300050c6e3a883e4862f37dc7158e330e0237d20c9c417032619d218ac3cf01c3))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac32b40cb8196077414240cb861e3fec87987510d8a032c83b8201079e0c5411d937f058a034c1dd430f88624bfc21782858d8a101c2a3922d22fa3f5c08d892500521b142038ffb21e60b240f986bb069212a4187873d050910c636284070a8e48b47fd90f320ee10bc8be83db0236095684982f904aa00a2217c7510c090d361648348858f00a41a682c68857051c01444278f0e3a12210d2d1086d0e1e3f08135009e0e1a20fc7530ad5106e30188ba88231c3c29d43fb851e00a49a382db081644da1a4c6b71f2e1aea030c6c5225a025c0308e47050e0d2488240e98fba03a403d435d99d608320cfc5470ad6478404e887b1522067c823908106ba137a136ce5704da1e2a1b5c1ed0d0607ba023c04706d501d6373807507f510367538ed1077e37f21b0c09101be17e42ce848a81a70e9c39d8d9f01a61bcc25a431ba11e0d8418d41038e7a4f32021c56d0086040a204c65b106231f42b34391a1fa0e42202c2031b85100e05b906a87f72e8c0b18d4487f30fec1fc404d884a10ac0268afc8803199c9e68547247e4adc2f98831035a491c1a6835087fb153c7c343fb85b604e42258ad50a8e469a1fcc3df02710fce0b88199820e06621f5c0fd13e6491a1d6c3ad25090fa60058a8487cb002c00143e18a9210cc56485e087bf151c83143dd86aa28020f6c1ed1a6d07be5e381ef1a8d014e029823c8783002c51e43b58016298a1d6c023264e0cf21d3c0b90de2034a022c77f00890dee005837a8207040c2b643a58b4a2152068c24d01a10e8e3308e9c871f17941ef42c38db20b0a167c781059d0d6e084835a86931b141a442e18cce0b82175c5f505d50cee077833a81ab197c6f5403581aa00d2032c02300c9061639e818486bb1b4468e40bf8d8a02fa096c66102590d5e3c28462852f1d4c37a41eb86ae0a5a082d10d00c71d448844045820a18f200ac1531b19000e001914514e5000e53c8003008a2152001c0151486000c53b806314ea07ac53d805d1459011653c859f06bd005653c837523fa29e2001c01514e619841ae8a7915c61afc3bf8045000618046204003a02e198435f87231a4612fc29e920f0005011653c8a2d002a290c539863d0cc20d745718a7b0d7e43ac35a80450da60e3c1bc890d239d0e3e6208a78802b005453c435da10e29e2031c06314f21bac3bb86330cce2e02161c7350efe173c35f8d5280c729cc80b8063082e0d7a031ca7906ba29dc3bf86d900c60b0a1aeca790d820e3c5218a7b14160c7c7258a2d07461b4c1ae43a38d82199c087873525e21a5c581811504b50e3e3c88a7884a7094c3f042bb8a8e0aea1c3c051207d0e16914875312990df639d892106e74d247a843678c9a0ca20dbc00b146d04362f38ffb0a8e0094116811b028e0434394836726010436012810d0e620cbc0db859301863f3a095c351025610ec2b4436fa3ae0bda167c7770f06036213ac06b1e89094e33092e2841b002c0e1c98f0386262c4c2910913121d3c3a89393257e4e84080910c838709d44c1820d131a0b3c4c38519131e261433f86a10b3e1cdc7f8898913022adc1b982530a760ab40e18ec4859f24f44c74275931e26141268988841b2614106898e845f4ca473341c3863e09ec4bc41af9f2a256433e419b977a05445cd413d80162952087d2a50ced02ce331867a811b2eb433086c70f0a002c059808d06fe216436e87130c7a19d41578d7d0c024ee430682750b4607645d38a4c811b02cc046810f0bca2d6c0d783b51af9043e3c28d410a521b746cd40b38cc21e1469180b309de3502059c78523ca02cc363808d2342002c49e86610d762164167819b10324ee40e1863d0cea4674029813d070a1f5c1b7822f021e0dea1b7c36f06f90e1630687b91f2a05247cd437d8fae0dec2d3903a86df0e941f141c38f0a21020cdc7852749023633092650cc238e40e187850cc2066c301808d0a9e0dba0cdc7850cc2066c49a804a8387198431e80b324ca070c766819a820b1afc08292f085874aac8f24099858602621bbcfd50c8d0dce2cf934c86df17942ed86c7232224a20c9c7dd03250db620793a28093012407f81d302690bee62d82fa86cb1cd49088eb70e8e48d402990d886c308046e1435f8016297a0f6c1ed17650d761ce8eea8633015c18c8fc081a723c406942fd85061d6c17e434b96a64bdc73042fd85fa3b6a1a3c75b1bf10cee320926e86030b7418086ff01110c461f888171f490c1e42082af1c710bee7d2858a820704e409a81030ac90bce2cd813885bf170c16042d3816a02dc1a68c62859b1ddc7c4405d873a0172159c3c10f321c1a155ce9b274636520c3c187048d0a1e3a8874f0122435c4c8428586d23e9c69740998da2147c04c90788507002c5404059897e3e4c02c853b1cb6109494291ef0ffd09f61f0846884eb1e143298fc514cd09ce395872d021909a62b08af8810b021404f42538b3e44240688fe70e9e1d442078677135627ca10ec00b14c108460058a4e83f30a8c31e41eb948629dc18f8a0a8383291c4c5821f14e906b600c933e832b002c53e40ed81da06542308459177d065670f84731779050e80b827c81eb1e1c8e640d38e763082068c5470b3e1cdc772880d081e4e6c83140cd8016294a064c0210415018e42c86610d8e1dfc70d901700621c6c27c84bf1f26) (ReplayFast.packedGroup 6 0x1b14019808b0e76002c2a3812f023e0124014900305920bda03cc03d0d8a05b4019808b0e76151c177931f00f2047c0149003056a0a1203ccffb0bea476c39d800b011d01c601e8ffb23b617d4362816d0066022c39d800b0a8e01c403c82ef263e032c014811f011f3c6c7a090bb151a326c1be877480f31b1401e8ffb0066022c0058547011e01e421b408f825e047c024825480f301c401e85f50066022c39d800b005a0184096922b1eb604241a880e305924302038c03d1ff617d4362816d0066022c39d85470322323c04e825904ee444c014856103ca04240cf8cfa807b00cc04586c500f200f437592b7228607cc014810902024c7c34a8fa516be00f495b8079005a3d8c019808b00e2023c33386eb03e600a40cc8109263e1a5400586c52286040404a873b1f4a10042ba8c9b05a6476c123837b09920be44ac8ceb0385025601485a101a606aa01ec03301161cec2a381b9007a025405080bf025100f6019808f00e200f47b191db005a0dec5c280a2811f00cc038803d1ec6476c39d800b005a151c04780a7037202fc07080f91eb603941a840f98cc2028a072c6c5005a3d6c0ec810703664a32070c5470e76023c01980a7037202fc03c808b005a168405083eb01c102fe12c866f017d0386045800b06a210ac1708cfa8143168403c803301161b1439d802d0a8e2acc870869d05ae0282053c08f00f201c4019808b1ec61b148ed873b005a1bac75691430cce07cc17180290332491c05385a101a74d1c1888118814f0dec12380a6811f01e40198071007a022c7b186c523b61cec016808f1eb6034c3758ead03e60b8c1728029035603a40cc8109248e0dec1238ceb038a25d2069c02d23b63d8c019808b00e200f40478f5b00f21b1439d800b0a8e06e404a837b048e4cec5af82d706920d441718107014f03a41ae4095805a476c7b18033011601c401e808f1eb601e4362873b0016151c2d08b8b014a0b5c1f58350811f1984333866f187a06ac1bd8247008e381203ccf630066002c00c801706a2151c67d866114f901c636280d3066e01c404788f280e300cc04583a7005a1b143be8ae70c1e12b4864844b0016034c19b91db0e7601e403882f5275a0fb4918922b0929022e005837280f301e436280d30efa183c57380cb074e00cc8ed873b005a12b401490c90896025442c812b011502568ed800b0a8e143c3b4810706f9022e36290c9066e002c42c92312456022c4d780e901ca1252045c3370d8a3f5c173808b012a05f41e58272812b1df4279408b85620c6a03cc00b0d8a034c3be860f074e00cc8ed873b005a32ec3908da50ee214ec37986eb22f20f8c070823b080a402c35782f91eb6247c13c9349246248ac59a40338d8a00cc3be816d04cd00ce16588e71ec61b148ed873b005a151c01985f30c1e09b404a824f04b239147ec80a7268e05cc3b3810d270500ce16586c500f244b4019919707261cb4791403380f21844065802d23b6277c29d8f6311ce008461e8ffb06f6002c16a81a101161cb41ad81ff155209c41f88fa5012200ca045c0790a8e0bb467d40798596239c7b186c523b600b408e808b0b420dec07c80790a7608941058f510b9a345405381b5246230f4942940a84171cec2a382590e5a0d3c7ef93791552463c2b587510415089604585a1005a239c07c810d05961b1439d919701ee0e4c7d28225270504361658bcd232e0e4c1a783af029903e62d083e70461022e39d8547023a096404585e7263e327489d408b859600b42a3808b0ea2159c2b2940d01f2399c39683f11551022e16586c50e7614bc1058343075e221404582fb01ed028608680a0858343fc016924d1d1906ce30e81b284e714ec079412b8b4200941d681aa814316842a38029025621d485740718a761b2c19c8b6b0e0500b60168071082e002c05093d30ea2428453e41eda0d20be20eec3b3068d0286050807101b3105c0ca40a1801601c420c8407082e00b42ce90f30a8e12ec39b893d21421d3c3a8877722fa418c23b847901b2008c0d6826b23ae0bdc05081d3058e070c0ee9117076629140018f27145e0e7451941dd876621c404f40d9805a01c420384190016167425d893d21421d448be87370a8e418c3a5847908821ddc3a7916521e6444c014832b048e446407f924715a6077484a86ad0d66195c15180d904190776123861f01820a7c37c81c301b30ecc03a809f10ce03644f1821706d5045e34181ec80e31f9c3a890a112760652016c02d066a01c49f590f30b6e032c8ef81ab215a10f43f3875324aa3fec08b86b1212634bc4158360822f01c401693110fcd032e0138284805b01c42db859d21e6151c016828515ed00b603892550b3a43cc21e93eb23be00b485640718a8e48b47fd859d21e6105c20380cb03ba17b42f38563050a10ac03881171382080c30f800b10aa29f208bc59d11f501c62a3859d1af601c40ee85e70d8a101c8798fbd0f1a4c241a48fa508823d6c16286f90d6901c6879840703ba179c14285630a8e48b42ce8029028e23ec2038547245a43cc0ee85e7050a00a40a380710ac617b43a880cb0d8a3fec2ce89c1193e0b0418782cb007a09cc35a93671f362484a1b81171fdd09ce7de832f04e50c3e36290e7068603846da8fbc850b1b14337834c83bb1b142038547245a3fec87991670592)) (q (ReplayFast.packedGroup 6 0x1e3c920402f85961b145b380f727ce1ae2010c14f0042099412f86bf067e1e1ca1b80f526ee0d5c29c86df00f61e8c15b4021829e00848fe825f0d7e0cfc3c3943726ee0a5c7ca802f0086299a017c0eb1f2a121c60d8d1924e100863c392c32316089c19f881901e9007e8ac88b680370fbc7334013805a151c2fa8ffb0026007c8f0843703ca027400d873d00423c6c85d859500e20fbc2104021804205e400985f5003e0784113802d00361cf40f2809d1ff6151c21b91e10066108494283e1267205349c1904d16050086016811100361cf400985f5003e0794048809d03c2151c21b82ef1ff614941ec87bb225a48ac17483928037004c2fa801f03ca02740168ffb0a8e203417784370092478400d86c5025a0764010837b00e23d0485c94288043007c01685f500261b1405d8ffb03c20f6c1ec89cb005a007c00985f503ca02740f080bb07b21b142a3843705de04b417386bb02f22b2200fc01b0a8e004c1778ffb0bea00cc016811f004200bc00f86c50176249401f805f00760f640f1806d04d60b9c65c86ba80db004c2fa802d00663fec00d854705de008401787fd003e047c492803f00be25340a08077046d017e019802f003e00b47fd8013003604c42fa854705de00843fe811f124a00fc39e805f265200040a0403b805a3fec009801b0bea151c1778021005e1ff401d86c5023e24940ec806d006600bc00f802d1ff6004c00d85f50a8e0bbc0108179007d01b6583849724da4dc202fc5470e7a4adc05f8350807f0dec10683b30eb63b5c5f7803f02c6059c0ee401f8a8e00bc3fe811f00260bbc7fd85f5006600b402f894d058e151c3fe85f51ff60bbc010811f081e0fbc90d872902d20e442c984fd003d017e16383ef24361ca402f403b8a8e00bc3fe802d0bea3fec00982ef004204c408f801b0066109ca03837b14aa00ec163801d07de486c4bd8729217212e201dc3b30eb63b5c5f784751db500be098802f003600b43f08a7c805f00bc2cd811f0036151c00982ef0bea00cc05d89250596086c3c58393070a43f2017c033005e00ec1d9403da0de112a017c02f0077109c00985f5129a15842cd802d1ff6151c17780210262047c00d86c5124a00f429d8675160e00ec03684950afa15ec2ba906f24320a14014403b805a17d42cd85610026253421386c5007a3fec2a382ef00422dd401d406d8a8e1cf49a9835104ae4e2a01ec09d0466226a01dc59b005a26fa017c5610b3600b42fa8ffb0026151c1778021003600cc1bd80bb0f161f84583875b1d9e2fbc2368eda80433f3403d80df03c5006e7728ffb0bea44342a387370b3e418c1f7811f2002004c177802d00520b1c80191d71cca08bc06a80d080273fec2fa85471eaa004c097811f03a6006c2cf87371dca16441f782c10052400c3a7836e803f01b4108401b8036004c09881cd03a6047c09785f5006600b436280bb124a007c3c5802107ae07b417a82f926fe247c4f383fb058a0a8c1588b070a7603cc8e091050376030c6a48cf107ee125200fc013023e04bc49286c5003604c40e68ffb1eaa00cc2cd92551afe007c16582c906a200a41fd838f229a33c200fcffb1eaa166c00981cd1afe07d408f812f124a17d405d86c503a600b42a390930d76372c9568cb90b1a4f9c00f860d08350086009811f025e24942fa80bb0d8a006c0e98ffb1eaa00cc2a3878b0042424c35d82f71b960c9c0898a150e7a09640c24021806617d405d801b0f16004c0e690551265006e19a8013023e109c365813103a604bc7fd802d03da0bd417c801b0f0a1dfc1c3837b0042463c01483f705960a3c2558b07037602d485c92d311f1008600981310d96074c097811f03da00a417a84271206006c3bf802d1ff60dec01982cb058a0dfc9a4829f240202d40dd822905f9006e2fa80ba802700f40f88547086e00841fa83ef081e3e2c00d802d007a04448f08ffb1eaa00cc0178013005a47840108f8b0bea3fec2a3880d086e006c02483ef081e00f48868f55037a30f4108803b046a073c19882f100ef3e0c65e403b8a7601dc1de80ed0cd20a647268c311b1a00ec1e440499f6e01ec06f81e68027151c21b802107ea0fbc2078f8b003600b401e8111101a165c2fa910d23c23fec7aa80330092004c4ac92cb132101267fd8f55005f1cf49c1820926a648ac0d4904d1ba1004e29d83bd037a30f410880770a760b646188d8d005e054c1e489c5139e275c14a8012804300b401e8547086e17d488691e11ff60124198802108521f8413d853b0d9e3d5472180e9039e0b64106806187520c8a010c02100c1012601e8331007a21ec0168547101a323c498809d0da207b40148109241643fc1ec82c5256e1f5a010c03d0bea151c0d280210da2323c04e887b15220f6c0f6402180420122038c5f5221a4784019802d04461f843c5403d8bea44347fd837b0a8e10dc8f08033005a1b1405d878b04a600f4024801b07e20fbc55f8411160e2e9c074895901be0c82024c547086e17d40168429084201847228bd6807b00cc2fa910d23c202ec3c582530d8a3fec1bd8547101a00b4136809d10f60c3419092b903fa411c9bf83b91ffa47a43ad8b07256e14040914033805a476c3628033011600f42fa8ffb02da01c403c8f5500920c34030809d05ca04b475682310691012603c803d1ff6) (q (ReplayFast.packedGroup 6 0x3c00c890711da0e745ab4019812a001c004800f076601fc041807d0102006446688fd07320e046e28ca910220754401917312da1dfc8f589608033001c004800f0766020c1cd8b56801f01fc04188ff123a2444477839f20a2204c40a884b110217243af93cf121d002603f80090bf6003c00c88ff11de414482d92888033002c00780090bf601fc040838311a1003e04a800f000e00240898957120e233448e807f00fa02041d988fd07320e0462e88110d56200c8b9896d0efe076c6ce821f116a01fc1bc8db8801f001c004811300fe0204007891d120e0ecc47e83991b59003e00380090226003c47f807f01020ecc477839f1b59003e0038009022601fc040800f076623b41ce8dac801f01fc040839b076636b2004c081001e0024003801901760ecc74b40198102003c0048007003223fc1d988ed073a3a5a00cc0810012003c0038019076623bc1cf8e9680330024040807f070500260078009003200fc004804103aa074c00781cf000e025404083b31bda33fc02280551eaa35640a8820c80ab02042d683711d2a1e3c31291bd012501161d980811d150106004800f0032001c03e8081007e0ecc640403f807e0e741cf88fe807f23bc1cd88ec8033001c03e8081007e00641d980bf190100fe00381d503a644344a14019920e247403e808119160edc0538c80801f001c0048c4d012a1ac412d86ab0d6600640078d61012600fc0e789eb008216a479380a315a20c5c06e86291ef1010691181c90a0239ca01fc0070d621aac00c800f1ac20024626807d195e333c66180a30dfa3332007c0190d661aac04a86b10012003c020807d199e001c6268caf012a028c02a8c950dfe333200cc6b3012a1ac412d8009003200fc022805f012a001c04981a301b6279403b934500d6072436a896080d71cd434b405f82f61acc358805f111a3ff45bc405f82f61acc9ce87370719011635580950d6201063bf871b09f24a9c0138e80807f1aac3588d61007e006435980950012010495383d304c205ec5bc4041812a001c0498c4d00fa0104022862700be05ec03587010dfa325a035c07d01461cdc2d68c6f25724cda02fc07d034607f403b870118d5011603e80410c46324c65687010145010603e8c9119561d64051891d063e233201fc0190d661aac04a86b10012001c0ea81cf001e35843aa809313d6017c01f85ad06f2073c0e9929b031a01044468204807f073c0e9825b008a00fc03540458c4633cc6f8804502aa3d543e7406b9c4e3d5c38080770146068c8c48e0c80bf1aac35986b11ac227ac12d86250c4e017c2d68f5707663404792405f8c4a00fc7ab8045043e037448b40459122226418f88ae807f16a43a187dd0579006635986ab012a1ac4004800700d600640ea81cf001e35843aa89eb007e189c3128f750e863c1201fc31700ee028c0d191891c2500660048737012a001c03586b30d6201f400c8cc70c46189c6658c770b5a07f495c817b07190066004873700fa0254003806b00321acc35586b109f200fc63b81d122be07f48de92b9273a05ec5cc888d040a338201fc4f90d661ac403e8625199616a401f85430a76279405b888d186500fe03e82c30392140401f8cd080331ac412d8c7f039e003c6f486271cf5002604586b100fe00245a5400f8d6606fc007877f033a494a004c08b0d56025412d807f00fa011400492a7061203c400c834505860724036800f898646e2004c009001e06fa004c009015e02b403f807d18aa31a46338c5921da1a0c149404580fe2d2404586b30d56025400380a900be024c022894a80bf017c38c903900ed02a63a8877f0126017c2e5807680bf189c28b80a900be247448585ff111a243a054c8c3119a22342ff88c680bf01f4040805e812701fc03e80811222255c0db88c912a646bc8b691728117020403f8b4280d701fc040891112ae22fc0db4007812a01fc04080071fa602a40358c731ac61ab43588db321c61f646cb8c5700fe020435286db037e27ac6d88dab0c4e2444464831f12a501ae06588270152025400380bd18ae3f4c3bb84cd1b4a01ac04580930959032e003809501521dac05e8fd30eee002c30a878f1f120d0a05ecfd30e6601fc03e825b0d661ac4413820f1a6641042e9809318aa31a42c08be710ca3182054c0071fa61ddc39980a90bae08247fe8f89065902a663988f5040e0ec2003c7770016025406580d101a60254005807f010602046d78313000e1e3c9794007810601fc0408daf012a034c2a2826304c2008c12d8da90eee032c0de80a9000e1dac35386eb1bae076c6d18dbd01aa375440380bd06f2412a06ac1c900fe020c42b8dcd0d0a3762069c09501961ddc399800b00fe020c040882701a636bc6e286a70d5e2e540ed89eb1b4636dc1df88d281a702540658777001603460ea878f0ea9032e399808300fa02046428c45019631cc413810b0d4e1abc63240cb80fa020c0408c851206311205fc7590177247448380a7873223f2051c0a3122d00ce3bb8032814725b41cd890481430bdc17a830d22c60d6412040958016451446f408fa32e0b2c1a78393075e09d203cc00b11a501de03f80830102245c4b6890512923fac8d74071924a2aa2036cc5518d21a0c633405fa2e620043f94043978600ea01fc07d0d061a1466086b1190500ee00588e88067) (ReplayFast.packedGroup 6 0x3ac05c85b30076476c0e583ba807701cc20b803b01e2107403e8ef7015502e6137850a807701cc1bd803a815702e40c040a980fa065420e84170032197c29f84fb015501ce039807d801601f42118a7c80fb036405480bb00321cf4005922b003201f482240bb80321cf42a380bb081e197c76540bb8a8e065c00c9285085240a4110918716061b8c372870f0e164eec85c80bd01ee4a3405d814c817b037c3aa40a9883a0652035c20d048e0dec3e4856100d500ee2cd803a80e7042c0ca4019803201cc1f24019815201cc05e8123032a10740859145032a1f848908f99032a1b1c72587e100160a0c52480190f0e0cfc59e9271025e1a1498980eb1661048e05480d8817b02a406c80a90016065420e807302161f8485c83bd064a02f4890914513c2006410c8b388217105ca0c40a99f32167c88081050e6e0f7a007c00f03de36440ab8c3680e701cc20b909f032901ce49e8283032a023404183e880773e54045820d00762fe40978eef09f60fbc7e791e1133e151c09387c90b0a03f4195900304ba3dc201dcf95011608342f680f902462fcc27d83ef1f9e47842a381270f92161407e803b01522fd47aa8072811708340458f9517fa042c7848239024f1904328879482173e545fe816d024d022e781813717fa042c04541379e06083424c80e70b363c2432a813702c21614779417182823c0a0b6c561041a0574686416989f2049202ec44f00b9058e22c805c82c3115c02e414388aa01720a0c45b00b904f6233805c826311cc02e412f88c20172096c46b00b904ae237805c8247117402e411d88ca017208cc45300b90456236805c821b146402e410b88e2017207cc47500b903de2e1861e81eb170c0dd403f8bba00fa079c5e3007d03b6252803e81cb06c401f40e3835200fa070c555007d037e2f3803e80d3153c01f405f80d2017a026c4f5009903561d283dc806f00dc180402180160082069c2210309034600c8b3e819b03ac0d740cb89120f4402e40bf8a26017205ec08d01de149c3f082488177151c2d08c18815f185401f40ad8ff200fa04cc1a1034a0274368920b03da0262054c5db007d029e1d0803e8047008c93f40a38b42448a04dc6610e61025611582690cc2491a049c17f229d02465d585c5181d023e49f848b00b9022e2cd8f08810f051c2c4828880fb09bc13d82810d8219841bf83ab07fe0452036ce45047901063608c89262500d602e80350a7643640ba403f80da01f40058041010e00fc42a859f14b9021e02091010082070c49e808700ba0104001859914d60014536851914560e740c1408794d601041268a5c81071a8402e40818b32017203fc751032501f60058a4080db002c5e18a6e80bb017449e813c80bb04f402e87910782002c03e8a5707ca01b403f820d043e0174333839d0786206c43c89450da6207c405828c80ff017475d813c80bb01740058a5080bb01748a2821080db002c513405d827a084400280cd00da01fc18f807d0016289c02e8a5680ff002c503406d80da0f0203ec07d1ec604f203ec00b149901b65e1813c80ab0154001404d83f601b2025c2cb0d8a013417b937f066609e4025404d8122025c025c08f034a068413a4015802a30c201ac65f1272436433a40319c2e0132002c005210e00c200fcb69003d0016002877f23f60ab443940058efe1b1c3918d83000a121c0758d85035d00160028d830d8e1dfc725871b11120ae414086c70efe1c8c23d8e4b0e36451403e90eb09fe012c357803480fb1ac40fb40059b061b1c3bf871b179201f41ba807f0102020c36d8004810701fc363877f0e4612fc80b40058efe02343639271241e0012040c6c70efe1c8c24081a680ff1b1c3bf8bc9202e360c363877f0e4612047259145011a01f4330863d17424a543a08b65004a3a6c14e90b902ee4a3203ec77f057a0c6415f405f9a56058c02f4079801628fa000c675000219da03bc6c70cee023415781c7060d014e12c805305a215a2003c0070f6901b6003879280d733ac0c4820c80bf058467c405594962962022d1f70e9e3ada021c207041231ca020c00b14dd00fe0058a7080770fdc23b84bf0076014400d87db000218f201ac035028500ee25f92ce806b0fbc7e78b648067041c0b8401f97b6308c3438c3a8033296c4f080871419003e0f7815902c62e92004c3590272158c33885610012013c09a80ff05b6491c1588673083a1cf41bd83cd16ea09ec7af800f000a4a52007c417083a2a1452a853b04fa03740018599038500260048673001d00261ac81390bda06b40278f8500121592007c359027217b490e837a80130d641794007808601e404a800700162302003c00900fa0204005800f000e45cc40287e322b2000a003c007001600ec92f88e4800f002c00c81c3001e002c004803b000e08543c7800311ca007c3bf87e50fc6233c42d8823240e40ac475831d10aa1c8c2cb917e8033003c004807d010245cc40288030fc620848ac92591149003e49e803a8013001c00588b6800f00ec021893d000e1ddc005878f225a236a003c00b000601e4003800b11ba233c475839d00fe020c2e488472505001e0058033000e025401a8079001e0d7c00488c0801f06a4209854901360bbc31891b28013020c03e80810f1e4c344729173100a20fc8ad88d6800f002400380830766)))) (q (q (ReplayFast.packedGroup 6 0x2400a80a51ff646a413d92050002004400791e105b214ec00580d0802b151c0048019001e0054158801f00020dec3ee891f002246a48f0801d0035007e20f867c803b04443ee82d90a76108c2ae804901a1006e007800100320dec00a87dd123e044400491e12352004416c853b0a8e20340684015801e000400c837b0222083400491e12352004416c853b002a46948cd8423081e1d4c725801b150a000c0408f73185a020c0a9802905063624083939280372e1c69380f91a510056007800923c246a4008853b00020b645a0801d000200641bd800f001247848d4801105b2083429d801b00c215d41ea8111002a0a0c9c980b90f76007c2fa87f720da108c08480d2803f36ec068401d80020064007800923c246a400882d90a76007400a8283272607e431f4015801e00248f091a9002214ec00082d9041a006c00a801906f6044405e401b80320004007800923c246a400882d90a76151c2bf85790afa006c00ecb871a5204bc68d401b9eaa029c1bd83bd041a006c7bb8ddb18623d842e2889f02863dbc7158f4b05be0f647ea855d249a41b200dc0a7003604640978c11175e103c01181250baa1414020801f0505006e60e815d1c3e00cc04d4019801e000400491e12352004416c853b16a9004680b86c7001e00043f080092352478400885a1041a006c00e8019019a0ddc334401d8fc24a3c00e800b017d006e00d80110b4215fc0a681070ab218f200dc0110b42108c36392bf001246a48f0800f0002151c00d857f029621d40148e3904ae1cc200dc0b5093242e43f0928f00d5004621186c7257e065c00491a923c2003c000919b0ea2037c008801b0ce201dc010873d0dc600b407b8203253900b6007800923c21b1c95f919b0ea2037c00d85470b1e021c2c540218012466c3a8800f2352478436392bf0846037c0008011003619c403b87e1051600840c5818f0b260cec10186430e450086007800923c21b1c95f842323361d4406f80012352004400d81470d8e4afc9d1401b8d8e065c8228e39051619941168883179e3f1c0a480f680231f8400d801110e5006e1bd802c80231d443388077041a037c36392bf032e4c9494784ff217200641e3816901ee017c3348f550175002600780010c7a0044106801b0fc2023480b856100120084016c247008e3814700803b0256007200dc3a3202e006c08f836d0c79006e0008011041a18f400785471fbe006c2078561001219cc016803b009e004c09581631dde338ca19404f81fa3e34122401b8c7a451483980110002003c92a853b05b20074088801a805b0024045853b05b23c0a008c0110146103c08d93a30c7900761bd8247008e37fa00dc91f01a1004e6b28eff02b605645fb8fcd1bfd004600785470ea617d42b1855f0022436c05987250cca197c09492f507f1004600880fd0ac61d4c02793988023157c2b18753001e220c33a400f9ed20654000c10500021cdc2cf800f00220f7c00e801b10aa004a00ec0631b8d004e2a3859f0be620c400e900d0e6e00441ef800b200a003c00084bb005a163c38b90c3026a030405a80c30026444c1a2807b219601b4285402d8b3e007401685470be620c4806873700220f7c802800f0002141c56a87450e9e014c0099113236201b414d91d72446090c87a8113159203b40f18059840603da029c59f003a00b42f98011001e151c418900d0016000425d840900a6083c8d940539ebe21c412389131c1a384402c812b1c1500b639b85b08047309c2e28c2e80231cdc054400f8e6e16fc843802d0016000439b859f0a8e42841ef80110e9e1d443bb844100a61f9c4188479001e047c15d91d704ba0ae47d38dca801f167c25d800b0e6e0f7c85087510fce4d3423c854710620004016805308821ddc008893d21e6421c0118135135639540d682470e5a03fc04283d3054e47cc7d384b903861ddc03a800f013e0b3c43389e3042e045a042c24705723e0c7e18d6d0109000608280012202093439b859f0a8e04cc09083df0fb607ac39840018002440412687370b3e151c08283f907be1ff4865840f0186430c9624001a2021cdc2cf91e70cbe040c3a78001020902fe52d80bf0005036e3a8831f0fe6036c41185fb0c5d036e3b687710da60e5c159408f8b0215bc04740d98a0a0492063c0ad007e038416340bd81062a1205dcc3918562ec2058c0b11c3e38ac0978bbe816302c40a08163178902c65de81311c4902ae0988163033501f66508ea905ba38fa039cd6502a237fa011d33b0209006600c803b0e6a16c401180050215008e011803b00b201cc2a380190e6a02ac2d884772052167c73f900100260baca0b80530a15008e01d80590032008c8d88104804700ec02c80730a8e006439a85b10d3609743c88e7f21ba01f4011873080fb101c205853a804717d401491130212491c2da83670046133c0ef405980b2006401d848108ee01f48044085810a070a03ecfb910aa1cd48b285b121e64e7406d84fd018e04140b280fd02d6404202cc03b0b3e02c427e80730076006439a85b110aa42ac3a289e50a7601643a880f70816425c2a3810500fa04fa058c03b00321cd42d8859f269a151c73f81051f36279405840ab9f2a02a62dc90e880fb0394181407380760144082403b80e6267c0ca841d00fa006420b8ef72656103c03980a901e2) (ReplayFast.packedGroup 6 0x2b401f80290e5e145200bc07f0116021c07880a900e6003c04f801b005a0074018828712a21d4403a82030f76079404b8039002a10b4065874f0136309435a91c90d260ae400b87dc802b01fc045808700e6003c04b800b004e009400a8a17005e4ca200ac02d00fe022c0438073001e1d44065843f20de0fdc00a8019018d00c600287bb001601fc04580870ea2026c04f82b104f209ac2498425019600c4060802507ee01c2018c42500aa01da00ec7bb010e01cc3a8807f013a226c4ce83f1003a03b40f28191006207f404c817b0cce01ba00ec00b00a20072016c00500fe022c0438073015203c400787510e9e026c07080e501de43cc04e895103ca002c621802d05f23994153801d082a266c89b401d80fe007409d402d80fe279c00ec667248d003e000807f0116021c04f800f009202a400b801b810e01cc3a880b2802f110c02c400f800a01fc04580870136003c02f80e0801f001403f808b00be003c00ac08700e61f747e680d0801f026c005800f14ca001404d807f0116021c02f80f1017e002c9ad8005013e01fc0458087009a3dcc61680dd022a04bc7a38f5d0cce0fbc04287c107e6016a007c07f0116021c007810d06bd003e04d8a64801b006c00e40078086039c998400581f60004006800f01fa03e4067874f0cbe19d4022810f0ea201fc00a800501ae002c04a80350556491c7f68003021a001c4f280a70065003e06b800f0002003404a801701f200540028aa501ae165c005839d0006037c05e8066802f00b40058a82801f010407c802d000a005406b800b000202040068095003e01b4029874f0ea23a6c1558017010602dc03d80631f063f0c15080571fb203140788403007a003c2064063805a0af4066806308960d2a03dc02d0fba01ec152934b06d20d2a05bc0f9010201b43a7800d0002007c06b80950cfa3dc4185829f016e1262041c0f904f603a4185404181ae0204006809500da1d3c07e80f9005a001436a80831e1e0da48a286610082030c90040fd81f2001407b405387ca14ec029800681f7000403c40f98002087207bc00b0002299202cc0810b22164c02c8068817b000c0868a7e8167059c05e404d81660132011c01900d1007e1378022803b03dc00f801c81ef30447a5812f1e7102e6073842480ef01dc07b80b91e2503de03b80b91e4a04b46024085845601440428e2d0cbe491c6e74009874a0022010c021030d001600280088087010c0044045808a0022050c021014103c601092b881db0084186402f804200ba06ac02101aa0022075c3650011039e166800881cb008485940e180420ca206fc0210381035e9a6800881a70d5400440d180420c82067d1f700110336010823e8193008484040c380421112060c021229102fe0108fa8817b008478d40bb8042368205cc02104a102d66d380088167008490740a9804248da053c0211e8102966b18008814731cc004409f90aa002204dd0ab001102562d68008812316a4004408d8b4a0022045c745001102263bb8008810f1e0400440858e7e0022040c737001101fe39a800880fb1ccc0044079804201e203bc021076501d6010824a80e70084123406d8e8e0022035c74300110196850800880c7008406b405f86f2002202ec00b00650046010801080b73c947608e771a4e30b43d38d88809b00848534037804201e41ce8a28806700cc4ee40078012184c003401590860022003c00b000e070a009c2691892040467140078012001c00a8ad7001600040a78c430e6e00340098bf71e06045404a8ee2802b002400680011086005477f802b81020d7a00ac00717ee00342be8014801b441c00440078012002c003800d00e63424015814f000216a409c807f23f5003601080090056002c0038dff029e003439b85a50b52000c3ee8217043e276c54487468057002c0038dff029e3bfc0ac815f1aca3424006c0fd0002453a003c009108600240a78007220e1f72003c009029e039c003802b220e01ea003c009004232840b78d6500b6053c50082011daa080c780923701ce4ae44a88dbf03d2091c0de80d5009a2d4c15282a91e0638fc75480cf00fa1fac01b82ff001a02243d58f051d1e1bec00383530d261ac4278404d804200240b78d65009a3bfc0aa8d09220e004a026c02102de35940a78a0104023b541b18305246e039c95c89511b7e03ec1018f0103d2017471f82af12b2033c23f804d1dd901761b187f10521014e0868b0c8067002c51480330092013e0058984809344040044033843a00ec010800900f20854019839d240e345c40d83b510f2251449e86d306be4164040810d030500ce023802100120d7c03c8215001600cc3bb885521a2165c086814500ce0c7c1cb83991412032451a4047927a002201dc009043a00140058a648067002c534402d9fca0022011ce3b00c900865e18008803f045408c8c1c8037006c098811d02c6303200dc01b182e0174611401d9ec2050c61840198032007400f8021022a008c5d740219e8617146e4401f82620474048401d803a04c408e8c14803b30bc08a8f48803302ec5f0813d0031006e09e81411e7d00560078ef302623bb2008c1cd048d003e007812f02c62fda007c17117f900260058a67000300040ca800f001200542d08ab3014a1d4c21180110cee08b443a40199bb63ddc2e28f6e8023)) (q (ReplayFast.packedGroup 4 0x2c03e80e7084a40548118395014e0ae413d80010012002c03e807906be299402a80db1411001e0038043011201f405780e30175001e0008043000a022403e852f001a001c07a842505be21b402586c121d619848ce838c801b000403e833d0cc23fb2002c0090112001429d8f89002100160008005001a005c3ee80d5001600448a388c48023000402e40058022027c00687dd01aa001433080f8800b010c03e8731000a42bc7f6856f00d20ff400380f5014602940f3838b01b21d4c35d40118002002c00680170e5a19e453040058002002c03e92470009003604f8089001a15c42ba868910ae006c00c80110a01006600c80f28037028c044807d0712010c05d401580360054030401b81620ea40558668800b024c002401785620012006c48d0019005600a816302622e0a00acb8d02823482007c00b001e000453040118d2a15d405a400f800a003c0358065001e0234002800f0042001403580010d823e24075400f800a017c000800f0f76002c016807f0116021c039809f009a1d443a7801d002a075c0088c4326c2005c621852d00fe199c5b392471d4a0d449b28731011e008a00bc0050016310c03f8667248e279c1e280a0802b01fc045800f010e00b400e8073015203c43a88031050e01d44a8820303ca025c00a8017024a) (q (ReplayFast.packedGroup 3 0x43f9881b145221e401b8ce72506001a002c001000a29a2004c0f701f6011c00080030056043410f918310b620943f98a08800f17ec034809100ca1d44040827f007d001604480650092000402e8001000a027c044800700122e7c05c800d1d7a000405c8089249a002c811901a801b000404f800d0af215d4002800700122e7c05c800b0ea617dc31c90232576005c00a8984801b0004002800700122e7c03e80b9003e003c044800d0bee3f8c89390d906824a32007c5510aa600a2006c07d000a001c04f8009014a002c0f0800115f2310c00987b3171d002600080050112003c00480d3019203541098007013e) (ReplayFast.packedGroup 1 0x2000c37d803a80070124000804f0002002c001914514c1000e00580f700120014023800301f6000410f814f1412)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32384 : (runProg 6 (evenMask 217) (s32384,get4 s32384 0) p32384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h107 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32384 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z739 71),Z5041,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,Z6848,Z1706,Z1706⟩,⟨(R Z2423 u43 43),(R Z7449 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z5410 u26 26) u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1855,Z6973,Z1855,Z1855⟩,⟨Z2619,Z7631,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z421 65),Z4374,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),(R (R Z5670 u42 42) u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z7121,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,(R Z7760 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z587,(R Z4786 u26 26),Z587,Z587⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6740,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u107 Z2226 107),Z7273,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3302 126),(R Z7852 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3617,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z779,(R (R Z5275 u42 42) u60 60),Z779,Z779⟩,⟨Z1757,Z6866,Z1757,Z1757⟩,⟨Z2454,Z7470,Z2454,Z2454⟩⟩,⟨⟨(R Z295 u69 69),Z4018,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z997 84),(R (R Z5452 u60 60) u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,(R Z6996 u28 28),Z1902,Z1902⟩,⟨Z2672,(R Z7680 u116 116),Z2672,Z2672⟩⟩,⟨⟨Z476,Z4482,Z476,Z476⟩,⟨(R Z1203 u20 20),(R (R Z5826 u50 50) u60 60),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2058,(R Z7156 u116 116),Z2058,Z2058⟩,⟨(R Z2929 u116 116),(R Z7780 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z628,(R Z4824 u60 60),Z628,Z628⟩,⟨Z1578,Z6761,Z1578,Z1578⟩,⟨(R u107 Z2272 107),Z7300,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3679,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z804,(R Z5344 u26 26),Z804,Z804⟩,⟨(R u107 Z1796 107),Z6894,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2489,(R Z7537 u116 116),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z330 71),(R Z4191 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1044,Z5516,Z1044,Z1044⟩,⟨Z1952,Z7021,Z1952,Z1952⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7723,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z514,(R (R Z4582 u42 42) u60 60),Z514,Z514⟩,⟨(R u84 Z1227 84),(R u58 Z6149 58),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2080,Z7198,Z2080,Z2080⟩,⟨Z3107,Z7802,Z3107,Z3107⟩⟩,⟨⟨Z654,(R Z4853 u50 50),Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6789,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2294,(R Z7358 u28 28),Z2294,Z2294⟩,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3800,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z854 65),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,Z6925,Z1828,Z1828⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7596 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4294 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5616 u42 42),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1975,(R Z7058 u28 28),Z1975,Z1975⟩,⟨Z2856,(R Z7742 u28 28),Z2856,Z2856⟩⟩,⟨⟨Z561,(R Z4691 u50 50),Z561,Z561⟩,⟨(R (R Z1340 u94 94) u122 122),Z6714,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2177,(R Z7249 u28 28),Z2177,Z2177⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7825 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4950 u26 26) u60 60),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1655 u94 94),Z6822,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2346 u125 125),Z7407,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),(R (R Z5198 u26 26) u42 42),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,(R Z6854 u116 116),Z1741,Z1741⟩,⟨(R u107 Z2432 107),Z7454,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z268,Z3947,Z268,Z268⟩,⟨Z910,(R Z5419 u91 91),Z910,Z910⟩,⟨(R Z1865 u116 116),(R Z6980 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2651,(R Z7641 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z430 65),Z4422,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),(R Z5700 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R Z7132 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7764 u28 28) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z593,(R (R Z4793 u26 26) u50 50),Z593,Z593⟩,⟨Z1485,Z6744,Z1485,Z1485⟩,⟨(R u107 Z2235 107),Z7283,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3642,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z788,(R (R (R Z5317 u26 26) u42 42) u91 91),Z788,Z788⟩,⟨Z1761,Z6870,Z1761,Z1761⟩,⟨Z2472,Z7480,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z302 7),Z4030,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1002 84),(R (R Z5472 u42 42) u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1911 117),Z7003,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2752 117),(R Z7692 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z481,Z4495,Z481,Z481⟩,⟨Z1212,(R (R Z5855 u50 50) u60 60),Z1212,Z1212⟩,⟨Z2064,(R Z7165 u116 116),Z2064,Z2064⟩,⟨(R u121 Z2957 121),(R Z7789 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z635,(R Z4832 u50 50),Z635,Z635⟩,⟨Z1588,(R Z6769 u28 28),Z1588,Z1588⟩,⟨(R u107 Z2276 107),Z7326,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z808,(R (R Z5350 u26 26) u60 60),Z808,Z808⟩,⟨(R u107 Z1808 107),Z6905,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2495,Z7549,Z2495,Z2495⟩⟩,⟨⟨Z334,Z4227,Z334,Z334⟩,⟨(R u117 Z1056 117),(R Z5550 u42 42),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R Z7032 u116 116),Z1957,Z1957⟩,⟨(R u126 Z2812 126),Z7729,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4639,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1270 121),(R u58 Z6273 58),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z7203,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3120 u122 122),Z7809,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4866 u42 42) u60 60),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1637,Z6794,Z1637,Z1637⟩,⟨(R (R Z2319 u46 46) u61 61),Z7372,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3424⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z5381 u26 26) u42 42),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1832,Z6931,Z1832,Z1832⟩,⟨(R u121 Z2547 121),Z7607,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4307 u26 26) u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1112,(R Z5636 u60 60),Z1112,Z1112⟩,⟨(R u7 Z1984 7),Z7071,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2860,(R (R Z7746 u28 28) u116 116),Z2860,Z2860⟩⟩,⟨⟨Z574,Z4707,Z574,Z574⟩,⟨Z1432,Z6719,Z1432,Z1432⟩,⟨(R Z2186 u122 122),(R Z7254 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3255,Z7831,Z3255,Z3255⟩⟩,⟨⟨Z705,Z4966,Z705,Z705⟩,⟨(R u1 Z1663 1),Z6834,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2382 126),Z7422,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z754,(R Z5209 u91 91),Z754,Z754⟩,⟨Z1749,Z6858,Z1749,Z1749⟩,⟨Z2437,(R Z7459 u116 116),Z2437,Z2437⟩⟩,⟨⟨Z287,Z3983,Z287,Z287⟩,⟨(R Z938 u20 20),(R Z5426 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1869 u116 116),Z6987,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2657,(R Z7648 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R Z461 u26 26),Z4443,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u71 Z1167 71),(R Z5736 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2036,Z7140,Z2036,Z2036⟩,⟨Z2913,Z7769,Z2913,Z2913⟩⟩,⟨⟨Z597,(R Z4799 u91 91),Z597,Z597⟩,⟨(R (R Z1496 u94 94) u125 125),Z6751,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u107 Z2239 107),Z7289,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z796,(R (R (R Z5325 u26 26) u60 60) u91 91),Z796,Z796⟩,⟨Z1771,(R Z6876 u116 116),Z1771,Z1771⟩,⟨(R Z2479 u64 64),Z7485,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4042 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1010 84),(R (R Z5501 u60 60) u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1925,(R Z7007 u116 116),Z1925,Z1925⟩,⟨(R u117 Z2761 117),Z7698,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z485,Z4535,Z485,Z485⟩,⟨(R u84 Z1219 84),(R u58 Z5977 58),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2072,Z7173,Z2072,Z2072⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7793,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z644,Z4838,Z644,Z644⟩,⟨(R Z1600 u91 91),(R Z6777 u116 116),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2280,Z7338,Z2280,Z2280⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z823 1),(R Z5358 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z6913,Z1820,Z1820⟩,⟨Z2500,(R Z7578 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u7 Z338 7),(R Z4259 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u117 Z1067 117),Z5580,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,(R Z7036 u116 116),Z1965,Z1965⟩,⟨(R u126 Z2818 126),(R Z7734 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z547,Z4662,Z547,Z547⟩,⟨(R Z1282 u91 91),(R (R u58 Z6341 58) u116 116),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7218,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7815 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z682,Z4888,Z682,Z682⟩,⟨Z1641,(R Z6808 u28 28),Z1641,Z1641⟩,⟨Z2330,Z7379,Z2330,Z2330⟩,Z3430⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3861,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z895,(R Z5396 u26 26),Z895,Z895⟩,⟨Z1836,Z6938,Z1836,Z1836⟩,⟨Z2596,Z7614,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z370 71),(R Z4322 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1123 u94 94),(R Z5642 u50 50),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),Z7075,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2865 117),(R Z7751 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z578,Z4739,Z578,Z578⟩,⟨Z1436,Z6727,Z1436,Z1436⟩,⟨(R u107 Z2217 107),Z7259,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R Z3260 u125 125),(R Z7838 u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4989 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z6840 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2390 126),Z7439,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z774,Z5234,Z774,Z774⟩,⟨Z1753,Z6862,Z1753,Z1753⟩,⟨Z2443,Z7464,Z2443,Z2443⟩⟩,⟨⟨Z291,Z3999,Z291,Z291⟩,⟨(R u84 Z944 84),(R Z5436 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1897 u53 53),(R Z6992 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2662 u116 116),(R Z7658 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z469,(R Z4462 u60 60),Z469,Z469⟩,⟨(R u71 Z1174 71),(R (R Z5772 u42 42) u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2047,Z7152,Z2047,Z2047⟩,⟨(R Z2925 u116 116),Z7775,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z620,(R (R Z4811 u60 60) u91 91),Z620,Z620⟩,⟨Z1554,Z6756,Z1554,Z1554⟩,⟨Z2260,Z7296,Z2260,Z2260⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z800,(R (R Z5338 u26 26) u60 60),Z800,Z800⟩,⟨(R Z1790 u43 43),(R Z6881 u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2485,Z7518,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z322 71),Z4094,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5509,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1946 u46 46),Z7016,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7710 u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z489,(R (R Z4566 u42 42) u50 50),Z489,Z489⟩,⟨Z1223,(R u58 Z6041 58),Z1223,Z1223⟩,⟨Z2076,Z7191,Z2076,Z2076⟩,⟨(R u121 Z3055 121),Z7798,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z650 u69 69),Z4846,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1604 u91 91),Z6784,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2284,(R Z7353 u28 28),Z2284,Z2284⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),(R Z5370 u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,Z6921,Z1824,Z1824⟩,⟨Z2504,(R Z7592 u28 28),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4274 u26 26) u42 42),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,(R Z5596 u60 60),Z1079,Z1079⟩,⟨Z1971,Z7046,Z1971,Z1971⟩,⟨(R u117 Z2852 117),(R Z7738 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z553,(R Z4675 u50 50),Z553,Z553⟩,⟨Z1328,(R u58 Z6585 58),Z1328,Z1328⟩,⟨Z2164,Z7229,Z2164,Z2164⟩,⟨Z3231,Z7820,Z3231,Z3231⟩⟩,⟨⟨Z691,(R Z4903 u60 60),Z691,Z691⟩,⟨Z1651,Z6814,Z1651,Z1651⟩,⟨Z2339,(R Z7386 u116 116),Z2339,Z2339⟩,Z3445⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3880,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z902 84),(R (R Z5401 u26 26) u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1848,Z6955,Z1848,Z1848⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7625 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4358 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1128 u94 94),(R Z5652 u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),(R Z7080 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2876,(R Z7755 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z583,(R Z4768 u26 26),Z583,Z583⟩,⟨(R u84 Z1440 84),Z6735,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2222 107),Z7265,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3292 126),Z7847,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5000 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z6844 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2396,(R Z7444 u28 28),Z2396,Z2396⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z740 71),(R (R Z5045 u50 50) u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z6849,Z1712,Z1712⟩,⟨(R u107 Z2428 107),(R Z7450 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3895,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z907,(R Z5411 u26 26),Z907,Z907⟩,⟨Z1857,Z6975,Z1857,Z1857⟩,⟨Z2620,(R Z7633 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z422 65),Z4403,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),(R Z5671 u42 42),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z7126 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,(R (R Z7761 u28 28) u116 116),Z2897,Z2897⟩⟩,⟨⟨Z588,(R Z4787 u26 26),Z588,Z588⟩,⟨(R (R Z1471 u30 30) u61 61),Z6741,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2232 107),Z7274,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z780,(R Z5296 u60 60),Z780,Z780⟩,⟨Z1758,(R Z6867 u116 116),Z1758,Z1758⟩,⟨Z2459,Z7471,Z2459,Z2459⟩⟩,⟨⟨(R Z296 u69 69),Z4022,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z998 84),(R Z5453 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1903 117),(R Z6997 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2689 u20 20) u50 50),(R Z7688 u28 28),(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨Z478,Z4486,Z478,Z478⟩,⟨(R Z1205 u20 20),(R (R Z5841 u50 50) u60 60),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2059,Z7157,Z2059,Z2059⟩,⟨(R Z2930 u116 116),Z7781,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z629,Z4825,Z629,Z629⟩,⟨Z1581,(R Z6762 u116 116),Z1581,Z1581⟩,⟨(R u107 Z2273 107),Z7301,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z805,(R Z5345 u26 26),Z805,Z805⟩,⟨(R u107 Z1799 107),(R Z6899 u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2490,Z7539,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z331 71),Z4211,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1051,(R Z5519 u60 60),Z1051,Z1051⟩,⟨Z1954,Z7028,Z1954,Z1954⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7724,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4587 u42 42),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1228,(R u58 Z6245 58),Z1228,Z1228⟩,⟨Z2081,Z7199,Z2081,Z2081⟩,⟨Z3116,Z7803,Z3116,Z3116⟩⟩,⟨⟨Z657,Z4856,Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6790,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2295,(R (R Z7360 u28 28) u116 116),Z2295,Z2295⟩,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z856 65),(R (R Z5377 u26 26) u42 42),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z6926,Z1829,Z1829⟩,⟨(R u121 Z2541 121),(R Z7603 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4295 u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,Z5627,Z1103,Z1103⟩,⟨Z1976,Z7059,Z1976,Z1976⟩,⟨Z2857,(R Z7743 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z564,Z4699,Z564,Z564⟩,⟨Z1358,Z6715,Z1358,Z1358⟩,⟨Z2180,(R Z7250 u28 28),Z2180,Z2180⟩,⟨Z3245,Z7827,Z3245,Z3245⟩⟩,⟨⟨(R Z702 u94 94),(R Z4952 u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1656 u94 94),Z6824,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2347 u125 125),(R Z7413 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z748 71),(R Z5201 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z6855,Z1743,Z1743⟩,⟨(R u107 Z2433 107),Z7456,(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨Z269,Z3955,Z269,Z269⟩,⟨Z915,(R (R Z5421 u42 42) u91 91),Z915,Z915⟩,⟨Z1866,Z6981,Z1866,Z1866⟩,⟨Z2652,(R Z7643 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z431 65),Z4427,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R Z5705 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R Z7133 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2907,(R (R Z7766 u28 28) u116 116),Z2907,Z2907⟩⟩,⟨⟨Z594,(R Z4794 u26 26),Z594,Z594⟩,⟨Z1487,Z6745,Z1487,Z1487⟩,⟨(R u107 Z2236 107),Z7284,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3315⟩⟩,⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨Z790,(R (R Z5319 u26 26) u91 91),Z790,Z790⟩,⟨Z1762,(R Z6872 u116 116),Z1762,Z1762⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7481 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4031,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1004 84),(R Z5493 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u117 Z1914 117),Z7004,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2755 117),(R Z7693 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z482,Z4502,Z482,Z482⟩,⟨(R u84 Z1213 84),(R (R Z5860 u50 50) u60 60),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2067,(R Z7168 u116 116),Z2067,Z2067⟩,⟨(R u121 Z2961 121),Z7790,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z637,Z4833,Z637,Z637⟩,⟨Z1589,Z6771,Z1589,Z1589⟩,⟨(R u107 Z2277 107),Z7332,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z809,(R Z5352 u26 26),Z809,Z809⟩,⟨Z1814,Z6906,Z1814,Z1814⟩,⟨Z2497,(R Z7550 u116 116),Z2497,Z2497⟩⟩,⟨⟨(R u7 Z335 7),Z4235,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u117 Z1058 117),Z5571,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1961,Z7033,Z1961,Z1961⟩,⟨(R u126 Z2813 126),(R Z7730 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4651 u50 50),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u121 Z1271 121),(R u58 Z6281 58),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z7204,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7810 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4883 u50 50),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1638,Z6795,Z1638,Z1638⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z7375 u116 116),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3425⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3830,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z891 84),(R (R Z5391 u26 26) u50 50),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,Z6935,Z1833,Z1833⟩,⟨(R u121 Z2548 121),Z7608,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4311 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,Z5637,Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z7072 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2862 117),(R Z7748 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z575,(R Z4722 u60 60),Z575,Z575⟩,⟨Z1433,Z6720,Z1433,Z1433⟩,⟨(R Z2187 u122 122),(R (R Z7255 u28 28) u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3257,(R Z7832 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z707 7),Z4978,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z6835,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2384 126),(R Z7424 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R (R Z5220 u60 60) u91 91),Z758,Z758⟩,⟨Z1750,Z6859,Z1750,Z1750⟩,⟨(R u107 Z2438 107),Z7460,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z288,(R Z3986 u26 26),Z288,Z288⟩,⟨(R Z940 u20 20),(R (R Z5429 u60 60) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1870 u116 116),Z6988,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2658,(R Z7649 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R Z462 u42 42),Z4450,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u71 Z1169 71),(R (R Z5741 u50 50) u60 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R Z7143 u116 116),Z2041,Z2041⟩,⟨Z2914,Z7771,Z2914,Z2914⟩⟩,⟨⟨Z598,(R Z4800 u91 91),Z598,Z598⟩,⟨(R (R Z1497 u94 94) u125 125),Z6753,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u107 Z2240 107),(R Z7290 u116 116),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z797,(R (R Z5326 u26 26) u91 91),Z797,Z797⟩,⟨(R Z1787 u43 43),Z6878,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7488 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4046,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1013 84),(R Z5502 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,Z7009,Z1928,Z1928⟩,⟨(R u117 Z2764 117),(R Z7703 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z486,Z4542,Z486,Z486⟩,⟨(R u84 Z1220 84),(R (R u58 Z6021 58) u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2073,Z7179,Z2073,Z2073⟩,⟨(R u121 Z3045 121),(R Z7794 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z646 u69 69),(R Z4839 u42 42),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1601 u91 91),Z6780,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2281,Z7340,Z2281,Z2281⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z840 65),(R Z5360 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,(R Z6915 u116 116),Z1821,Z1821⟩,⟨Z2501,(R Z7588 u28 28),Z2501,Z2501⟩⟩,⟨⟨(R u7 Z339 7),(R Z4263 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1070 u69 69),(R Z5584 u60 60),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1966,Z7040,Z1966,Z1966⟩,⟨Z2825,(R Z7735 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z548,Z4663,Z548,Z548⟩,⟨Z1316,(R u58 (R Z6409 u28 28) 58),Z1316,Z1316⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7220,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3207 126),(R Z7817 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z683,(R (R Z4892 u50 50) u60 60),Z683,Z683⟩,⟨Z1642,Z6810,Z1642,Z1642⟩,⟨Z2332,(R Z7381 u116 116),Z2332,Z2332⟩,Z3434⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3866,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z897,(R (R Z5397 u26 26) u50 50),Z897,Z897⟩,⟨Z1837,Z6939,Z1837,Z1837⟩,⟨Z2605,Z7615,Z2605,Z2605⟩⟩,⟨⟨Z386,(R (R Z4330 u42 42) u91 91),Z386,Z386⟩,⟨(R Z1124 u94 94),(R Z5645 u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),Z7077,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2866 117),(R (R Z7752 u28 28) u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z579,(R Z4745 u50 50),Z579,Z579⟩,⟨(R u84 Z1437 84),(R Z6729 u116 116),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2219 107),Z7261,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z3261 u125 125),(R Z7844 u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z716 7),Z4990,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z6841 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2391 126),Z7440,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z775,(R Z5245 u60 60),Z775,Z775⟩,⟨Z1754,Z6863,Z1754,Z1754⟩,⟨(R u107 Z2444 107),Z7465,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨Z292,Z4002,Z292,Z292⟩,⟨(R u84 Z947 84),(R (R Z5437 u50 50) u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1898,(R Z6993 u28 28),Z1898,Z1898⟩,⟨(R Z2663 u116 116),Z7667,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z470,Z4466,Z470,Z470⟩,⟨(R u71 Z1175 71),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,Z7153,Z2048,Z2048⟩,⟨(R Z2926 u116 116),Z7776,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z621,(R Z4812 u91 91),Z621,Z621⟩,⟨Z1557,Z6757,Z1557,Z1557⟩,⟨(R u107 Z2269 107),(R Z7297 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z801,(R Z5339 u26 26),Z801,Z801⟩,⟨(R Z1791 u43 43),(R Z6883 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2486,(R Z7520 u116 116),Z2486,Z2486⟩⟩,⟨⟨(R u71 Z327 71),Z4102,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5511 u42 42),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7017,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7713,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z490,(R Z4570 u42 42),Z490,Z490⟩,⟨Z1224,(R u58 Z6065 58),Z1224,Z1224⟩,⟨Z2077,(R Z7192 u28 28),Z2077,Z2077⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7799,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z651 u69 69),(R Z4847 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1605 u91 91),Z6785,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2285,(R Z7355 u28 28),Z2285,Z2285⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3764,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),(R (R Z5371 u26 26) u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z6922 u28 28),Z1825,Z1825⟩,⟨Z2505,(R Z7593 u28 28),Z2505,Z2505⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4275 u26 26) u42 42),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1082,Z5597,Z1082,Z1082⟩,⟨Z1972,Z7048,Z1972,Z1972⟩,⟨(R u117 Z2853 117),(R (R Z7739 u28 28) u116 116),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z555,(R Z4682 u50 50),Z555,Z555⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R u58 Z6621 58) u116 116),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2171,(R Z7238 u28 28),Z2171,Z2171⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7821 u116 116),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z693,(R Z4939 u26 26),Z693,Z693⟩,⟨Z1652,(R Z6816 u116 116),Z1652,Z1652⟩,⟨(R Z2342 u125 125),(R Z7390 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3446⟩⟩,⟨⟨⟨Z189,Z3881,Z189,Z189⟩,⟨(R u84 Z903 84),(R Z5402 u26 26),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1849,(R Z6957 u116 116),Z1849,Z1849⟩,⟨(R Z2611 u122 122),Z7626,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4362 u60 60) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R Z5661 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z7100,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,(R Z7756 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z584,Z4772,Z584,Z584⟩,⟨(R Z1443 u91 91),Z6737,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u107 Z2223 107),Z7267,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3293 126),(R Z7848 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z723 7),Z5001,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z6845 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2401,(R Z7445 u28 28),Z2401,Z2401⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3533,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),(R Z5049 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,Z6851,Z1739,Z1739⟩,⟨Z2430,(R (R Z7451 u28 28) u116 116),Z2430,Z2430⟩⟩,⟨⟨Z247,(R Z3915 u91 91),Z247,Z247⟩,⟨Z908,(R (R Z5415 u26 26) u60 60),Z908,Z908⟩,⟨Z1859,Z6976,Z1859,Z1859⟩,⟨Z2623,Z7636,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z424 65),Z4411,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R Z5691 u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z7128 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7762 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z590,(R (R Z4789 u26 26) u42 42),Z590,Z590⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z6742,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R u107 Z2233 107),Z7275,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z785,(R (R Z5301 u50 50) u60 60),Z785,Z785⟩,⟨Z1759,Z6868,Z1759,Z1759⟩,⟨Z2461,(R Z7472 u116 116),Z2461,Z2461⟩⟩,⟨⟨(R Z297 u69 69),Z4023,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z999 84),(R (R Z5468 u42 42) u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1905 117),(R Z6998 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),(R Z7689 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z479,(R Z4490 u50 50),Z479,Z479⟩,⟨(R u84 Z1209 84),(R Z5845 u60 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2061,(R Z7161 u116 116),Z2061,Z2061⟩,⟨(R u121 Z2955 121),Z7787,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z631,Z4826,Z631,Z631⟩,⟨Z1582,Z6763,Z1582,Z1582⟩,⟨(R u107 Z2274 107),(R Z7305 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z806,(R (R Z5346 u26 26) u50 50),Z806,Z806⟩,⟨(R u107 Z1802 107),Z6902,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2491,Z7541,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z332 71),(R Z4214 u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u117 Z1053 117),Z5531,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1955,(R Z7029 u116 116),Z1955,Z1955⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7725 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4622,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1232,(R u58 Z6257 58),Z1232,Z1232⟩,⟨Z2082,(R Z7200 u116 116),Z2082,Z2082⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7806 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z663,(R Z4857 u60 60),Z663,Z663⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6791 u116 116),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2310,Z7364,Z2310,Z2310⟩,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z859,(R (R Z5379 u26 26) u42 42),Z859,Z859⟩,⟨Z1830,Z6927,Z1830,Z1830⟩,⟨(R u121 Z2542 121),Z7604,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4303 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1105,(R Z5632 u50 50),Z1105,Z1105⟩,⟨Z1977,Z7060,Z1977,Z1977⟩,⟨Z2858,(R Z7744 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R Z572 u28 28),(R Z4702 u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z6716,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R Z2183 u122 122),(R Z7252 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3246,(R Z7828 u116 116),Z3246,Z3246⟩⟩,⟨⟨(R Z703 u94 94),(R Z4953 u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1658 u94 94),Z6831,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2377 126),Z7414,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z749 71),(R (R Z5206 u26 26) u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z6856,Z1744,Z1744⟩,⟨(R u107 Z2434 107),Z7457,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z270,Z3963,Z270,Z270⟩,⟨Z917,(R Z5424 u91 91),Z917,Z917⟩,⟨(R Z1867 u116 116),(R Z6982 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2655,(R Z7645 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z436,(R Z4430 u42 42),Z436,Z436⟩,⟨(R u71 Z1163 71),Z5706,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R (R Z7135 u28 28) u116 116),Z2030,Z2030⟩,⟨Z2908,(R Z7767 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z595,(R Z4796 u26 26),Z595,Z595⟩,⟨Z1490,(R Z6746 u116 116),Z1490,Z1490⟩,⟨(R u107 Z2237 107),(R Z7285 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z791,(R (R Z5320 u26 26) u91 91),Z791,Z791⟩,⟨Z1763,Z6874,Z1763,Z1763⟩,⟨(R (R Z2477 u46 46) u64 64),Z7482,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4038,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1007 84),(R (R (R Z5497 u50 50) u60 60) u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1919 u69 69),Z7005,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u117 Z2757 117),(R Z7694 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z483,(R Z4506 u60 60),Z483,Z483⟩,⟨(R u84 Z1215 84),(R (R Z5862 u50 50) u60 60),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2069,(R Z7170 u116 116),Z2069,Z2069⟩,⟨(R u121 Z2962 121),Z7791,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z638,(R Z4836 u60 60),Z638,Z638⟩,⟨Z1594,Z6772,Z1594,Z1594⟩,⟨(R u107 Z2278 107),Z7334,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z810,(R (R Z5353 u26 26) u42 42),Z810,Z810⟩,⟨Z1818,(R Z6907 u28 28),Z1818,Z1818⟩,⟨Z2498,(R Z7559 u116 116),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z336 7),Z4251,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u117 Z1062 117),(R (R Z5575 u50 50) u60 60),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1962,(R Z7034 u116 116),Z1962,Z1962⟩,⟨(R u126 Z2815 126),(R Z7732 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z540 u91 91),Z4654,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1279 121),(R u58 Z6313 58),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z7211,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7812,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z679,Z4886,Z679,Z679⟩,⟨Z1639,Z6799,Z1639,Z1639⟩,⟨Z2323,Z7377,Z2323,Z2323⟩,Z3427⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3831,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z892 84),(R Z5394 u26 26),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1834,(R Z6936 u28 28),Z1834,Z1834⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7610 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4315 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1118,(R Z5640 u50 50),Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z7073,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2863 117),(R Z7749 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z576,Z4727,Z576,Z576⟩,⟨(R u84 Z1434 84),(R Z6721 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2188 u122 122),(R Z7256 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3258 u125 125),Z7834,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z710 7),Z4979,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z6837 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2386 126),Z7425,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z770,(R Z5221 u91 91),Z770,Z770⟩,⟨Z1751,Z6860,Z1751,Z1751⟩,⟨(R u107 Z2439 107),Z7461,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨Z289,(R Z3990 u91 91),Z289,Z289⟩,⟨(R Z942 u20 20),(R Z5431 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,Z6989,Z1893,Z1893⟩,⟨(R Z2660 u116 116),Z7656,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R (R Z465 u26 26) u42 42),Z4451,(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨(R u71 Z1171 71),(R Z5750 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,Z7145,Z2042,Z2042⟩,⟨Z2920,Z7772,Z2920,Z2920⟩⟩,⟨⟨Z599,(R (R Z4803 u42 42) u91 91),Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6754 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 Z2241 107),(R Z7292 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z798,(R (R Z5330 u26 26) u42 42),Z798,Z798⟩,⟨Z1788,(R Z6879 u116 116),Z1788,Z1788⟩,⟨Z2481,Z7508,Z2481,Z2481⟩⟩,⟨⟨(R u71 Z320 71),Z4047,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1017 84),(R (R Z5506 u60 60) u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,Z7011,Z1931,Z1931⟩,⟨(R (R u117 Z2766 117) u125 125),Z7704,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z487,(R Z4546 u60 60),Z487,Z487⟩,⟨(R u84 Z1221 84),(R u58 Z6029 58),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2074,Z7182,Z2074,Z2074⟩,⟨(R u121 Z3046 121),(R Z7796 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z647 u69 69),Z4841,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1602 u91 91),Z6782,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2282,(R Z7343 u28 28),Z2282,Z2282⟩,Z3382⟩⟩,⟨⟨⟨Z87,Z3760,Z87,Z87⟩,⟨(R u65 Z843 65),(R (R Z5361 u26 26) u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z6919,Z1822,Z1822⟩,⟨Z2502,(R Z7589 u28 28),Z2502,Z2502⟩⟩,⟨⟨(R u7 Z340 7),(R Z4266 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,(R Z5586 u60 60),Z1076,Z1076⟩,⟨Z1968,Z7042,Z1968,Z1968⟩,⟨Z2830,(R Z7736 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z550,(R Z4666 u60 60),Z550,Z550⟩,⟨Z1317,(R u58 (R Z6549 u28 28) 58),Z1317,Z1317⟩,⟨(R u121 Z2126 121),(R Z7225 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7818,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z687,(R Z4896 u60 60),Z687,Z687⟩,⟨Z1649,Z6811,Z1649,Z1649⟩,⟨Z2334,Z7384,Z2334,Z2334⟩,Z3441⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3868,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z899,(R Z5398 u26 26),Z899,Z899⟩,⟨Z1838,Z6942,Z1838,Z1838⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7616 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z387,(R Z4342 u91 91),Z387,Z387⟩,⟨(R Z1126 u94 94),Z5646,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),Z7078,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2868,(R Z7753 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z581,(R Z4749 u60 60),Z581,Z581⟩,⟨(R u84 Z1438 84),Z6732,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2220 107),(R Z7263 u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z3263 u125 125),Z7845,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z4994,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z6842 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2393 126),(R Z7442 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,Z5246,Z776,Z776⟩,⟨Z1755,Z6864,Z1755,Z1755⟩,⟨(R u107 Z2446 107),(R Z7466 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨Z293,Z4006,Z293,Z293⟩,⟨(R u84 Z950 84),(R Z5438 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1899,(R Z6994 u28 28),Z1899,Z1899⟩,⟨(R Z2664 u116 116),Z7668,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z472,Z4467,Z472,Z472⟩,⟨Z1182,(R (R Z5786 u42 42) u60 60),Z1182,Z1182⟩,⟨Z2055,Z7154,Z2055,Z2055⟩,⟨(R Z2927 u116 116),Z7777,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z623,Z4813,Z623,Z623⟩,⟨Z1560,Z6759,Z1560,Z1560⟩,⟨(R u107 Z2270 107),Z7298,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z802,(R Z5340 u26 26),Z802,Z802⟩,⟨(R u107 Z1793 107),(R Z6891 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2487,(R Z7522 u28 28),Z2487,Z2487⟩⟩,⟨⟨(R u71 Z328 71),Z4103,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5514,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7018,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7714,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z491,(R Z4571 u42 42),Z491,Z491⟩,⟨(R u84 Z1225 84),(R u58 Z6073 58),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2078,Z7193,Z2078,Z2078⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7800,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z652,Z4848,Z652,Z652⟩,⟨Z1606,Z6786,Z1606,Z1606⟩,⟨Z2286,(R Z7356 u28 28),Z2286,Z2286⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3793,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z5374 u26 26) u42 42),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,Z6923,Z1826,Z1826⟩,⟨Z2506,(R Z7594 u28 28),Z2506,Z2506⟩⟩,⟨⟨(R u7 Z344 7),(R Z4283 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,(R Z5602 u50 50),Z1088,Z1088⟩,⟨Z1973,Z7049,Z1973,Z1973⟩,⟨(R u117 Z2854 117),(R Z7740 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z557,(R (R Z4686 u50 50) u60 60),Z557,Z557⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R u58 Z6645 58) u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2173,Z7244,Z2173,Z2173⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7823,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z696,(R (R Z4942 u26 26) u42 42),Z696,Z696⟩,⟨(R Z1653 u94 94),Z6817,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2344 u125 125),(R Z7401 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z904 84),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1851,Z6964,Z1851,Z1851⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7628 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4367 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),(R Z5665 u42 42),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R Z7105 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2884,(R (R Z7757 u28 28) u116 116),Z2884,Z2884⟩⟩,⟨⟨Z585,(R Z4778 u50 50),Z585,Z585⟩,⟨Z1447,(R Z6738 u28 28),Z1447,Z1447⟩,⟨(R u107 Z2224 107),Z7269,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3294 126),(R Z7849 u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z5036 u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R (R Z6846 u28 28) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2403,(R Z7446 u28 28),Z2403,Z2403⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3546,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z745 71),(R Z5196 u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,Z6852,Z1740,Z1740⟩,⟨Z2431,(R Z7452 u28 28),Z2431,Z2431⟩⟩,⟨⟨Z267,Z3931,Z267,Z267⟩,⟨Z909,(R (R Z5417 u26 26) u60 60),Z909,Z909⟩,⟨Z1862,Z6978,Z1862,Z1862⟩,⟨Z2632,Z7639,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z427 65),Z4419,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R (R Z5696 u50 50) u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R Z7130 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7763 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z591,(R Z4792 u26 26),Z591,Z591⟩,⟨Z1484,Z6743,Z1484,Z1484⟩,⟨(R u107 Z2234 107),(R Z7276 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z787,(R (R Z5315 u26 26) u91 91),Z787,Z787⟩,⟨Z1760,Z6869,Z1760,Z1760⟩,⟨Z2463,Z7479,Z2463,Z2463⟩⟩,⟨⟨(R Z298 u69 69),(R Z4026 u50 50),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1001 84),(R (R (R Z5471 u42 42) u60 60) u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1909 117),(R (R Z6999 u28 28) u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),(R Z7690 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z480,Z4494,Z480,Z480⟩,⟨Z1210,(R Z5850 u60 60),Z1210,Z1210⟩,⟨Z2062,Z7163,Z2062,Z2062⟩,⟨(R u121 Z2956 121),Z7788,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z632,Z4831,Z632,Z632⟩,⟨Z1583,Z6764,Z1583,Z1583⟩,⟨(R u107 Z2275 107),(R Z7322 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z807,(R Z5347 u26 26),Z807,Z807⟩,⟨(R u107 Z1805 107),Z6903,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2493,Z7547,Z2493,Z2493⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4223,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1054,(R (R Z5549 u42 42) u60 60),Z1054,Z1054⟩,⟨Z1956,Z7030,Z1956,Z1956⟩,⟨(R u126 Z2809 126),(R Z7728 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4631,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1268 121),(R u58 Z6269 58),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7201,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7808,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4862 u42 42) u50 50),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6792,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z7370,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z864,(R (R (R Z5380 u26 26) u42 42) u60 60),Z864,Z864⟩,⟨Z1831,(R Z6930 u116 116),Z1831,Z1831⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7605,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4306 u26 26) u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1108,Z5633,Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z7061,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2859,(R Z7745 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z573,(R Z4703 u60 60),Z573,Z573⟩,⟨(R u84 Z1431 84),Z6717,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2185 u122 122),(R Z7253 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3247,(R Z7830 u116 116),Z3247,Z3247⟩⟩,⟨⟨(R Z704 u94 94),(R Z4965 u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,Z6832,Z1659,Z1659⟩,⟨(R u126 Z2380 126),Z7419,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z751 71),(R Z5208 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z6857,Z1746,Z1746⟩,⟨Z2435,Z7458,Z2435,Z2435⟩⟩,⟨⟨Z285,Z3974,Z285,Z285⟩,⟨Z928,(R (R Z5425 u50 50) u91 91),Z928,Z928⟩,⟨(R Z1868 u116 116),Z6985,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2656,(R Z7647 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z440,Z4439,Z440,Z440⟩,⟨(R u71 Z1165 71),(R Z5707 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,Z7138,Z2035,Z2035⟩,⟨Z2912,(R (R Z7768 u28 28) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z596,(R (R Z4797 u26 26) u60 60),Z596,Z596⟩,⟨(R (R Z1495 u94 94) u125 125),Z6749,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u107 Z2238 107),(R Z7288 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z794,(R (R (R Z5321 u26 26) u50 50) u91 91),Z794,Z794⟩,⟨Z1764,Z6875,Z1764,Z1764⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7484 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z4039,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1008 84),(R (R Z5498 u50 50) u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,Z7006,Z1924,Z1924⟩,⟨(R u117 Z2758 117),(R (R Z7695 u28 28) u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z484,Z4510,Z484,Z484⟩,⟨Z1217,(R Z5868 u60 60),Z1217,Z1217⟩,⟨Z2071,(R Z7172 u116 116),Z2071,Z2071⟩,⟨(R u121 Z2963 121),(R Z7792 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z641,Z4837,Z641,Z641⟩,⟨Z1595,Z6774,Z1595,Z1595⟩,⟨Z2279,Z7337,Z2279,Z2279⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z814 1),(R (R Z5357 u26 26) u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,Z6910,Z1819,Z1819⟩,⟨Z2499,(R Z7562 u116 116),Z2499,Z2499⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4255 u26 26) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u117 Z1064 117),(R Z5576 u50 50),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,Z7035,Z1963,Z1963⟩,⟨(R u126 Z2816 126),(R Z7733 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z546,Z4655,Z546,Z546⟩,⟨(R u121 Z1280 121),(R u58 Z6321 58),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7217 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7813 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z680,(R Z4887 u60 60),Z680,Z680⟩,⟨Z1640,Z6802,Z1640,Z1640⟩,⟨Z2325,Z7378,Z2325,Z2325⟩,Z3428⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3854,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z894 84),(R (R Z5395 u26 26) u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1835,Z6937,Z1835,Z1835⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7613,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4319 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1121,(R (R Z5641 u50 50) u60 60),Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z7074,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2864 117),(R Z7750 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z577,(R Z4735 u26 26),Z577,Z577⟩,⟨(R u84 Z1435 84),Z6724,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2216 107),Z7258,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R Z3259 u125 125),(R Z7835 u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4985 u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R Z6839 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2388 126),(R Z7434 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z771,Z5222,Z771,Z771⟩,⟨Z1752,(R Z6861 u116 116),Z1752,Z1752⟩,⟨(R u107 Z2440 107),Z7463,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z290,Z3998,Z290,Z290⟩,⟨Z943,(R (R Z5433 u42 42) u91 91),Z943,Z943⟩,⟨(R Z1894 u53 53),(R Z6990 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2661 u116 116),Z7657,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z467,Z4459,Z467,Z467⟩,⟨(R u71 Z1172 71),Z5751,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,(R Z7150 u116 116),Z2044,Z2044⟩,⟨Z2924,(R Z7774 u116 116),Z2924,Z2924⟩⟩,⟨⟨Z609,(R Z4806 u91 91),Z609,Z609⟩,⟨Z1553,Z6755,Z1553,Z1553⟩,⟨Z2242,Z7295,Z2242,Z2242⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z799,(R Z5333 u26 26),Z799,Z799⟩,⟨(R Z1789 u43 43),Z6880,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2482,(R Z7510 u116 116),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z321 71),(R Z4059 u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5508 u60 60) u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1937,(R Z7014 u116 116),Z1937,Z1937⟩,⟨(R (R u117 Z2767 117) u125 125),Z7707,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z488,(R Z4562 u42 42),Z488,Z488⟩,⟨Z1222,(R u58 Z6037 58),Z1222,Z1222⟩,⟨Z2075,Z7189,Z2075,Z2075⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7797,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z649 u69 69),Z4842,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1603,(R Z6783 u28 28),Z1603,Z1603⟩,⟨Z2283,Z7347,Z2283,Z2283⟩,Z3385⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R u65 Z845 65),(R Z5362 u26 26),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z6920,Z1823,Z1823⟩,⟨Z2503,(R Z7590 u28 28),Z2503,Z2503⟩⟩,⟨⟨(R u7 Z341 7),(R Z4271 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1077,(R Z5588 u42 42),Z1077,Z1077⟩,⟨Z1969,(R Z7043 u28 28),Z1969,Z1969⟩,⟨(R Z2848 u53 53),(R Z7737 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z551,Z4671,Z551,Z551⟩,⟨Z1322,(R u58 Z6577 58),Z1322,Z1322⟩,⟨(R u121 Z2128 121),Z7227,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3211,Z7819,Z3211,Z3211⟩⟩,⟨⟨Z689,(R Z4901 u60 60),Z689,Z689⟩,⟨Z1650,Z6813,Z1650,Z1650⟩,⟨Z2336,Z7385,Z2336,Z2336⟩,Z3443⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3875,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z901 84),(R Z5400 u26 26),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1845,Z6945,Z1845,Z1845⟩,⟨(R (R Z2608 u116 116) u122 122),Z7623,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4346 u50 50) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1127 u94 94),(R Z5650 u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),Z7079,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2869,(R Z7754 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z582,Z4750,Z582,Z582⟩,⟨Z1439,Z6733,Z1439,Z1439⟩,⟨(R u107 Z2221 107),Z7264,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3291 126),(R Z7846 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4995,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z6843 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2394 126),Z7443,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z777,(R Z5256 u60 60),Z777,Z777⟩,⟨Z1756,Z6865,Z1756,Z1756⟩,⟨Z2451,Z7469,Z2451,Z2451⟩⟩,⟨⟨(R Z294 u69 69),(R Z4010 u42 42),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z969 u91 91),(R (R Z5441 u60 60) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1900 117),(R Z6995 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2665,(R Z7671 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z473,(R Z4474 u42 42),Z473,Z473⟩,⟨Z1197,(R (R Z5788 u42 42) u60 60),Z1197,Z1197⟩,⟨Z2057,Z7155,Z2057,Z2057⟩,⟨Z2928,Z7778,Z2928,Z2928⟩⟩,⟨⟨Z626,Z4821,Z626,Z626⟩,⟨Z1566,Z6760,Z1566,Z1566⟩,⟨(R u107 Z2271 107),Z7299,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z803,(R (R Z5342 u26 26) u42 42),Z803,Z803⟩,⟨Z1794,Z6892,Z1794,Z1794⟩,⟨Z2488,(R Z7526 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u71 Z329 71),(R Z4114 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5515 u50 50),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1951,(R Z7020 u116 116),Z1951,Z1951⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7716 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z492,(R Z4578 u42 42),Z492,Z492⟩,⟨(R u84 Z1226 84),(R u58 Z6081 58),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2079,Z7197,Z2079,Z2079⟩,⟨Z3104,(R Z7801 u116 116),Z3104,Z3104⟩⟩,⟨⟨Z653,Z4852,Z653,Z653⟩,⟨Z1614,Z6788,Z1614,Z1614⟩,⟨Z2288,(R Z7357 u28 28),Z2288,Z2288⟩,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3795,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z853 65),(R (R Z5375 u26 26) u42 42),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z6924,Z1827,Z1827⟩,⟨(R u121 Z2535 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4291 u26 26) u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5615 u42 42) u60 60),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1974,(R Z7051 u116 116),Z1974,Z1974⟩,⟨(R u117 Z2855 117),(R Z7741 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z559,(R Z4690 u50 50),Z559,Z559⟩,⟨(R (R Z1339 u94 94) u122 122),Z6713,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2175,(R Z7248 u28 28),Z2175,Z2175⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z7824,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4945 u26 26),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1654 u94 94),Z6818,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2345 u125 125),Z7402,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z905 84),(R Z5409 u26 26),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1853,Z6970,Z1853,Z1853⟩,⟨Z2613,(R Z7630 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z418 65),Z4371,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),(R (R Z5666 u42 42) u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z7109,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2885,(R Z7759 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z586,(R Z4782 u60 60),Z586,Z586⟩,⟨Z1461,Z6739,Z1461,Z1461⟩,⟨(R u107 Z2225 107),(R Z7270 u116 116),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3301 126),(R Z7851 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5040 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z6847 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2404,(R Z7448 u28 28),Z2404,Z2404⟩,Z3527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32384 ok32384)
