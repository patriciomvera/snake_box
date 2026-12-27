import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s31928 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 8781397866791225835556) (lf 90117)) (node (lf 56628003266595) (lf 954848891365916700) (lf 56628003266595) (lf 56628003266595)) (node (lf 57729259986953) (lf 9150611993433217990732) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545429098570) (lf 6789077436038792790028) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 79174032212100) (lf 864791193073483830) (lf 7969876242132420296752) (lf 79174032212100)) (node (lf 7449485359) (lf 126450951569448) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 1103472078054785036) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 675621312663830548) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 15435874344) (lf 999910174930747466) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 8043681235024925491252) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426882133) (lf 6124949611188743929864) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 999880488116797460) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 119860458373196) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356228129) (lf 9150539929242110165056) (lf 35738356228129) (lf 35738356228129)) (node (lf 7181475939) (lf 747672310303211528) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 972862187813208090) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597573) (lf 12080701492) (lf 999889283538534436) (lf 1597573)) (node (lf 31339370061863) (lf 819754091852234792) (lf 31339370061863) (lf 31339370061863)) (node (lf 118760746287240) (lf 116556689129556) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826572574767) (lf 828739301008474124) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 42334217805837) (lf 1117002667811340360) (lf 882806686732550200) (lf 42334217805837)) (node (lf 62125695639569) (lf 7822239236948668891180) (lf 62125695639569) (lf 62125695639569)) (node (lf 14295916691) (lf 134700241584150) (lf 14295916691) (lf 14295916691)) (node (lf 1117028512710705334) (lf 81368558338068) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1220629) (lf 11543756844) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 981883681927544884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 7010429355525432049672) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 1071939182068498454) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 125358687682646) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1035933475868033088) (lf 14161633475) (lf 14161633475)) (node (lf 130307497681061) (lf 828737103596027912) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375445) (lf 90164651393056) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 15436177510) (lf 828753596270444582) (lf 4630585349)) (node (lf 89464347826474012186542088) (lf 1080969471201902632) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 44535388921925) (lf 1117010363788755030) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161873) (lf 7231871351402665394188) (lf 7584161873) (lf 7584161873))) (node (node (lf 647185) (lf 9329164394) (lf 8781623057767711047736) (lf 647185)) (node (lf 3557187619) (lf 918828890439909420) (lf 3557187619) (lf 3557187619)) (node (lf 119311307530437) (lf 1103503965503078436) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523735135) (lf 6494001592850987663380) (lf 8523735135) (lf 8523735135))) (node (node (lf 954862087049461892) (lf 112162400469046) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023593) (lf 9150485880549023481910) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853205) (lf 8191029983444245594120) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 8781442895090918227990) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 131956831289446) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 963880279876485192) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214755541699262988326) (lf 999873890375745544) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490139) (lf 101160438923296) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 100064886702120) (lf 8781559997477323096102) (lf 13221798021)) (node (lf 97318390292621) (lf 963886874261880872) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 1117019159881777254) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 882782499758440460) (lf 2023669) (lf 2023669))) (node (node (lf 927828394321723526) (lf 125354795368476) (lf 1071964470836527172) (lf 927828394321723526)) (node (lf 101716973740197) (lf 1080958477025542188) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 134702925938750) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 882786895523250196) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551422750854) (lf 12885770304) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12752142506) (lf 1026920779055136822) (lf 12752142506) (lf 12752142506)) (node (lf 14967070935) (lf 6789140484234552836104) (lf 14967070935) (lf 14967070935)) (node (lf 3522869) (lf 82470351978518) (lf 3522869) (lf 3522869))) (node (node (lf 55528894308389) (lf 6641602571436743295004) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 109959619362888) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273269289) (lf 6124985642184786214924) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457383) (lf 111057654333472) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155655) (lf 3473785) (lf 7969786163542802956324) (lf 155655)) (node (lf 88859811120685952419553286) (lf 9150566931048665137180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166948361) (lf 9150666036628746534988) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177933) (lf 675616915288408076) (lf 16175177933) (lf 16175177933))) (node (node (lf 109960827576452) (lf 1116992772206690358) (lf 96764003139632) (lf 109960827576452)) (node (lf 4228243495) (lf 136347495776296) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 1103489670241091596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800679) (lf 6125012668180596998164) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570207763) (lf 1032232) (lf 122052770775120) (lf 5570207763)) (node (lf 105015777091735) (lf 7822338320538517733428) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549304248486510664) (lf 630578719320277000) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3227925) (lf 7010456384819777716246) (lf 3227925) (lf 3227925))) (node (node (lf 120956816408724) (lf 131955086458956) (lf 120956816408724) (lf 120956816408724)) (node (lf 106115691389105) (lf 8855401031261475225664) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 6789167505832317108232) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 792718202181648410) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597575) (lf 13422878792) (lf 1071946878650482724) (lf 1597575)) (node (lf 57728185999399) (lf 981883680853491752) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829979623499) (lf 8412697199984778100822) (lf 58829979623499) (lf 58829979623499)) (node (lf 110620845065368920025317422) (lf 76971182915596) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000834017453136398098442) (lf 1117004867103031372) (lf 909828284765225016) (lf 81000834017453136398098442)) (node (lf 91882494649641645491159056) (lf 819749698637578284) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698569923) (lf 134701180551200) (lf 14698569923) (lf 14698569923)) (node (lf 66527500640313) (lf 999880487445200916) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981059645083369476) (lf 112162266251316) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 1026919679543509044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224209946) (lf 666607517010395144) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277089) (lf 738672806958759958) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 136353804124246) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 9150666030031676768320) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820260004) (lf 855758700689211400) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490133) (lf 91264163037216) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483200005) (lf 16644104312) (lf 8781478932684030279718) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 954873077803057192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920104516) (lf 1117012562812010586) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175186156) (lf 765688909446594572) (lf 16175186156) (lf 16175186156))) (node (node (lf 647199) (lf 136348502573176) (lf 104460584534078) (lf 647199)) (node (lf 12148170899) (lf 8855392013067104190508) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 1103483075184492586) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040449) (lf 6494019607249497178132) (lf 1040449) (lf 1040449))) (node (node (lf 10256632915856606773254) (lf 125356540198966) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288719541) (lf 9150503894947532996662) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810637) (lf 6493947543058389352456) (lf 1810637) (lf 1810637)) (node (lf 3440941) (lf 8781478923887937257494) (lf 3440941) (lf 3440941))) (node (node (lf 12013838499) (lf 16643981418) (lf 12013838499) (lf 12013838499)) (node (lf 125907571875973) (lf 981894678385999944) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857387704486) (lf 909801898499457032) (lf 130857387704486) (lf 130857387704486)) (node (lf 3277151) (lf 107756837699616) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 117656804573224) (lf 999890383721447462) (lf 319495)) (node (lf 97318390243469) (lf 981902372551442472) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1117024657439916144) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 76972793839628) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 136349911810076) (lf 1071967769371164742) (lf 3288473613)) (node (lf 1098979476296319140) (lf 8043600170231632674868) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441748119) (lf 16442327110) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260681) (lf 882786897804951572) (lf 3260681) (lf 3260681))) (node (node (lf 10404368998033136959498) (lf 112163608428616) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104465551409306) (lf 1116992771602710582) (lf 104465551409306) (lf 104465551409306)) (node (lf 14967038111) (lf 738665111048454152) (lf 14967038111) (lf 14967038111)) (node (lf 3244351) (lf 82470352060438) (lf 3244351) (lf 3244351))) (node (node (lf 125906229436579) (lf 8412526031313100505116) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 7896161338824648720460) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738633) (lf 7010429357724455305228) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342697) (lf 130849266335776) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 7969822192339821985828) (lf 286739)) (node (lf 126455045701766) (lf 819749693805658152) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874249) (lf 9150548947436481200212) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 6272586616372495335436) (lf 15906480301) (lf 15906480301))) (node (node (lf 352267) (lf 1035933476472012864) (lf 8781560002974881234992) (lf 352267)) (node (lf 35737416622121) (lf 136347898544168) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 134699570495500) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7453178241490100633620) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 116559775957036) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 8043735278220454035508) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 5534689829625983565832) (lf 14564384969) (lf 14564384969)) (node (lf 3211543) (lf 693636812966674454) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 119860995244116) (lf 1302559) (lf 1302559)) (node (lf 12953518256) (lf 8486484164185122619456) (lf 12953518256) (lf 12953518256)) (node (lf 1876069) (lf 765686710423339016) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 7969876230037792391194) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 14228185172) (lf 792724798580326438) (lf 1335443)) (node (lf 31338833158153) (lf 1026920777309929512) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416455883) (lf 9150566962934502342742) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436235982) (lf 6125057699778824273932) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112711552868493) (lf 1117010364392734806) (lf 101162049650744) (lf 112711552868493)) (node (lf 132504104607889) (lf 8855301941074556616748) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972369477) (lf 1103473179177041956) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905708437688) (lf 6493992585651732906004) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117110136283283) (lf 125356405981236) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813353) (lf 9150666023434607001652) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066907) (lf 5682272789415183171592) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 747680008495218710) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 14630600794) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 8486421118188385828936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 7453367386077380771848) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 909823886718533664) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000343173) (lf 900805696709787676) (lf 882796791798988838) (lf 10000343173)) (node (lf 26941055131685) (lf 1080973869248479272) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 1035953267077333092) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175169712) (lf 792710507210866700) (lf 16175169712) (lf 16175169712))) (node (node (lf 1187975) (lf 98966515908636) (lf 972885277557702724) (lf 1187975)) (node (lf 1466531) (lf 9150548925446248644652) (lf 1466531) (lf 1466531)) (node (lf 9002984002601856041108) (lf 134701986414640) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 792714905257377812) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279781031942) (lf 12214845494) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565532897460) (lf 9150539923744552026166) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832738461) (lf 747672307484590088) (lf 14832738461) (lf 14832738461)) (node (lf 3244337) (lf 882787995034877974) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 16644030584) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 9150611991234194735176) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 1071931485487497224) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375461) (lf 107759119400992) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 136348770959400) (lf 828755796904312874) (lf 1368199)) (node (lf 792728653582860428) (lf 119853881704488) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 1103483072902791176) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 972854491232206860) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 12214255656) (lf 130849266335814) (lf 5435957257)) (node (lf 1098979476296204436) (lf 819754096684089396) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976631447) (lf 134703731245130) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195149) (lf 81370840350740) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 125357748158536) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893667069982) (lf 900825487046672448) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967087321) (lf 8781388844198808289288) (lf 14967087321) (lf 14967087321)) (node (lf 3178821) (lf 999881587628425238) (lf 3178821) (lf 3178821))) (node (node (lf 125906229436549) (lf 819740902544556060) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 8043744298613848326220) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 666609716033650700) (lf 66528037642281) (lf 66528037642281)) (node (lf 3285391) (lf 130849266532384) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 882795692287361060) (lf 1106053)) (node (lf 26940786663461) (lf 1026915279751708712) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 981901275455766612) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574827) (lf 738667307118886924) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1400971) (lf 105562176995392) (lf 8781623053369664536624) (lf 1400971)) (node (lf 62125695672361) (lf 8855247897879028072492) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839151123) (lf 1103489670777962516) (lf 5839151123) (lf 5839151123)) (node (lf 16712130743) (lf 738671705165398036) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 126455380754476) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 954862085505450036) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 6124985639985762959368) (lf 16711885013) (lf 16711885013)) (node (lf 3326231) (lf 828744798566613014) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 131955623329876) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 981890280339488832) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339044) (lf 7969786148149640167432) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244369) (lf 1071941381092065306) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1089541) (lf 14630871130) (lf 7010591501604692099110) (lf 1089541)) (node (lf 57728186064937) (lf 900825483422728232) (lf 57728186064937) (lf 57728186064937)) (node (lf 981897982156300426) (lf 8855473100950141190230) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1974385) (lf 7969732107153134878732) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 126453166194790) (lf 8781560007372927746104) (lf 7527046280383705464964)) (node (lf 1080969475564863632) (lf 9150485875051465343020) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1531272257522515988) (lf 134701180829732) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 7453223277486374420500) (lf 2007277) (lf 2007277))) (node (node (lf 117110136283269) (lf 136351522422836) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279136297) (lf 8043645207327418089526) (lf 66524279136297) (lf 66524279136297)) (node (lf 999920078253801626) (lf 7010438362724686807048) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408169) (lf 792716002487304214) (lf 3408169) (lf 3408169))) (node (node (lf 1297071879269629968) (lf 131956697071716) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 125907571876035) (lf 8043735289215570313288) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808365639) (lf 882780300735184904) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359067) (lf 1071953475719790624) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 1116978478823964700) (lf 91264834388006) (lf 11074117765)) (node (lf 1351106279510458404) (lf 1026932871938015272) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793800333) (lf 1117019159479009382) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 828739304229896204) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 112160655638556) (lf 8781560013969997512772) (lf 1695883)) (node (lf 1387139475112869908) (lf 8855464070661142249516) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775721031) (lf 1103492971728814136) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 8191183112428646236180) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 117660629778496) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261812) (lf 963870384271835190) (lf 136352328261812) (lf 136352328261812)) (node (lf 12913288357382577635406) (lf 909801896485847048) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3391797) (lf 909809593067552790) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 900805692213231644) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 9150620998433449492552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243913) (lf 5534689831825006821388) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506533) (lf 122052099489824) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205138888510980100) (lf 1116991672695062580) (lf 972870984980430890) (lf 9740205138888510980100)) (node (lf 1062946280693858444) (lf 125351439925288) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 134699302060040) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 8781623033578455236620) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 14227767336) (lf 130849266532422) (lf 9731940489)) (node (lf 31339772698647) (lf 8412580087702768582708) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568621101206) (lf 5460866824533992112136) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3162383) (lf 8781559987581718446100) (lf 3162383) (lf 3162383))) (node (node (lf 8043492070650799079562) (lf 136352864600136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 918839885556187200) (lf 12819292319) (lf 12819292319)) (node (lf 1818840) (lf 7010510420318724866056) (lf 1818840) (lf 1818840)) (node (lf 3342661) (lf 765696601867157530) (lf 3342661) (lf 3342661))) (node (node (lf 1026919682161262724) (lf 864776898818342940) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874311) (lf 9150566957436944203852) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807456308923179341512744) (lf 8781316788803793485836) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359091) (lf 747687702794911780) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 765702103586127908) (lf 155653)) (node (lf 56628540203047) (lf 8043744272225569259548) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852101) (lf 8855473095452583051340) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 7231799293808627335180) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 900799099506311300) (lf 963870384875814966) (lf 882802290967740464) (lf 900799099506311300)) (node (lf 3154468903) (lf 1080990361923141672) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1103473177566429196) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 675621313334919188) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 868392) (lf 1071967769371410506) (lf 1543675923)) (node (lf 101717107957927) (lf 8855337974269622157364) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 6493884492663606050824) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 1071938082557460500) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 125358016593996) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 954868682575216704) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 7969741112153366380552) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 84669374922778) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138823) (lf 12080734260) (lf 90166933372964) (lf 1138823)) (node (lf 26940786663433) (lf 864790088797028392) (lf 26940786663433) (lf 26940786663433)) (node (lf 14497161352) (lf 9150666041026793046100) (lf 14497161352) (lf 14497161352)) (node (lf 69826438324327) (lf 882782497342226444) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 80999653353768227677749252) (lf 1117002668079775816) (lf 882806687403638840) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 8412535047308448284716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698602707) (lf 1103472078994309146) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 909808493555613716) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 100067638165556) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 8855419039062914973748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 7231790284410349322248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 6125057705276382412822) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 126458199326806) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 1080969471202246720) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 828737105206640648) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 999889283538255904) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 1138794) (lf 7969822193439333613606) (lf 1409392645)) (node (lf 89464347826477860678582280) (lf 1116998268757737512) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535388921869) (lf 119855224012890) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 747674510937079820) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385035) (lf 1117024658312331376) (lf 999900279326097464) (lf 385035)) (node (lf 12282405043) (lf 7896161321232462676012) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 134701181108260) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826438225983) (lf 6789149498030877360148) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7822230220957683957892) (lf 116560447045686) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11511056563710617616424) (lf 900819989488533558) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14832853197) (lf 675614717875765256) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 828744799506333718) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 136354877866086) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 981894677043822664) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 74773770584072) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162463) (lf 972878680487821344) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1105927) (lf 109960491499560) (lf 91266445082662) (lf 1105927)) (node (lf 130304007577771) (lf 981901273039798312) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472097464460) (lf 1117024657037197418) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007267) (lf 909804095509413900) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 126454307012636) (lf 111056043720774) (lf 1187857)) (node (lf 101716973740181) (lf 1116987274044571692) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 134703328313412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 7453367392674450538516) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (node (lf 12752142490) (lf 1035927978309894198) (lf 12752142490) (lf 12752142490)) (node (lf 14967070927) (lf 7231862342004387381256) (lf 14967070927) (lf 14967070927)) (node (lf 3359031) (lf 909809593470238742) (lf 3359031) (lf 3359031))) (node (node (lf 55528894341157) (lf 6715389547731715719196) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 9150666034429723279432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 6272559594774731063308) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178857) (lf 1071967769371164704) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 792723701350400036) (lf 155659)) (node (lf 88859811120685952352403462) (lf 1116978477548781596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 1080976069211586636) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177901) (lf 675616916899020812) (lf 16175177901) (lf 16175177901))) (node (node (lf 1138699) (lf 1116992772475125814) (lf 1071953475719970864) (lf 1138699)) (node (lf 7449468967) (lf 8456585256) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540220432) (lf 1103492968776024076) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8523800663) (lf 6272586620770541846548) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 98967589650476) (lf 130849266532432) (lf 1812127763)) (node (lf 135802505339063) (lf 9150503893848021368884) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564384981) (lf 7453115184498247565320) (lf 14564384981) (lf 14564384981)) (node (lf 3277077) (lf 693636811356061718) (lf 3277077) (lf 3277077))) (node (node (lf 120956816408716) (lf 136353133035596) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953567416) (lf 9150548936441364922432) (lf 12953567416) (lf 12953567416)) (node (lf 15504007363) (lf 765686708141637640) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 7453313352777456877594) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204363) (lf 13422911560) (lf 6789167522324991524902) (lf 1204363)) (node (lf 57727112241161) (lf 1080962874132037672) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979639883) (lf 8486484176279750525014) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361578709332299202606) (lf 972854491231813644) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 86321394720901) (lf 1035944471856726100) (lf 101160439038008) (lf 86321394720901)) (node (lf 106114751766673) (lf 7379562415175108132908) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 134702522892320) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543862660726840) (lf 81370840039444) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10182981059645553156100) (lf 116560312827956) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076653868811560468630) (lf 1035926878798266420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 7969660047360073564168) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326241) (lf 738672809240461334) (lf 3326241) (lf 3326241))) (node (node (lf 14966579355) (lf 14362329174) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 1080969472141819968) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099004218327990436) (lf 7453340364479616499720) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539285) (lf 91266444738592) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630683653) (lf 16644137080) (lf 855775193363628070) (lf 4630683653)) (node (lf 11611234467) (lf 981894675969933352) (lf 11611234467) (lf 11611234467)) (node (lf 1495237412451287052) (lf 1035953265735155812) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507124990128) (lf 7010555458514021908492) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647215) (lf 136348771008632) (lf 104460584615998) (lf 647215)) (node (lf 1499315) (lf 9150539918246993887276) (lf 1499315) (lf 1499315)) (node (lf 121510330671253) (lf 1103483075587145776) (lf 121510330671253) (lf 121510330671253)) (node (lf 991345) (lf 7453250299084138692628) (lf 991345) (lf 991345))) (node (node (lf 10256777031044682629126) (lf 126456051843126) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136901614297269) (lf 918834387998048310) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810589) (lf 7453178234893030866952) (lf 1810589) (lf 1810589)) (node (lf 3457325) (lf 855766397270605846) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 1032298) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 8486529204579442917448) (lf 125908377247941) (lf 125908377247941)) (node (lf 135255434215590) (lf 972852292208951304) (lf 135255434215590) (lf 135255434215590)) (node (lf 3318163) (lf 107757508788256) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 125353654517800) (lf 1071947978162110502) (lf 581639)) (node (lf 130304007577765) (lf 1026938369496236072) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 1103458883646619656) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 1071933684510670860) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 10470015004) (lf 118753162035270) (lf 5435957261)) (node (lf 1098979476296319124) (lf 8412535051706494795828) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804653084887) (lf 134704670638150) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293449) (lf 909808493555925012) (lf 3293449) (lf 3293449))) (node (node (lf 87421711769747) (lf 116561655005256) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564735) (lf 8043681241621995257920) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 7969732104954111623176) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309887) (lf 1071939182068891670) (lf 3309887) (lf 3309887))) (node (node (lf 99517413499013) (lf 8486313007608072929308) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 8043735291414593568844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738601) (lf 7231790286609372577804) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359083) (lf 118754235842592) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 828752498369429540) (lf 548883)) (node (lf 1035927981061849222) (lf 864785690750451752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 963886876946251860) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080994217999302828) (lf 6789095450437302304780) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 614411) (lf 1035933476740448320) (lf 96764003221552) (lf 614411)) (node (lf 62126769446959) (lf 6715425585324827770924) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 1103512759985618956) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 693635711844433940) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 117659287601196) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 8412670159695316156468) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885015) (lf 5682263782215928414216) (lf 16711885015) (lf 16711885015)) (node (lf 3227927) (lf 8781343815899115896854) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 125358553464916) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 981890278997311552) (lf 1597507) (lf 1597507)) (node (lf 57731139264581) (lf 8781415865796572561416) (lf 57731139264581) (lf 57731139264581)) (node (lf 3490125) (lf 882790196339834906) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 14228217940) (lf 7969786164642314584102) (lf 1597587)) (node (lf 57728185999397) (lf 1080963973643681832) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410282221763) (lf 981902374967394390) (lf 120410282221763) (lf 120410282221763)) (node (lf 16108085454) (lf 7231862344203410636812) (lf 16108085454) (lf 16108085454))) (node (node (lf 112711552966797) (lf 1117012563684425818) (lf 1071957873766481976) (lf 112711552966797)) (node (lf 105564995944592) (lf 9150449846254446313516) (lf 105564995944592) (lf 105564995944592)) (node (lf 46734814781461) (lf 1103478676735262756) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521802424) (lf 6789140490831622602772) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 99516339626117) (lf 126455917625396) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136309) (lf 1080962875072053300) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245001371) (lf 6124994647185017716744) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 765694407004733462) (lf 3260711) (lf 3260711))) (node (node (lf 10625612834976808796176) (lf 131956025983066) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926681079912863791333380) (lf 918844282260521032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 882780299124572168) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178841) (lf 96762392346656) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074084997) (lf 954848892238331932) (lf 7969876236634862157862) (lf 11074084997)) (node (lf 26941055131661) (lf 1117002666804314152) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 9150666049822886068324) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 8781442889593360089100) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 100066027552796) (lf 999906875724578884) (lf 1302673)) (node (lf 1466515) (lf 963864886713696300) (lf 1466515) (lf 1466515)) (node (lf 9003002017000365523092) (lf 1103486374658949176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 828743699994705940) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488019) (lf 109964048269376) (lf 100615985488019) (lf 100615985488019)) (node (lf 1116998273120780468) (lf 954863185017077814) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826911) (lf 792708304429383688) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 7453367393773962166294) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 774704900767809564) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167502018) (lf 1026930674659786824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498697) (lf 972852293282758664) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391845) (lf 111055641034784) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122313) (lf 1116987274916986924) (lf 93463857643562) (lf 1122313)) (node (lf 1062946280693907620) (lf 1117012562409111592) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214727) (lf 1103489669972656136) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 76972793921548) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 12885426216) (lf 118754235842630) (lf 3288604689)) (node (lf 1499191) (lf 7379562419573154644020) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101266) (lf 16442523728) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3244301) (lf 909808493958610964) (lf 3244301) (lf 3244301))) (node (node (lf 14698127515) (lf 126457259802696) (lf 14698127515) (lf 14698127515)) (node (lf 12953575607) (lf 7896125303430559924288) (lf 12953575607) (lf 12953575607)) (node (lf 14899970264) (lf 6272640657369000624136) (lf 14899970264) (lf 14899970264)) (node (lf 3195205) (lf 1071939182069088278) (lf 3195205) (lf 3195205))) (node (node (lf 810742502000967812) (lf 8486367050803601473564) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259987013) (lf 8486466156383682871372) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 7969660049559096819724) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309935) (lf 6494001601647080685604) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 10470121500) (lf 7969876235535350530084) (lf 1138821)) (node (lf 31338833174565) (lf 1080958476085461032) (lf 31338833174565) (lf 31338833174565)) (node (lf 14497161412) (lf 8855473099850629562452) (lf 14497161412) (lf 14497161412)) (node (lf 69826572574823) (lf 747674506507845644) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1663115) (lf 105562445430848) (lf 1071953475720249392) (lf 1663115)) (node (lf 62126769446957) (lf 810742499382820908) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 134700107169812) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 747678904554356756) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 11543593004) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 8043744285419708792884) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762026697) (lf 6272559592575707807752) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162395) (lf 82468069965846) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 136353669906516) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 8855464081656258527296) (lf 13624713411) (lf 13624713411)) (node (lf 13134550210374361710628) (lf 792708308187611144) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260753) (lf 8781559990880253329434) (lf 3260753) (lf 3260753)))) (node (node (node (lf 872488965) (lf 15301959780) (lf 7231952430489609371686) (lf 872488965)) (node (lf 57727649128457) (lf 981890277923356712) (lf 57727649128457) (lf 57727649128457)) (node (lf 981896882577490058) (lf 1080981565830152278) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856913489) (lf 738667311682322444) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046286980976582794) (lf 1080990363735162982) (lf 101162049732664) (lf 7527046286980976582794)) (node (lf 131954281685136) (lf 900814491930394668) (lf 131954281685136) (lf 131954281685136)) (node (lf 12544182333624451366932) (lf 1103492970386636836) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007261) (lf 738671708118220820) (lf 2007261) (lf 2007261))) (node (node (lf 810733704834072708) (lf 12080627764) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953542185) (lf 9150449851752004452406) (lf 35737953542185) (lf 35737953542185)) (node (lf 990912328639266970) (lf 675614715594063880) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457321) (lf 792716003158392854) (lf 3457321) (lf 3457321))) (node (node (lf 1297071879269613584) (lf 136354743648356) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 117111747289283) (lf 8486457146985404858440) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 909801896486158344) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 882806686598234144) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 94567328481320) (lf 999890383050162214) (lf 13221601413)) (node (lf 1351104630041640972) (lf 1080976068271767592) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886822541) (lf 126452293779558) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 855760899712466956) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 116558702215196) (lf 972885277557784644) (lf 1302663)) (node (lf 11363446580124630417428) (lf 1026915281496997932) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232775720983) (lf 134702523088952) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 828743702276407316) (lf 3260675) (lf 3260675))) (node (node (lf 963857191810515078) (lf 119859653066816) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819259547) (lf 9150566945342316298294) (lf 12819259547) (lf 12819259547)) (node (lf 12913148743045081579550) (lf 74773770272776) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3424565) (lf 82468741365782) (lf 3424565) (lf 3424565))) (node (node (lf 55528894275619) (lf 1026906483658653724) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172895966150788) (lf 1035937873914544200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243881) (lf 5682263784414951669772) (lf 62129454243881) (lf 62129454243881)) (node (lf 3539301) (lf 6979895328) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760605864921497911300) (lf 1116991672963498036) (lf 828759095439196208) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 1080989262411497512) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1103463281961631756) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 999876090070286348) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 14362001448) (lf 999910174259544138) (lf 11879456909)) (node (lf 34638307581975) (lf 9150449850652492824628) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951382) (lf 5534653800828964536328) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211535) (lf 999880487445594132) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 13422805064) (lf 1286173) (lf 1286173)) (node (lf 105565935550622) (lf 7896161332227578953792) (lf 105565935550622) (lf 105565935550622)) (node (lf 1802456) (lf 7231871349203642138632) (lf 1802456) (lf 1802456)) (node (lf 3162439) (lf 828746997589868570) (lf 3162439) (lf 3162439))) (node (node (lf 1026919682631049348) (lf 9150485866255372320796) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453641) (lf 981896877409255500) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487591464) (lf 675616912067182604) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424627) (lf 7453232293481722200100) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 6789194542823244169252) (lf 286725)) (node (lf 88858040197222780681601030) (lf 9150548916650155622428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 1080976068272013388) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630361895557480490) (lf 675616914617319436) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 109960357789828) (lf 1026920779659116598) (lf 96762392526896) (lf 109960357789828)) (node (lf 4228243499) (lf 1117019159478976552) (lf 4228243499) (lf 4228243499)) (node (lf 62127843418185) (lf 1103478675124649996) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 675621314945531924) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 16107044904) (lf 118754235842640) (lf 1812111379)) (node (lf 101717107957911) (lf 9150485879449511854132) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 7010393326728413020168) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178773) (lf 6493947550754970746902) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 126457528238156) (lf 86322065875085) (lf 86322065875085)) (node (lf 35737953509409) (lf 8043744292016778559552) (lf 35737953509409) (lf 35737953509409)) (node (lf 15504023779) (lf 747672311913824264) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 1071941381091754010) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204359) (lf 12214919222) (lf 972867686445547556) (lf 1204359)) (node (lf 57727649128487) (lf 918833285130780712) (lf 57727649128487) (lf 57727649128487)) (node (lf 118760746287240) (lf 1080980467258097748) (lf 118760746287240) (lf 118760746287240)) (node (lf 61030076833839) (lf 76970511826956) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000833945388945089052676) (lf 109960491941960) (lf 882806689014251576) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 8855256905078282829868) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 1103483074110750746) (lf 14430134467) (lf 14430134467)) (node (lf 8121032793) (lf 81369229426708) (lf 8121032793) (lf 8121032793))) (node (node (lf 10182836931262867980292) (lf 105565196386356) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 9150566944242804670516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 666607516339306504) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211553) (lf 6789140491931134230550) (lf 3211553) (lf 3211553))) (node (node (lf 6375858207) (lf 14362165334) (lf 6375858207) (lf 6375858207)) (node (lf 1017928978064244931) (lf 1116998268758081600) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 130307497435301) (lf 8781478916191355863048) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424597) (lf 792724797103849504) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 16107233392) (lf 8191183122324250886182) (lf 2483134469)) (node (lf 1400875) (lf 105561572507688) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9150666044325327929434) (lf 42336231399437) (lf 42336231399437)) (node (lf 7583965233) (lf 8781397853597086302220) (lf 7583965233) (lf 7583965233))) (node (node (lf 385031) (lf 131950456062064) (lf 1071957873766760504) (lf 385031)) (node (lf 1482931) (lf 8043735273822407524396) (lf 1482931) (lf 1482931)) (node (lf 117112149942421) (lf 1103483074916057126) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040505) (lf 8191102047635353419796) (lf 1040505) (lf 1040505))) (node (node (lf 954862087519248516) (lf 117659958689846) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11511308765289750364200) (lf 7822338321638029361206) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14832853149) (lf 693629111553441800) (lf 14832853149) (lf 14832853149)) (node (lf 3326251) (lf 828744800177422358) (lf 3326251) (lf 3326251))) (node (node (lf 11208532131) (lf 15436071014) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 8855419050058031251528) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 1071931485487415304) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211615) (lf 101162049536032) (lf 3211615) (lf 3211615)))) (node (node (node (lf 73735) (lf 112159514787880) (lf 1071947978161913894) (lf 73735)) (node (lf 95119232770189) (lf 1026937269984591912) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 131949851967594) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 76971183226892) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 10469851164) (lf 999910174259494982) (lf 1140957193)) (node (lf 99517816152213) (lf 7084369478396991160372) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511405016791359471638) (lf 134703328395332) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211529) (lf 882786896194338836) (lf 3211529) (lf 3211529))) (node (node (lf 10404098780955983101962) (lf 136352327729216) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12752076954) (lf 100064014712886) (lf 12752076954) (lf 12752076954)) (node (lf 14967070879) (lf 738665110377365512) (lf 14967070879) (lf 14967070879)) (node (lf 3227961) (lf 909809595080851478) (lf 3227961) (lf 3227961))) (node (node (lf 99517413499043) (lf 8412490002516081475612) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 1080973870188331080) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 6493920523659648335884) (lf 62129454227529) (lf 62129454227529)) (node (lf 3228009) (lf 118753162035232) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286731) (lf 3539321) (lf 7010591500505180471332) (lf 286731)) (node (lf 127005875298467) (lf 9150666010240467468316) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333810761) (lf 1117004866230616140) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676941) (lf 6051225687487578062860) (lf 15906676941) (lf 15906676941))) (node (node (lf 106507) (lf 900825487650652224) (lf 909823887121399856) (lf 106507)) (node (lf 7449600047) (lf 1117024657037197352) (lf 7449600047) (lf 7449600047)) (node (lf 12396716465226540187664) (lf 134699570298892) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523800631) (lf 6789095454835348815892) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 109962706092076) (lf 999917871512141912) (lf 10134659219)) (node (lf 101717107859607) (lf 918833288486420532) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764553) (lf 8190984947447971807240) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326229) (lf 7969687076654419230742) (lf 3326229) (lf 3326229))) (node (node (lf 990878240020267148) (lf 13691240524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953567408) (lf 963875881829974080) (lf 12953567408) (lf 12953567408)) (node (lf 15504007331) (lf 7453250292487068925960) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 8191210137324945391642) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335435) (lf 13691314252) (lf 765703203097755686) (lf 1335435)) (node (lf 26940786647049) (lf 98964502642728) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 981902373625217110) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058063) (lf 999876089398689804) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95118293082253) (lf 1117009264881107028) (lf 972878680487936056) (lf 95118293082253)) (node (lf 132504104607917) (lf 8043645201829859950636) (lf 132504104607917) (lf 132504104607917)) (node (lf 8043744303020015894674) (lf 134703328296992) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775325369) (lf 6125057704176870785044) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99516339626131) (lf 117659824472116) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 1116991671688314932) (lf 1515577) (lf 1515577)) (node (lf 122610379350219) (lf 8191020976244990836744) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 6789149499130388987926) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 125358956118106) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 1116998269160849472) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 855758702970912776) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 882802288551657504) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 1106046) (lf 855775195645329446) (lf 4630814725)) (node (lf 94569476931722) (lf 1026930672914726952) (lf 94569476931722) (lf 94569476931722)) (node (lf 1495239061920055308) (lf 8855473108646722584676) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507124990128) (lf 792710505600253964) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 81605370723245044590002182) (lf 10469310492) (lf 972881980096708670) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 954857687458938924) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406084) (lf 1103489672657010736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991297) (lf 765693307493105684) (lf 991297) (lf 991297))) (node (node (lf 10256777044238822162438) (lf 131953610063926) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136902151184567) (lf 7896161326730020814902) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804045) (lf 693629114774667272) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 8191210135125922136086) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 136355548954736) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 1026930673317609544) (lf 117111747289221) (lf 117111747289221)) (node (lf 135255904018598) (lf 999873890375827464) (lf 135255904018598) (lf 135255904018598)) (node (lf 3342687) (lf 972885277557686304) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122439) (lf 126453166161960) (lf 792726997603581994) (lf 1122439)) (node (lf 130304007577741) (lf 1080981565829988392) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 1103472077786349576) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 909804097522712588) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 11543085096) (lf 122052099571782) (lf 2214731785)) (node (lf 9002839869819446395028) (lf 8855256909476329340980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 16442523718) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326217) (lf 81369229738004) (lf 3326217) (lf 3326217))) (node (node (lf 10671595675) (lf 117661166649416) (lf 10671595675) (lf 10671595675)) (node (lf 35738356211759) (lf 8855337980866691924032) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245099679) (lf 8191093033839028895752) (lf 122610245099679) (lf 122610245099679)) (node (lf 3350935) (lf 972859989864153110) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 810733703289798684) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 9150539935839179931724) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 666609715362562060) (lf 57731139051561) (lf 57731139051561)) (node (lf 3441003) (lf 1071975465952673824) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 855774093852000292) (lf 548899)) (node (lf 126456052375686) (lf 954857684640038952) (lf 126456052375686) (lf 126456052375686)) (node (lf 99135754527527676485877828) (lf 981901274113589332) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 693631313126834188) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 1116998269764829248) (lf 1071953475720052784) (lf 1155211)) (node (lf 35737416605737) (lf 7084360466799689891884) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 1103472078591655956) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 7969687075554907602964) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 119858310889516) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 8855392017465150701620) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043081) (lf 666607513789169672) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277079) (lf 738672804677025814) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 8855419045659984740416) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 6789194527430081380360) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 84667764621338) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 14362402902) (lf 792724800862027814) (lf 1597603)) (node (lf 57727112224777) (lf 1116992771199516712) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043708269824413548682) (lf 1026938369899003990) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131957436235982) (lf 738667309400621068) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 6346382602072256233604) (lf 1080989264223535204) (lf 909828285167910968) (lf 6346382602072256233604)) (node (lf 131954281685164) (lf 864785694911365164) (lf 131954281685164) (lf 131954281685164)) (node (lf 48933972254741) (lf 1103483074781839396) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 7231862348601457147924) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108525670533) (lf 12080463924) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558569) (lf 1116991672091082804) (lf 35737953558569) (lf 35737953558569)) (node (lf 999920078253867210) (lf 6272568599774962565128) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309863) (lf 6789194535126662774806) (lf 3309863) (lf 3309863))) (node (node (lf 1297054836638056464) (lf 136354072559706) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 97926681115943860034904068) (lf 9150503904843137646664) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 7969876220142187741192) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227993) (lf 972874282441244704) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221568645) (lf 1026906486276390940) (lf 882796793409601574) (lf 13221568645)) (node (lf 24741897609229) (lf 109959619084328) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 1080989263351119972) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 828739302619283468) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 105563585773596) (lf 107759119417412) (lf 1695889)) (node (lf 1482805) (lf 9150566939844758159404) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 1103489673193881656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 7453313349478921994260) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 112163071557696) (lf 118209782145171) (lf 118209782145171)) (node (lf 136351858475188) (lf 8043744286519220420662) (lf 136351858475188) (lf 136351858475188)) (node (lf 69825364451415) (lf 828737101985218568) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326257) (lf 882787995705966614) (lf 3326257) (lf 3326257))) (node (node (lf 15235113123) (lf 810733698323644444) (lf 15235113123) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 1035937872572366920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498665) (lf 999873891047030792) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424613) (lf 5369282592) (lf 3424613) (lf 3424613)))) (node (node (node (lf 40134926016521) (lf 819754097288069172) (lf 93465468256298) (lf 40134926016521)) (node (lf 1062946280693907596) (lf 119855223881768) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 134699301781512) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 1071933684510752780) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5436088337) (lf 13422362664) (lf 1071975465952673862) (lf 5436088337)) (node (lf 34638441930791) (lf 7527136372163099492404) (lf 34638441930791) (lf 34638441930791)) (node (lf 999917878962176150) (lf 134704670769240) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3260685) (lf 8191264177221939052564) (lf 3260685) (lf 3260685))) (node (node (lf 14698143899) (lf 13422641224) (lf 14698143899) (lf 14698143899)) (node (lf 12953575583) (lf 8043699256020504772672) (lf 12953575583) (lf 12953575583)) (node (lf 14899970264) (lf 6494001586253917896712) (lf 14899970264) (lf 14899970264)) (node (lf 3227973) (lf 738675003700281370) (lf 3227973) (lf 3227973))) (node (node (lf 1026919682631049378) (lf 864776897476165660) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 40136939708425) (lf 9150548943038434689100) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 8191020978444014092300) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342703) (lf 6789149506826970382372) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 1105960) (lf 882795693897973796) (lf 1204357)) (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 118760746287240) (lf 1035944470984310868) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129856897103) (lf 765688905285763084) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1155085) (lf 918844284475113544) (lf 855785088968278072) (lf 1155085)) (node (lf 62125695672337) (lf 7084369473998944649260) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698586323) (lf 134700107366420) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 765693303332274196) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 131952938975276) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 8855401024664405458996) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885001) (lf 6493920521460625080328) (lf 16711885001) (lf 16711885001)) (node (lf 3195163) (lf 82468741054486) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 14228111444) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 1026926276613275712) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 7231952413996934955016) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293521) (lf 84669375315994) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409359877) (lf 15436144742) (lf 828753595599355942) (lf 1409359877)) (node (lf 57728185999369) (lf 1026926274868150312) (lf 57728185999369) (lf 57728185999369)) (node (lf 981897982089117834) (lf 117656200757334) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856913457) (lf 6494001588452941152268) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046286980775231620) (lf 1117019160754192486) (lf 1071957873766563896) (lf 7527046286980775231620)) (node (lf 1466419) (lf 8412634126500250615852) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 134701180911652) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 7969732111551181389844) (lf 1941725) (lf 1941725))) (node (node (lf 954848892909928580) (lf 105565330604086) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023605) (lf 7527172402059630149686) (lf 66524816023605) (lf 66524816023605)) (node (lf 999919527894007962) (lf 7453160220494521352200) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522857) (lf 7969786155846221561878) (lf 3522857) (lf 3522857))) (node (node (lf 1335331) (lf 15301853284) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 9150539933640156676168) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 74772159971336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440987) (lf 101159767834656) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 98965375057960) (lf 91266445000742) (lf 11074183301)) (node (lf 1351106279510409228) (lf 1117004865827602472) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062970472097464516) (lf 9150666050922397696102) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 679987) (lf 855760901994168332) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 117658213859356) (lf 107759119499332) (lf 1695879)) (node (lf 1387137825643986964) (lf 94566456573996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106488855) (lf 1103503966845255736) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 7453340371076686266388) (lf 3318163) (lf 3318163))) (node (node (lf 963870385950048390) (lf 125357211287616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819194011) (lf 981884782781349942) (lf 12819194011) (lf 12819194011)) (node (lf 12913288357382577569822) (lf 6125057697579801018376) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3473717) (lf 972859988790263830) (lf 3473717) (lf 3473717))) (node (node (lf 29140078370853) (lf 1116978477548240924) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167501956) (lf 1080973869248757832) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755017) (lf 666609712812425228) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359079) (lf 130849266253856) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740205152083120300038) (lf 98965107228724) (lf 855780690921766960) (lf 9740205152083120300038)) (node (lf 3288719399) (lf 1117018059967332392) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 1103466580496564236) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 1071933684510949388) (lf 2007221) (lf 2007221))) (node (node (lf 11879456905) (lf 14630469672) (lf 111057654382666) (lf 11879456905)) (node (lf 65424633159703) (lf 864790092957876276) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 5682227753418909384712) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 81370840432660) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 116561923440716) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 8043735284817523802176) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 747672309632122888) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 84667093221402) (lf 3211591) (lf 3211591))) (node (node (lf 1368103) (lf 900805695837372444) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1026932872340865100) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205353373736) (lf 6124994649384040972300) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506547) (lf 7969741127546529169444) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 792723699068698660) (lf 548869)) (node (lf 88859811084653856798556166) (lf 963856090620674076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 112158642618444) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177957) (lf 7453160222693544607756) (lf 16175177957) (lf 16175177957))) (node (node (lf 109960827576454) (lf 1026920779927552054) (lf 972874282441424944) (lf 109960827576454)) (node (lf 7449468971) (lf 126452293746728) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 1103483073171226636) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147447) (lf 6051225691885624573972) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 16643981352) (lf 1071975465952673872) (lf 3422724115)) (node (lf 105015777091751) (lf 900818889976905780) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549287205854937160) (lf 7231754255613330292744) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3195157) (lf 6789095455934860443670) (lf 3195157) (lf 3195157))) (node (node (lf 86321998758028) (lf 13691076684) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362477601) (lf 963875880487796800) (lf 4362477601) (lf 4362477601)) (node (lf 15369789635) (lf 8781397851398063046664) (lf 15369789635) (lf 15369789635)) (node (lf 3408201) (lf 6789149501329412243482) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335431) (lf 12886040640) (lf 999889284209819684) (lf 1335431)) (node (lf 31338833174537) (lf 954862082686615592) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 1117009264277127252) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 909804095509102604) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81000834017446539126980612) (lf 1026932874555457612) (lf 8781532985775163473976) (lf 81000834017446539126980612)) (node (lf 91882494649641645491191824) (lf 9150404810258172526636) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134419) (lf 134700509741082) (lf 14430134419) (lf 14430134419)) (node (lf 8121032761) (lf 972858889278324756) (lf 8121032761) (lf 8121032761))) (node (node (lf 10182981046450943836164) (lf 109963242962996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 981883683269722164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275482) (lf 7453151213295266594824) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244321) (lf 7010501420816051503126) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 131955757547606) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 105561572851776) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 7231979435594699227144) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473749) (lf 828753594659684384) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630618117) (lf 16107266160) (lf 828753597881057318) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 918844280247222312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388872717) (lf 1080983765792981082) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107185) (lf 7453250294686092181516) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 385055) (lf 131950724497520) (lf 104458973921342) (lf 385055)) (node (lf 12148170915) (lf 8412670155297269645356) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237829) (lf 134701315325990) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040497) (lf 747678908983590932) (lf 1040497) (lf 1040497))) (node (node (lf 1237015) (lf 119858981978166) (lf 1237015) (lf 1237015)) (node (lf 11511308769138242404392) (lf 8855355989767643299894) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810645) (lf 6272586614173472079880) (lf 1810645) (lf 1810645)) (node (lf 3391789) (lf 828744801788035094) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 16107044970) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853765) (lf 9150566955237920948296) (lf 117111478853765) (lf 117111478853765)) (node (lf 135255904018658) (lf 8191264170624869285896) (lf 135255904018658) (lf 135255904018658)) (node (lf 3244383) (lf 104460584468512) (lf 3244383) (lf 3244383)))) (node (node (node (lf 188423) (lf 116557561364520) (lf 972868785957175334) (lf 188423)) (node (lf 130303739125925) (lf 116556688949288) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097415308) (lf 136347898544234) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007219) (lf 999876089399001100) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 131951865233436) (lf 111057654333510) (lf 2214731789)) (node (lf 101716973625493) (lf 7527091336166825705524) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 134703328591940) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227913) (lf 7969876226739257507860) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 12885934144) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11946770586) (lf 1080963974583681078) (lf 11946770586) (lf 11946770586)) (node (lf 14967038159) (lf 7453223270889304653832) (lf 14967038159) (lf 14967038159)) (node (lf 3277113) (lf 972859988790345750) (lf 3277113) (lf 3277113))) (node (node (lf 125905692565667) (lf 774704906270769180) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 1117002667207360584) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 6789068428839538032652) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309929) (lf 6979977248) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548875) (lf 3187075) (lf 828752496087728164) (lf 548875)) (node (lf 100066766635142) (lf 1116978477951549468) (lf 100066766635142) (lf 100066766635142)) (node (lf 48933703852041) (lf 8043744303011894837332) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 6125012663782550487052) (lf 15906676909) (lf 15906676909))) (node (node (lf 221195) (lf 963875882433953856) (lf 909823888732012592) (lf 221195)) (node (lf 1450033) (lf 131949851967528) (lf 1450033) (lf 1450033)) (node (lf 12396716465226405969936) (lf 1103503963892465676) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986798679) (lf 693635711173345300) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 112161729380396) (lf 1071975465952804952) (lf 10403094675)) (node (lf 135802102669479) (lf 7896161325630509187124) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 630578721601978376) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162391) (lf 8191048005539336503318) (lf 3162391) (lf 3162391))) (node (node (lf 120956816359564) (lf 117661971955796) (lf 120956816359564) (lf 120956816359564)) (node (lf 106115624272048) (lf 8412697187890150195264) (lf 106115624272048) (lf 106115624272048)) (node (lf 1035953273856082082) (lf 8191120055436793167880) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375437) (lf 882790194058133530) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597579) (lf 13691347020) (lf 6789194543922755797030) (lf 1597579)) (node (lf 57727649128485) (lf 918834384642424872) (lf 57727649128485) (lf 57727649128485)) (node (lf 113813212455107) (lf 8855419057754612645974) (lf 113813212455107) (lf 113813212455107)) (node (lf 16108085478) (lf 76972793528332) (lf 16108085478) (lf 16108085478))) (node (node (lf 112710479126669) (lf 1117009265149542484) (lf 999900278654812216) (lf 112710479126669)) (node (lf 132503030833297) (lf 8412580083304722071596) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 16442523680) (lf 1744981) (lf 1744981)) (node (lf 136905708437720) (lf 6272631656766815633428) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117108525670547) (lf 119858847760436) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558581) (lf 98964503085108) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610245066955) (lf 666607518621007880) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 747680006213517334) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 126458467762266) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 8043699260418551283784) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820014244) (lf 882780298453483528) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424599) (lf 96761721258016) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9463472261) (lf 85771235426332) (lf 882796791127900198) (lf 9463472261)) (node (lf 1417261) (lf 1035937872303685672) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 9150621013826612281444) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175186096) (lf 7969786150348663422988) (lf 16175186096) (lf 16175186096))) (node (node (lf 1187979) (lf 94568469331996) (lf 107757508804676) (lf 1187979)) (node (lf 12282388627) (lf 8043744281021662281772) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 134701986218032) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 925761) (lf 7453277320681902964756) (lf 925761) (lf 925761))) (node (node (lf 10256777044239291965446) (lf 136351656640566) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136902151184565) (lf 8043735279319965663286) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832803997) (lf 8191047997842755108872) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 855766399552307222) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 16107159664) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 8855464086054305038408) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 74773770665992) (lf 62129454243941) (lf 62129454243941)) (node (lf 3514795) (lf 999906875724562464) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 131950724382760) (lf 792726999885283370) (lf 1237127)) (node (lf 130303739076749) (lf 1117010363385823272) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 1103478674856214536) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 8781559983183671934988) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 12080021544) (lf 6979977286) (lf 3288473609)) (node (lf 1098977826827436180) (lf 9150404814656219037748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415255) (lf 134703731048522) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178765) (lf 972858889278636052) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 119860189937736) (lf 10537361555) (lf 10537361555)) (node (lf 69823350956087) (lf 9150485886046581620800) (lf 69823350956087) (lf 69823350956087)) (node (lf 1004422578034032798) (lf 738665112659066888) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3547567) (lf 8781623039076013375510) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565637) (lf 8486322014807327686684) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 954875279644983372) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 7453151215494289850380) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457387) (lf 122052770775072) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922887) (lf 882795691616272420) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 981879282806915112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527523827993837576) (lf 9150566961834990714964) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129856929895) (lf 7453178237092054122508) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269899) (lf 1116998270033264704) (lf 972874283515314224) (lf 1269899)) (node (lf 26941055115281) (lf 7822230229749414133804) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107619411) (lf 1103483073708097556) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 693635713455046676) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 125355869110316) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 9150539922645040398388) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368585) (lf 6051198663690790535176) (lf 14564368585) (lf 14564368585)) (node (lf 3293463) (lf 792716001010778134) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 14227947604) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 9150566950839874437184) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 792708305905909768) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211601) (lf 84669375234074) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 14362001419) (lf 8781442903887011250214) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 100064014286888) (lf 31339370061833) (lf 31339370061833)) (node (lf 927853687049044106) (lf 1035945569153761366) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040902862) (lf 7453223273088327909388) (lf 16040902862) (lf 16040902862))) (node (node (lf 7526974222789667537028) (lf 1117018061242564708) (lf 909828286778523704) (lf 7526974222789667537028)) (node (lf 131953275011216) (lf 8486403088396713525292) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531272257522516036) (lf 1103489671851704356) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905573990584) (lf 738671707447132180) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 117110136348821) (lf 131953475846196) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524816023607) (lf 7527136373262611120182) (lf 66524816023607) (lf 66524816023607)) (node (lf 999920078253867162) (lf 6789077433839769534472) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326247) (lf 7231916392896497319958) (lf 3326247) (lf 3326247))) (node (node (lf 10625612834976808796176) (lf 14630764634) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111478853827) (lf 7896161336625625464904) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 8191237149027105013768) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277145) (lf 96764002959392) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 1035913685531148316) (lf 909818389160575014) (lf 10000375941)) (node (lf 26941055082509) (lf 954875276826345512) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 1117018060370149476) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 8191183108030599725068) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 109961632350236) (lf 1071964470836248644) (lf 1302667)) (node (lf 1387139475112869924) (lf 981879285223211052) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1761367) (lf 134702523007032) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 828743700665794580) (lf 3227907) (lf 3227907))) (node (node (lf 118209782210711) (lf 116561118134336) (lf 118209782210711) (lf 118209782210711)) (node (lf 136352328261814) (lf 9150548930943806783542) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364418591) (lf 74771488571400) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375413) (lf 882787997316579350) (lf 3375413) (lf 3375413))) (node (node (lf 8338730055520019054755) (lf 819740897712603164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 8855473093253559795784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 1071931485487693832) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457381) (lf 118753161953312) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740061023700435124228) (lf 819754097556504628) (lf 93465468338218) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 1035953265466703912) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731147) (lf 134699301863432) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 972854492306014220) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 13690830888) (lf 122052770775110) (lf 5436219409)) (node (lf 34638441930775) (lf 8043645206227906461748) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108004270019068054) (lf 134706147213416) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326221) (lf 909808495569223700) (lf 3326221) (lf 3326221))) (node (node (lf 14698111123) (lf 131954818023496) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372703) (lf 9150503900445091135552) (lf 106115691372703) (lf 106115691372703)) (node (lf 1818844) (lf 6789149491433807593480) (lf 1818844) (lf 1818844)) (node (lf 3260741) (lf 747682203089240090) (lf 3260741) (lf 3260741))) (node (node (lf 1026915284114751620) (lf 9150449837458353291292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 963882478899740748) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751488355205487820840) (lf 666609717644263436) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3482023) (lf 7010510435711887654948) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 1138728) (lf 90165322760228) (lf 1335429)) (node (lf 57727112241189) (lf 94566456066088) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490487432) (lf 1117009263874359380) (lf 13490487432) (lf 13490487432)) (node (lf 62129856897071) (lf 792710503452639244) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 24740957888517) (lf 1035937874786959432) (lf 855785091249979448) (lf 24740957888517)) (node (lf 62126769446953) (lf 7379517379178834346028) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916739) (lf 1103483073842315286) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 828743699054985236) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 136350985551916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 963869284760207412) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117012018962530504) (lf 6789068426640514777096) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3244315) (lf 82470351667222) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 119861129461846) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 8855473088855513284672) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 828737102924939272) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342673) (lf 972862188887408666) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 15435874315) (lf 7453313359374526644262) (lf 2483101701)) (node (lf 89464347826477860678582308) (lf 1035933474257109032) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1679437) (lf 1080981566769725526) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 6789149493632830849036) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385041) (lf 136348770959466) (lf 972878681561825336) (lf 385041)) (node (lf 3691421747) (lf 9150503889449974857772) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 1103500666968145956) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16376496348) (lf 738671709728833556) (lf 16376496348) (lf 16376496348))) (node (node (lf 954862087519248530) (lf 109963377180726) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524279119913) (lf 7822320307239519846454) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810651) (lf 675614716265152520) (lf 1810651) (lf 1810651)) (node (lf 3162411) (lf 792716004769005590) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 15435907174) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 954873080621727816) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 972852292208869384) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473755) (lf 909828284765110304) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 100064618266664) (lf 909818391173873702) (lf 13221666949)) (node (lf 97318390292645) (lf 112158642372648) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 1080990362862747750) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1666396739890462770) (lf 7969876222341210996748) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695903) (lf 119857237147676) (lf 999906876395864132) (lf 1695903)) (node (lf 1387139475112755220) (lf 9150666019036560490540) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232641372183) (lf 134702523285560) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 855765300040679444) (lf 3350935) (lf 3350935))) (node (node (lf 963870386419851398) (lf 126456722931776) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12013887643) (lf 8855464076158700388406) (lf 12013887643) (lf 12013887643)) (node (lf 12913288357382309134366) (lf 6493992579054663139336) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3506485) (lf 999881586957139990) (lf 3506485) (lf 3506485))) (node (node (lf 55528357437477) (lf 85770363011100) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151028807) (lf 1117002666804592712) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500754985) (lf 6051198665889813790732) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424615) (lf 111056043720736) (lf 3424615) (lf 3424615)))) (node (node (node (lf 110510650499205) (lf 98965375664180) (lf 882802289357127728) (lf 110510650499205)) (node (lf 4228259887) (lf 125352782102568) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 134699569905676) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 6051207677487115059220) (lf 2023543) (lf 2023543))) (node (node (lf 96766755176584) (lf 15301640232) (lf 972888577166475338) (lf 96766755176584)) (node (lf 93696104730989123407855654) (lf 7822320306140008218676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 630578716770140168) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 972858890352525332) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 117661435084876) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356228145) (lf 8855392024062220468288) (lf 35738356228145) (lf 35738356228145)) (node (lf 6913040483) (lf 7453232278088559411208) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 909811792090497050) (lf 3227975) (lf 3227975))) (node (node (lf 56628540153895) (lf 9150503880653881835548) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 8855464088253328293964) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 6493929530858903093260) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539315) (lf 747687705076613156) (lf 3539315) (lf 3539315)))))))
set_option maxRecDepth 524288 in
private def p31928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16be33c85ae8b5719e42d545ad8cf216b226ac67b09a9134633d84d0899b19ec26644d38cf6134a041c06d01050bae33e82ea85e319f417842e98cfa0ba2359c6770d65445e04b911682f3025c0bc52538d2a45aa8a2c67d2289449e0299126842f01c410b46e78dce200439381b4a41b483403b4c43849e310a928cd270302342a8eec08f020a05f40b2474b8fee1d2a357c0ef23b9145628a86970d5d3a8e751817f02fa37ba751ce2703023a8a927c27f01e60e0c1515201833a01a417d920098870b540f94769a38e1da23b5c7cb0ed51c5e17c87168e37203c38d4b9398862e4a926c1030291492e01983daa4931b3c0dc5247806a0f6a922c1c503ed1bfe1fc91d6819b1bfc06651a5809e01b48d2524380a64542920c6cb188d0206013801f010146f68de80a681130154044470b8fe21c2a37ec0650dfa033291fc63f09111bf603286fc8e270e0c0d946fd841e1bf41798712a47b1dec371523b8e3a1df2104c2090199464614191908f1b20443c652398132038221cc09b087148de15780e0a38b03348e2814aa46b14442bd443d813610f2919c63f091948c603880e0a45f101c243522d8c721232915c2fb0e2d48a606a82baa44f00ec0534743a3ca1d0a911c46b00ca0e64911522580ca488e1fd83e4a4431e54244521f81f61942381c70301994876032814aa43747943cc46d980ca1b62621c6c918851c4e40087128df31be406641fb83f6081a387c70f101e1c8c0dc513d80ba44f290cc065043a00fc03b4751a3ca1d4290bc0ed044609f438b51cd8b6218da8e1c7f10e5206d28d1c0650082102c03c473587060aa238bc0650e2e1f2c39a8205002200148d1471780ca1bac38b91cc8413470c104521580de06bc276815a8eeb20043ba5213838e09d2908c10d23291e163b68784a41f1b144fe51bda37a033237dc6fb019946b606691ad02c913e6066848d09f21be2906d1e70365482e183838ca36b07148da52098d8a3152903c1c503e5481603280e5014601e4901d1e50de548060858148848f024412351ff80ca03b40ca81b30292471c39351f180da47c28fec79f0eda1bda8fdc555139547e607d826905652e9e3638ba6a3a3025407d826923a11b7636e879ea3ef24d48fac9970246239239dc7f70e7547ce06980db23951b8637087a88f77204c3dd47018e0203323d1c8130f4547c607e91caa3df1b3c63251ed8d9631928f5c6cd18cd2b4656a855515a11cb607c872ca3d3120c2bb519580de06b48ca473f901e1cfa398c8010e61479e39391e590021b9a8eec069044647728f1c37d0371478603380cd238a05428efcba50d8a2e9a8eec03d00ed1bc640886f08e9f1d3c15251db8b32466632f91990fa1474602c80b48e5f024403481c323a20924397874190221d028e1d1c30e61476603491d0a37b1be440786ee8e5b025402780b48dbf1e1436ec0cd0dbe1c0a369c72d0e6a1b4c36e86e30f0646f23bfc6fd01991b6606686f90dfa1b4c36c86e30efe46f68de807aa3af03341f286fd23ab20043bf51d388fe15ba8e8c1c3040d473e1cc84df07d51c4e3898148a39b01dc0018148a397014404051c9a38a03328e0d1c10199471e4008712a38b1c4c8e1c8010df9470637f9147029146fe066863f0e020a9c3a9c6dd0ea546f600383e4a377203c38751b980ce00fc07691b780ee463e066918f0dc546d60388307041d1c863f88720a33f467c39651b3833605228d8c385054546be407872ca34f469c387471d90221c723bdc80f0ef546b638e88110df546ae06982b2a353033437c91a78da61c8c0da51a581f2020238ac7150fe21cca8d1c14900ee4686387919f901e1b8a8cec1b3024a466e392870790221c1a8ccc8150ff144fe04d913ea32f1b7439a5195861205620fdc735019a1b7438041f583ea007c0fd5193883202128c8c1c304091d3e066874f231f203c37c518d8d8a287a8c5c071038a083a042c06d0109462603881c50421461e0109185806a07ca8c1c0fd056d46063658ae0a2ff19ec28786b283a3073c0e88674901719dc28d86ae8dc31b84405517d900a1d664098758a2f719f416182eaa2f31a6433b834d0d6545de8a08036a2eb01640fb4763902a1d8a8b9c49509711fee3fd865e8f4b201c3d246b18cee1ac28b8c6770d2a1ac41c4864ea2df1e843dcc8150f7145b63de8526a2d719dc35751698a96062a8b3c4e10f421eb640a87aca2cb0d8c1b282d104991d6e403875aa2c70ac4070515f8aa2457a8b0c1d50499457e057818aa2bb19a433185190d5d456e27f9159892612da8abc01d00660f5272fce5f04ae42028aac36722a702640e3824ca2a301b407e8080a29f453c6e583f91b7d453e8a58dcf07fa36f28a6c13b006207e28a5c40d07ee370a8a4c781228f1fc438a5145858a0ba28a1c0d901ba00da8a0c1c9039619d289fc47f087944f6173813aa277192489cc48301c144de08984aca26b152423146b58d2a1ad2899c46b091544c603680808f87203c3e1512f821a04f2896c54908cd1ade28e86b6a257184435f51298cee1ada893c06d01fa020a892c48722471dec27cc80f0f2913d627c866b09e944860f881e9006d447e2a886bea23b20143e9c8130fa5446e2a486bea23310a42955117823a05e288ac66f0cd6083c2e55113893e128401b4217839a085a888c4970a49) (ReplayFast.packedGroup 6 0x1a5c99ec51322d54b1623683fb258a0fa299dc03b2673110c052533787f60fa299ac52308594cce02e814082cb066c0858164a4ab012c92a53318206042c6ed51c580ce47123a1c743048d4cbe0e18246a65b018401b532b8382095412353298b164c9e34e8674a64b11ec2d983e4855318fc1545323834e04540b051c9832a47240a753218d320d2c359531f8a1614441ea531d84da4c6e07d80b8a6330dcc1658360a62f1544059818ea62b15fc2cc53138fba1f428edc57f23b54c462a386bea61f151c266530d8d321ac20a2c4a30a6d04fe0a2801d027d4c2e33785a6a613158c21b5307893a133297bc51925ed4c16303865083cf16240f385a887bb18441e9c3d300420f72981c39b07a94c068b586690b514bfe3b082d6a5fb19c42d652fb8ac215d297cc7bf0f22112a97bc541093a133a97ac2c506cd4bce3d187d30b2e196425b52f1893a134a977c1ed05dd4bb61e284d4a5d71e9425b52e98cde16a42d38061073a0f52973c49b099d4b962a292e382e614da970c589006d4b7e3de87a509714b761d987730f2d4b6e2c48587006d4b6624e8534a5af04dc17752d5855a0e32969c7910f7d4b46156864ca59f16043025197826e133a295c4950a551e0e034878323aa465c3bf800d040d4b3604984770df149c600e81f2836706cc93880a29f1b016c05b4f4d887210f41cd912c9e1f0b9c02e81f89e133c240cd8f4c9e133c3c78481a31f193c3e0d0819d034a3c3a7a6c19f033a3d32965c6f10ef94b261cc8401258f0f94962d23d00f5392e140828d1c954b0e03384df100e45240a852c18086019c07392bf0ffa46ec37752bf8306028a1b8c27f07060dc295ec67d0cf207e23b5c27f07061c043b58370a57711140238814a573152c0c752b780820fd41f292b5a47a01e294ec0492539389e95a8d5901ca389a95ac0ed01ce342a959c04f016d14c62989116a56303543195277a4ee0ada957c1a105f60522956c4a30a7e158429a50fb83ea07dc16382eaa1cb03ac0238447014d438e872846f08f2438a872d0fb08da4392955c5210add4aa62a786bea35b024414291aca403152422e420585f6480438a8204a54f485c1ea52a582824a8e2a7818aa5431ef4292519f837e48648cf8204a53f0b0c174529d83ba049294dc46f0df14a660158158a52f01e494ad20301494a4e3cf848ca52306bc0ac46e78dce4862947c01d22614a3600d9130a51715fc2ce5289850e1dfa943c52102d14a161bd928385960d9a940c60b04ed49fe1ba80e0a4fb06c489c527b827a051408882e8a4f30e541f152778c121afa93ac6e700ed49ce03083d4a4e31bc4392526fa42e0f62936c2f9236549ae103801507c949a62418634a4cf028c09292658e121bca931c707024d46460bf81b486870d0c8c85261888e029292fc14b228e005a92ec03507ad496e8a081f6a4b319dc35f525789be0542910c6f92441495625a8126a49b153435f522fa3ca01ea913c6db0ead489616a82f306a1470e2db8733872a0f921a1c7330ece0d0a3d8c7b10ff11bd605191c30de9487613786bea42f0e7c1ce867484df0164137845b0171481613786bea39f01dc8e5d1a1236546f616b82ff23731d8c3ab514d80a244c2194c32902b5452e029913086531a7c1914321864219b419443478d520d1a37ec0710df9205604691bc83f701a40fd420980d20822369c06b0da5204e0ca91b8902303c4917480f88de123239ac27f0e69201e23a91ce9003023490247ff80ba45323fec19524991fee0ca921c8fef065490b47f588da48923f9c08d244d1cbe141872e8fe3103c8a546b78cee1ada03dc06500f501de032807680f3019403c407d80ca01f20b2c08f02c908160348204814f02340534249812209220b3c08f02cd05a6047816887cf01ac1f343e580d60f92051c08d01450f8e03583e287d701ac1f543e980d60fa2105c0690415081e034820682a3019c0a8414b80ce052a0a6c0670299053e033814e8293019c0a4442d812610b2052c08d014902a604680a88a2b19dc28a47e580de472a3efc8070ff51f5640387de8f5f201c3d747cf900e1f523a3c8130e8d1b5e40086d68f6b20043f2478b90021ed23b2c8010ec91c2640087088df3203c37c46d1901e1b423b7c80f0f151d863b787608e9b1dbc3a6473d8ede1cf23e0c7cf0f811ec63e787b08f531f3c3d447938f9e1e4a3f7c7f70fdd1f863fb87e08f231fdc3c847898fee1e223ebc7f70fad1b6e40a86da8fd720543f547dd902a1f723b6c76d0fe91fa63b687e88f9b1db43e6479f8eda1e7a3bcc76d0ef11f2e3e587f28fcf1f2c3f347c98fe21f223dbc7f10f6d1d9e3f887668e531fc439446d590221b523b9c8110ee5197e3ff865e8ff31ff432f46db8ff2197a00bc6db002d1b5e36b80168dab1b5400b46d18da2005a906c065032603bc111803d02fa48328c8c069232146ce0858067236547760c991dca2ff1a5c8bf51618132458235ac6770d6910d604d8434817b025405e40b9812a02e22d4c6790b510bb633e82ec85df19f4177420f80e2083a21bc09b086d10ee04d843a842701c4109421180e2084210ac0710429093604c824c899f19ec267415980de05620afc06f02bd05860378160810f01b404340b7812a02da05ac095016902ee04a80ba82bb01bc0ae415b80de056a2d3c6790b4d)) (q (ReplayFast.packedGroup 6 0x3f24202905b1b5d3f267a8806d1b853d469638f511f921464a124fc987ea101c1d3807100de009400c926520b23d6c0a0813d1faa0b9c0bd80ed032a1b9c80f4f51a58e0fb401480191ea2416ca0490a29ea34b1c7e78fc90ae23d4426490af219e434e20090dca15f0fec828c41121a93d4607683ed00e201bc0128019028204f433e82e702f61afc810905107f63d4482790af202d4146076807100de3d548289019215f06543735021805200641ec860d07a93f261f680290032416c7e483fb1f953f3e1f68029003240847e7905b899250f2810c07100de009400c80ed21be434c857905b1ebe13240ca8141027a0b9c0bd86e72041437e1f684012886132486f5443a1be51060148019287950fe33c860d223d50f61ec83d50c1a50aaa1dc2fb218d50e6a1c840f082243caa1cd0eb082643ba963d2c71dda01b4a1bcd2508223bc2963d2c707f650d62008efca58f01b49638d28a8671e048ea91470efe002c0a5543187e636caa17c5850b5150b6337866909ed4fee9fd8d84a857009400c8141027a50a633e911ea84f0a24915542590921736362884c8b93173433485c8a4cb42ac1fa90a29efb060c9324e159c2a3df40c08e249c2b060c0be8e14a84746ec0a4542185f60a248e4541f8c2202cc233541d80520064304860707ad506e06e8029282d4d761cc842c9a8b066c9ae4d1599fe345467c817f1a2533fea0d8cff03023512a0dc18302fa33f2a0cc1e30b3d49960529265024d505e3048436a82b01b46cf83f91b454b1e0368d2f07f23492002c015000a4b1aa09c4111fb5504621f83daa81f181c2d3540d8afe165aa05c2ad072150261fd84072141501e2a19202a80b50141fd84071dc150160368d2507de348aa01d2cb0149500634c834d0d614ffe1fd83f91ba94ff630786be8407486437182030df14ade1ca92b6a0633fe41169030a44f489c16b4d99843208746cc471584161c540a853fb8432366a9fcc54502e606229f3d3e707b14fde2db8d18a7eb01c4200822b20b1357e1128d5ea7e735441128d529f4b08ac11d8fa49a3b3b4468e822b1d814fc641e882907c220d29f7c2ad03ed4fb6111821d20094fae30781ed25fa0ba2410c825103a0cc441053e98c1e16ba9f3c07127cb16142e5500f80da367c10e900ea7c744c400f820ea7c31ba43c083fb07c6001c03c4371832e0dc2369c6d3040d075e337867303ad4f7e1658362a7bb15140c753db872a0fc41f153d9828204ec2a784cca45f121c9178798853b013c14e519380aa464a9ebcfb704463eaa9eac0d50c6d4f4e229876d873610d23a2c1d1041d1cde29181688e5f066c08581508e030e8c33a462981a2033c1cd805f006d0a7607c8082852f024c2ff81c3052e07ec103872f0e6e0a743b68628852f0a5c12487450e821db437d82a10c510a5e14c82970e0218a29e8c481074610da9e7c7ef0f7d4f360ad832aa797109c30045938eae1d8436d880d0b261aaa75ec93111c23ade09189929cff3adc75e84dd1cfd4f26037815b005603829e3c49b278b1a7c33a53c380a202129e0c3ad097e1e9c3d587d70ec2167432d82daa77f0eb49bec5810b2d195632a865726f94ef62a58576a7770eac2f48596a7731964259859ca76f1af49dac18b0312015c05c53b38b0a169a3c9c7930fb14c0e2d485a700c24c0a9d8c2c902620bba9d7c3b9079200da925c01d24954eb602d80bca14f429c6d283f521654eae45e85db10e14ea62c0859925ff4bfc3ed53a7812a026430781ed04ed3fde17b8ff6a74b077c2cf4e03a74a38242208e02a74b110c2228f54a7471a5435853a1805a083a9cfc51326d54e162a49384a73b19bc2d4539b875e4e663fc93978f5212da9cac7a90ff14e4e30386be9d3f15442314e8d9d3e3a340bf8de6a70b18249c248c78d8a231a9c8c51709994e3e3eb875ca593025404c82ad25914e3615f82d8a7171a6c27b5389814210a471b47cb8a8e142c973462b8c561c063e58700a70f3a640bf8ddea51b033c9465385813602542314e9d83be38762c085989c2302647088e1d02fe060474e4e1d9c22025404c8de302fa38729c1c6cb10dd4e062f38598a6ef10a429248338d2e45aa411c09b012e15049bb481b9036208c0918832a6ff152c04a809703154df625c937b85b24de63b087aaa54b0254015801b012e4a940c35377893a14ea9bac2e706a94dce35e818aa6e3179c438529981ae4a629b7c5530a4d4db695e8276a593182c13a4f798fae165a745c1df2629384604a8099012e38447bc81831d1521de23992c890c3033c15b485d90ba218443b52038cfa1afa430c33f10c12176199833910b91fce01d807924061fca370c6e109714dae34b86b2a6d307341085367881608d42ca8a4ca6cb46840a4536380b602e252bca6514ae0eac52441d383a6075433a53618cea07541b3535f8b760fa29aec10b23894d6e02b935981f6098405c53578a92114435f535580664ca4889813c844308846cd822720694d4e72c80431db5088611c8221046e36125d0c6cd17414d4636286cb18bd4d3e327934aa69b1b2c3628be4a6972eac9a586c70d922ea29a5cc690d9e2eb25d5c6cb0d8a1b345d552e389464b8a8cbc54b0a16126c8cb53498b0216729a3c06124dd4d1691c80e1012e0d9a9a1c443088237aa9a0c7a50fd94ad695a83e2a67f) (ReplayFast.packedGroup 6 0x203a39ac0f30e69201e0358806900300ec40053918a8e4e42a0ec545283940562a09014a86f06ac6954f5180863d42a0fc551283d50d60d8837aa5c7151497147fd80ce1ff2a09c2c506c114c60d58530a813504ca045431887210dc24e942b8736134aa0ec1730a71505635e8576a82703541268035086d502605c9405803e09329fac6950b8d4fc628b8572a02b05cc80a53e785960c8a9c0c1e12701143628684cc9d1719ac8b547398baa3a2a120c241262a1f4c39c4129896a04a2997c031003a07e2963c1c504254ace37c800f07c54abe33885caa343468403c520780a6481a932c2c506c5493e1ca83e68da709449274005800a1b4a931c05d028541c685b90c50bfe41c2915c3af269148962a384ce8bdf17942f7521d87f61aba90ccbd517b6185c5f04bd58c3618645ea51ff8d3a16142e3514fa29e175c2f88a4ea29f294c2ed8bd8a15f42bc8a750df81fa0aea863c36704be45523f8d0af1b9e1fc46e950afa87a50e283ec5ef17a217c452645ef8be617bc53e5073875e0eb4523506d81f24aca82cc051225d41460e381f6a06314fc80ac49d0a6d401e33a921713d3163401b49e592a224ec19989d093c3073412649dba062088c80349d393a6276c4f081e113c9276e0ee81df13d1274e4e989db03c62752807c2b30c160aea7e4c54b20b53e56086830502b13e3e13f80f70c8613e2732c05b016920662a8818e80c7018c73283f507f6100440c90dc9e8715342694e659032018c0369050906b125425b4819906a206403183ed00520064a1286ad0a2614649f393f09a5714cc0bc4ce383e616b20d9c0e70365329e1fa90dc906b437c031482d8cde172a40cc06d103250546d048199a56018a3a1c1a309be052a382c1a302911abe7e48407081643ba1c3c54b0d7d018e416806328263f52031c835105a01c403780ed0e86018c38281951e5e3ce435786e90e520e1c0dd4705905a20d4076803d00e21c1482c9085044649d2382c82d106a03b40388411036a1c9c8f290890d5e4172031c743105a03b441a803d02420344038806f1032329c0318cd7207a3d0ca04819524ea152c95c921d201d018e653882d08221d0c41a80ed007a018c7328103032a1c141c481b50e4e1c248e38125244a1ff2382c819105a329c2088f8f106a3994081874301da00f40908ce306fa3e54257854f024e063c382870b23f246ec37492af243240527cac3ed106a20b43a18ca7080e104440c8f8f1cca040c671837d02420344014801921aa0f5498b82b29f1f01c482e4e6580de3d82671d2c723fd329e40c8743105a20d4038806f215641647ad8103194e0df41c4943b23fd329e090806f1eb6040c076803d07da0344014801905664c5c877840b27ea433c03b83d50dca12bc931481990321d0e416883501da0344038806f003205ec0c1817d194e41647ad8e651f2a065405a824f19c64744130901f20e648640df82830e85338e0378f5b00e241648428f8f0d5e088c91586e3218e1cfc1ae932f20e5329e41a817b105a101c2088ca70306338c73450218a86118a671c82d2042034400c80b7016a184406d802502f2150c2298ce30d7d40860688019016e02d430880db004a05e42a183ed08ba3f3c35f4f8f84fa0a24141907d06ba41b2653c17d02f6034400c8ca71c2a3e3c05b845908b61afa803c21d200d3d460c180e7014923162a792e6905b01b46de882d0fe236fa418c0290032151c857482d9062151c28c806d1b7a31d41f686bf118a20b42428845283a506c6d784411b7523164248609118920c60368c7507da20c42a48f5120421afa418c83107da01b40148019105a0f541d48dae9efb010c0738f7c9ea301b48288f511b5d41468698db907de373a7a8cdbd080a370a434c4051b7920d641a886920a23d442a98576a0a3009400c85470a9604f482850d387f250c2828c06d280a34a2458c2fb0fed21a6458840b080e21a4877504f84ae029a7e4d051219d22c641a886900e2413c4588ee184562072691c607276522c641a90d510d320d41fa83fb21a520d66918f5107da01bc01480191dc23f241ea84c910d2100474284df263e20d2434c06d07da00a400c83d5099201bc6888d2f09be4c7c28c88b10bea21a27e4cd2307da3f247709265286a01b469452659dc201b41fd8eef87f234ba36ec6dd09153b860368ee1286e3bb2770cd2307da1324a2047cd8f561d8416f455f8e321f342af48c58d8a1b2c4624d2b87f6100485d4d23a4ca0fb40148025003215242a5854707aa348c09e8d2a9a47009400c813d00da348c69284091dc1348e1ff83f11a4534ae0368d2b1dde0fd47735265a4ca3d4286fc06d287a437a671cce9080e338a932c5530ae9070e0e181fa9ea33d44932943d2855511616f9443a71e167aa1ec3ff08020fec882542b9ea250e493251d985064762963c2fb2191467e10e919ea4cb3d44036914f1b8601b486fd14f1ba601b48a783f71b9d42be2a483d4a0b7182c35f4fcf8052006433d867907b13f2626492649ea33d4496383ed00da00a400c8fc91f9e37341f7905b1b6d3f3e9638f511f923f3c1f68571215e0fbc86f5265a4ca50aa86fc06d21be36e4932c4c92041437e0368c790d7d42be9638f511f923f3c0368dce9f9f0fb4036802900320fe41f9905b1b653f267a892c707da01b401480191b7a))) (q (q (ReplayFast.packedGroup 6 0xbaa9a0d3410c0554561d3859c865f5454197833b11e1563630492588c0716043015361a6c253baac5c74d0fb553fe2a28173058a5234aa594ff0a72562622b818aab0f077c4775585a71e3872ac1c1e3275129262f285e7149156060ff85beaaff007c01881408e031204380843ca79f4f3c300441da29a1072abec4bd28da4df2a5fc42908914b3e0f194be8a5710a41d788350a561e9c0b187ef259e0d9aabdcaad03be28eaabad4ef06ce00c4aba55798f721f42abbd243083d55d601a84ad03a555cea36859eaae30ebca705555803e00c4aaa555f858a0d3caaf556f8312062cab6c057028155ae2d3806103e555a634784932731559e2529120aacb11fc21c5563894a19d2ab0c7070ef9557e8aa82e8aabb15543dc8526aab709341bd9412aab304cc0f882eeaaaf10dc010955582820622534cb55159e29a4a6bc2bf29ad554e3638acca9af0774a6b5551a75e169aaa7c30706c15536aa580d3276d552e1bd8362aa930f242d55547838a172aaa2c47f086d550e1d4915aa90b1614a4255418d36172aa9fc5850b5554f6303942eaa77181c2d755398f221e9aa9bc495223154d600f803507a94c9e33c8585264d54cea998337124954ce510834115c954c619d890696772cec4918925066e24e2a97c0d729fd54b60318828aa5754641b05529804e0382a93c97b0d8a25e2a46c097005a53ba59dd50f291a2cea5b1c6810d0e1a0c5b15525a92e0dcc0b6815b0641548e1c6952181f60ada57ecafd068228b2a8fc36306ca0264a8c551d812e02641b2551b82de53baa8cc2d105a600daa8bc097012a0632a8ac93d066223caa89c0d5056d523619e832f129d2ceea468b3aaa232694214897eaa1f0ccc19e893caa1b0d44359550b86c2458433a5509824e466c0da53938cf24e4aa83c60724b1541633584c122d54f361b982cb2799540e0ee82d6aa03058c88c54ff83624592a34c60d28d153f634c82cb06c20d8c4f0816d02de4f32a5cd31906e652e2a7dc39b087553e602b80b4a9ef151c2bb54f58066008409d54f38d3a163433a54f193c20d82a77c24d06cd53b633d86092499285e0f18a16a23b447435554eb80be0f5aa74c12127191f563f687d50b7d4b46303864899c7181c21c843b09024b446714a6583ba2992a73c60b25a153961bd8360a9c70b2c1b454e1a72e4df2a6fc3ad277e4e5e9cb87d8a9bb152c0bc8366a99b0ebca6654db892630c2509c1e303c2284aa37d41528dd536633686b097670ebc1d68bb2a9af0cc416b54d580c20f62979c3af25e5529606a82b2a8df51bca52949f0871534e33086630b8d53463a587ef04ba180414794cf8c2a193a967c245259d4dee9bd84bea99b048ca489348a91f523c3ec54cb83c2287aa64c2cb26320dcc34c834d13c20c8aa63c5ed203953160ec83a7288d530e2ea81ff1ffd53062c1862328a94b8632d8600879f16bc2d483cf25c152fe15f82d6a97b1a7419354bb813a0972a4ac0af292952e64f093e6a96f0cec54854b5857e0cbc16b54b3857e0cbc0f182d68f27112c3c9859ca96314748b554af8eb60b5ca56c32d0d6152ae02c80bca5ff0ccc97f922aa9530afc19982d68e030e8438054a7a85e17248ff918aa94b14fc2bb54a3832a4712a50c69d0b8d527e240864899c700d40108ce2a93b160c3118600a9371b1461054998d8a2c62a4bc2cb06e60d8aa4ac1410319338e1d1839b19c5524e02c80b693f34e3c16e49f793ee1b344fc54918fb21f6c3b087a905ba197425e548f8f5212faa46c331148527de50786c913ed522e3648c0ca913078498a5487875e4562a42c69b0b8d520e1659328a903106c02a8422a8a705cca29547f890218daa3ec1630a5151ee73a8e530c8639f2a3cc5f50bba29da519c333067e28caa15c09b006e04eca1551eb81be0dea612c10f027522864508889065e018a611cc230d921b145cb4c2397321b346244b8397061b1c3628c22970730943658c2697032e0c3648b8097072e0c3668c26a3bf477c36491eaa7af51dc36693d6a8ef2cd43648afaa8eb00cc0108140a8e7129401b54718a924962a37c5490aed51b63d487d8a8d719bc33484f2a8d30f0c9d95467834e04540bc5465900a1d643d182d90cba12e29a0d3410971518e2c293f4902b01ac40a54618c32188c5eb4c1b8c32188c60d545f824623aa857c4a70ce91fc685787f08a571254295945da2de12da4fcc6c513f1516e09188d4a44303dc91054598cc21afaa2bc2ad0ca12dfea2b8b830d8e2dfaa2bc6c90d9e309258acb190d8e2c52a2ac3e10b7947be2a186be97ab0eb48ad4ba397461b248f74ba797aa2f725d1cba71745514e29b94518cca1afaa27c1ef0b5947b68f686c70d8a318a8f6d1ed18cd513636286cb166550f6a1e86c70d962cd28e4c0672391512e4ac83e112bd5126199833f11e1511e3e684bea88317949df4b818d8a2e02a1ecb330d8a2cc2975c49325d61fb2a1dc93927c31b1449d53d78d8a2bf293ac0ed24e948be078922e8deb039c37a51ad833a46b2094c04b02514db635c936ca58b03c49f04717844e1c5a7d2cfa527ad0aa607b82a8a58703c496251b181e646c2827c1a3258508161448204808b011482753ed844e4fb2869c40121a51cde0cf8736a78f19ec9e3535f88f64d7a930c0eb24c14afe02192bea8731824328480f81ea) (ReplayFast.packedGroup 6 0x37606e84e114c2289c4e4898b0a560ebc56a8c31092612dc3d387d7167e48aa513ca6101ba13842a5817329de0d9c0c5801f281214ec24886650d7e55543098a271391298606e84e11335297e2a581732aaa53ba513c54b02e64d0430a818b26b2193a270c54b24b2184c53694c916e6058c0b984e103ea573c1e98a290c8e12545138bb3139620d43d087b90a4e15544d24a278a96573c2c0852b144e25fc24a85552b99289e31c8677161a2d2c52f83312b45191e4cb8a2714c22fa45618b0f169a191c5db4a27892e29a42aa849714c6149c3de87cf15424d2454b81df144d29a65668bbf16322d4c53385ed0d262e7a531c49714c6155429387bd15422c241d58afe94c72efc1d58bee9453298c5d78a2914e22c845e181e1298d28a65148acf17e22c6c0f1922b271e29a2514cbaf092612dca7087a70fae4d2450b8b010bda28a2531cbeb182a2b145888b4f14c62ee4323c1e3057e0cc4ae344e194da152c92c861316e605cc0b1834f07220bac174838b0c8e04840ec93bd22e21ac435b85530cfe2dec270849525be149a270c99709c22fa45db87af875656e2270c49722da1f3c3d793491c3a13841f98a570baa2eea5bdc991175e26c4a47934896e7152ca77955f2aa929b65b98a6d02e6058caea8b93132e2ecc41a87a10f722dec61e86c9170d2dee24b91fb0a4d2dce536817302c62fdc5be95d5170a2dec29586c916e52dee3648b7a970b155424b8b850a5657325c2c6c912ad2df65be86c917092df63648b7c97ef29b40b98bfb22be304c2958bf6a2bf29b40b1849722be5656295898ca2bf2b345f7959522321ef43e79349074e0eac5df851d08352fee5fd8c3315ae30641d78493096e1e9c3eb922b03be29d2536c54b24b24554a77954d2aaa0d2c17440dda91a152c536915f283a562c30485772a5e15bc06e847f08c6571630495a18a9615dca9780af227554be0b6952eab172744a7ec6c7139931163638c44a2bf52342a589d126961824ad4942922be514c0578c2327ae1b2444a8ab317161554a7e81e3291a45541b18cc1036244eaabad58b04b9457e304817322be009ca774b578d161a345ab54fd82da44ec2bb54538c1244d4a37847f1e99457e2a5817328a60d9c8af85630aca48e262fc6f101512e2634a94b094db152cac6951b29fa2e24ae7945d02c629b45458997092a30ee4ba83ad096e1e843dc85270aaa1b1c61d4a8b8a96573c6108add18ca2f8424a83ad0bca12dc3d387d7274a2a2a536d4fd0a96573cac68c5f0d8e266424a8a6d0d2a25dc1d694e12abb174c4e0545d8a96557cab74a6d9332125429086772aea058c4bb83ad29c212dc2f687a12aba29b262fc54b2b9e56344ce84952bb2574c4bd4b9f8b02078c15f95a09713152cac68ba329fa152cac695d1092a2e2434a95d52bae317c3648b6d2b8a2e7a62fcbe52b8a317a5c4d5d1092a14842a5958d0cee55d40b194b12bae57643648b8916da15541d6945d0a4d57665f283ad29c217b454755d78d9e1b1cae98b70abab152cae755d3875a1794a7055d18a9656345bf559583be299aa7ec54b2b1a53f4a0e9594ab9f14742bd559d81aa15baacac9b329ff1b1c4db541d82e60d8c1ba941ca9fb152cac694ff29fa0de4a0e8b94a9ff152c92c94ff2b1a2e565ca8b998d921b3c6234b9597321b1c5ca541da91a05cca77915f004e03842188563283953fea8d854b02e653fcab74b45875a2ed259fc1df14e52a862c087cf2b3a2a845a29595167d573629387bd0f4a20d4ae5c3ad12d1572615f95c787564e5a5d7c3af175d57161d685d329c12ebe1d68bae9143228444a55c3892a125c60855c180c62232adfc54f099d45d60e39174aa2b1974a81456b82e6128ca8a856b29de0d9c34f867d03a556f604e818ea72f4e5c16b49f983c627e49a455bb960e4eec586547da2c60e42360c6430e9d18163de87ed0c0a180412286c128fa0d9aaa5c69b0cea27a62c589e8878318241e0845c8b271a1c2c954f3a9e600daa4ac17306c54d1603083d70adb00d40fb456baa3605cc25192e30a8a53bc29d856d0ad6007c0138035086e52549a2551582e6552c97154b7a96e2eb23adc7cf0eb60b7c16b81210cb654542695529a91a05cca9494eeaa9715b4aa555b9a69210a43e887b90a5156de4f0832a94bf297cad48a8e943f17ac50f55b58bd629123efc2bf0d1a1f7aa94c173006a0d8c1ba854525c6128c2b5853b2a52457c21b55b386622a42ad8c60908cd4f9e162951b27cd56be1d7948f245554962529328a7cf4c641b9834913c24f9c34f9524ab5b47f424355ab875e48aca368834a97712e425b81210b2a52ec40c5341858a45541b382ef048a04849a0480381ee18fc140874e8b270afc19986db2732164c40182d70b2a1aaa913c2bf0666489aad4c609223d569e1ab9144aaf355e49a455a3857e2b04ad18bf6a997078ca6555a5a8da48aa9cbd38f26914a862aa92a0a5a751b49a44449a5a611225c2cb75170a55ec1d78493272e48aaac7c2c5026e0d3c17554f18696563a9cad39509794f9e16594f127cd4a86ace92a0aa3700c4a8d55a3892e1a4c0f19226ab431b6c3e88e1cab3f0eb49cc4a1783c2285aacec2bf0d261f7aacdc163031156661a786b0a997532c54d55978aa25632acac1e307564d22ac9c6992b230d2c358558f826e)) (q (ReplayFast.packedGroup 6 0x4592301c1d301ba152c33d8a5f0d7e56a4545835b276d074e06e850b0cf6297cad481d310fa05b40b98aa706c250143ef41d3815e037428c8b3b0a16152c2618aab06c251dc295875b0fda477c4f0824501ba19ec30186150b92093435081d28a5714ac0f18a6c955703742a5867b14be1afcad4954d154f05b41bd4a8b81a60dea52fc0dd0a324d2a525c50b0a9613240c293bd23a6117a520c1e303c2287243ec54b03110e963388673026a13241d295188ff31604300452b94262bea057c0dd0a96465c1628137291a0bac177832d03b245540b681730a56563c90193e7031e462c02c81f7004e071c0e583610ff2184c057845b09aa4ef426985172b1649f4335887d0b921b145b186ab100a1f4c70e931518b51fe6a7687f890fb17442f485eb0b96293a295c0dd0cf614acad482c5026e0bbc8aa817302da465c3fc47af97162ddc5d68b6f0aaa1eba3fcc54b031e01643efc54b031e02e43d2d59d0aed164e2f485eb0bc62942295c0dd0a560b14a78934a8a570b1409b82ef22aa05b4aad81c729c9037629580dd0ad71b144e5452b81ba152c3628a410a560af433382d3058a0b2cad487a5154e15ac5548b5d15e2292c5a5456b955612542c987f88a57290406e86c50ad614ac9f387de8a57152c5458a5f154e21f45548b5d15e214ac0f18b4b14c618241d383ad277a11745a1952f155921f69bf854b155614ac24a859310fa2c3430495a128a52ab623f92350add2aae56b8b270b26078c19982bf272e124c1d68c33246a2f22553c58116322d4c5668c1903c60ccc15f95830d0e489c2f48497177e48d46094a8b8cfa56a44ce8a8b2b2a26da54ec8050d552a2e33e95a90a9605cc8aa836306ce062c1748389281214ec24894cf268129c65b186aa94830374514c6cb142f1b144e747f9892a16045788a1716191f7ea8d937f0a964c641b9838d0562093400f80270282063cae280b88ad7037435191df0ad60b2c1628667057a03742c087f90d9a2eacad487df1452290424a8593153a2cdc525c1e32b5529065568b3916ea078c97f4a2995ee2b9457a8495142f1a1c9cd47df8cce56a450b456b81ba1a8c8ef80dd0d9a03742b586c5156915ae2b580dd0ff21f7c52f86a30a961b1461193d71452078c3048a63074e0eb422e8b7128de2984a9791d28fbf1b3433e95a90fbe28a635186c5184614ac5bc48798a2210823efc7df0d8a2e345bc84932b6a55c23fcc0dd0d462e022c9c5810b251f0615f95828ad72eac06e441b8a22106a293c5eb1481037606e82bd0cce0b4c16282cb0a4e15acad487c10f4a1fe44e4854b0b0221e424a8a29246a292c531939903c62b8c3468aa694970ebc5a24a29892a16045148a632732078c5ab8ae294530ebc4c5487995aa2fe45ad81e3075e4e5c1988a728ff32c2c5968aef164a2cd41d78581092a1a349cc47c18a962b2c60f8bed162e2d4461381e30b021e9460b84290f8248d45de83ab13f21e4c09095bc8f833044ae192a08f4b152c323c1732add15ae06e85270cce152c55582c50ad62e0c8f687df0a9648d4538456b8596199c15e86730a961afc5c18ac523da152c2c089d116ae3114ae186db0ff21e843e084b9024206240b1936f2779149e43c856b0cda152ca5883d305960b14169956f03ea058c0b98a290c8e4ef424a85530a4e1ef43d28835075e572a524c3510d6128560f08a14944f19b48b54a17858a0b4c339854b02e64b9429d85632aad15ae2b588798cda4cf22b5c6672b52152c169856b10f25174ae7816302e6265c4d8849518762a2a43cc56b0cce56a45d1456b8cce56a42a582cb058a0b4c15e856b28ba573c1ad817307160e34196828f10f2289c50b84951492247424a95d30d8e2aea524c66d057a078ca5782d70e921d743af87d70f5252ec70e4a17942e160416b93970eba0eb43eb8bc52702292a513cab1092a24dcae986c7160d21e658a887903c6266416b8a492b0915ae33395a905960b1433682bd0ad62b24567849515d22b0c5798a272bae1b245704af3892a078c53183ad2bae2f943648b6c95d31474a864acf959e57545748b99144d2ba60f18ae9075a4d243ed8761128e52cc4ad4ae997921b245b54acfabaa2ac2564c54b24b219cc562c1732b1214ea561c4950b022b0c58e8b0315da1a4cacf4ac38d9e574c5794ab18b022c6c5918ae91602124c349919928812a8624b86da915b185ca2a456b8cce56a45bf40dd81ba4cfc4e488ad01ba15ac99f8ab1158614ac55f8bb5075a2a845314ac381ba4cfc3ef89b49563298406e4aab8c261afa550c1df14b922b606e933f13351f7e2b092e28ad7037499f89c9154215ac2c087df115929c65388495152e0eb4ae98a6315be078c59847dfaa52546c2a593bd0af6154c2758511242a55bc5558163136a125429387bd0f4a20d41d68be716821f7c58248ad915a54a4a4693bd0ace54bc5c1860922c6514c326838d015e49f2555d31906e656da550c56b0cfa56a4a948b8314e219f4ad484950a964ef42bd855309ce13ac288936102c6149c3de87a5106a0eb454bcbe70d8e2f8a538cc45189115ae8ef856b156629b63648ae28ad715ac5c0934b0c1250a461193d703c6298453183ad14d32f9c3648b6e94c74b4c41a4a618a9648d2513caad15622aac24a95d29143397c80d4879aaa62b22270c8a110f1) (q (ReplayFast.packedGroup 6 0xc9244dc6cd11352f1638e86e49787171433a4bc1892a12f25dfc69d0b952b5e1e88ad6977b063c0c5810f26652eee2db8a4e9773017c0a04bb78b122da25d7c69f2ac52c460f88b10927b23cc19c893c97570b0c99441458ac205125cfd19b024d2e661ac900497271d8440686aa971b0efc24f84d2970f1a6c8574b85812e02641b34b7fa7aa193a5a8c09b16a12df60d8836296f7033c1594b7581a20aca5b9c5f50bba2a1a251c4a327892dc602a808496df069c0ad4b6da30a0f525b5d3d505652da630385a896cb011c9304b378d8a2cda0e4c671039255aa5aec2c505d52d6e018927096af01842d34b51873600da5a7c6710b512cde59b893a969b040c0a54b49855a09e25a2cfcd20a636d48408ee7241a3e425a0c47521c52cfe264857a966f0cfc4844b3580b60f542c385a8958b03ec56242498bfe0922598c327064606b40ad4b2f8cf22c74596c67915fe559a593c0d32b392c8e7f58dd3212e3db43fb90669643137c6a24b1d85864f12545c34112110ca6194832082e315142558171074a15145458537086e05c48a14b1bab86536c60b4b178cf20e1a588d12115de2c4258ac69d059a19d2588c12d05d52c3e01e807896132f6c2ef8a5495832b046b093ed1fe929d608c8674906b299c41a8a74960b43dc9ff910896070fe42088d9e9603139c275914095ff1a7c8574afd8b5219c41744afb8b5219c42c3858905de2bde096803695df0b1c164803695af0efc57742cd859a2bda562d3d50c9913be27784e90ce92ad656286c515692b0656b8ac095ef0b3c01b4af59a86137c6e14af38cf2181c1c3429785160a5a577c13715c92ba617882ef05860d5a0b5c16b03112b969d882ef058e00da56bc22d043235da56ac13705e11e963d2896495a7368c567d07b0446411a565c69f094e0b3c33a4ac981663a7a562c967158a52dc59a4ac5867a2bf2561c92f0aaa24b2560d02f27da365255dc05f07aa05041619216956b24e4a988964956325944a78335120d0cde19b834111e10886110823d047208a46ba4aad865e23ba555c54b24b1044608881130ce9258e4b1902f04563652550d14f14a22f5c2ef8be29517151429a4a41ab2e49642a2843492c7089411d8d7690fb543ca9947af933a25ec27f89aa8f4b255c28089588eb72f743638be08e931b1c4e846298c521b3c36489ce8c53258c363896684b309644cd442fa26a3d34217913e8c0b17ac50d42d98a0a263a168c9770d8e25ea12cc97909fe26a20e9c0af01bb13f429540af8a96037433d80af03a61afc30287490c26138416882cb2632525c1b9951b048a27840b6838d07164f34147832d0cd60b6412c86c512410b663a481d301ba02bc33d854b0c0a1afc30984e105a24c641b982cb0a56145c1c5951b292e05b44f093cd0cfe0cb416c44e18a96142c2bd42d185a24f84295851728921b142708c0716ca2b745f083ab057e078c2f4944305ad13862c084e116962d645208b4289c3160434382bf09c22b5c3d78ad315421f42270c2bf0d0e16040f19583244e17a45e0849717910b663628b2f160e16042f4911d2b750b462a5867b0d7e4dfc24e8173202a13842b1860303124edc0c5952f057a0b441698427283618a4090809d28fa4e4419693e10d8a248416c875b0eba301c5f087d70bd221f23adc58103c60b64a68875c8e93152c06e867b03a61afcad4852b0a161d243ad949706e605b41c687a5056d1f7e2b785768eb7152c06e867b0d7e1d24295850b2b52181405787df0eb5292e36289508fbf1a8c8f685810d8a49048c087df0d962d9a3efc1e30d0e489c3658497187d1d6ead4944c8e93127456246058a9603740e98a8b149618141659319292e0dcca6484e1048a05b41c6838b051e0cb4126857b003e142c3ef84c3123e09660f1875b0e920962302c1d30a9603745458a4b0af6145c28c8aa70c0a0af44e48979155a247a302c4e10c092a9e4a78331120d18164e4858115562a9c4bc891f03c62ab415f8b4908520eac2ce87cf0c092ab60f193970756262a553cae316d22f9c5538c0c95572fe456a8b5b178e2a9e0f195c8949719ec2a595a90a562a9c165949706e650740b695231496063a553c52b0a32272428c867b2b522a9ca7e95b316d12a9e28c85170cf656a454b94fd15c631a45b485e50f812a2e29580dd015e146449c4a6d89ee4a4427941d383a6297e36286cd12cd290634285e9223a4eea43ec3ab28311fb6340868716cd1ebe56093bb1575180e0b9853a8a57152c2bd44e1893a05cca77803509c1074e2a5857b015e037433d85170a16146452f95a903a64f5c295860310fa05cc8ef81631481180e52f80dd0cf656a40e9887d0a2e1464057850b02e6477c9eb852b02c6152c3d784d3074e4e5c32e86028f5f477c9eb852b0922180e61187af17ce30341d595792231074e05780dd0a16146433d8a5f2b52074c301817323be4f5c29581630986145c2a587ed148352dc3d7cc230d921eba3f6c5770aa64f5c295875b0f7a308c29487af0852522a301c4c30596152c33d86bf2b52142c1b194ef06f200d4270854b0f4a4eda270c54b202a0e96984853a83a7152c06e8519015e2cec0e98673057a0e9426983a728ee29049cb91de874b180c0e980af01ba1464285851709c2152c3f692a522ca05b42bb856f08fe0e923f6c1731046) (ReplayFast.packedGroup 6 0x1b144ce5509a47a4012a81c9370d8e24eaa78c6f11ea153963bd8770a9c3114c1ed540381d640142219402a9b703c460c54d9888648baa68c93903c626ea620c6c91881533e35d857aa99324b446e8123131d3b9e0258ee6a98f1a7419554bb8d22560284fd0471e8e0bec84f435f86be14c4a8554b7821e50da954c67b255152d60f08331057e4ea20e7d18b041e073c174452f874214bc21e54b3822200da92ec01f24b952be189820ea91f015c05e548d860e1d12a45c2c705d151de30781ed285d4fee30785a897cf2f9c01b4b7d83562df2456c5d9115940d681a93fb1add40d681a8223043a402a81acfff045a40d2574cae906b151761ed851707ad515633e8358a8a7066c0cf8f70a88711b4238908aa883071478742a3a2fa08b415154338cf6150435f542982060654a8454218a7e152c0bc541b8d7a09d25edc04f17b54fb63e585470a164dde02f84cca2cf45642499166a0af125c9bb4f7b890618ca541d057150606047bd53db8c1a16ba881c54f09a5143624d850ca0c31aec0c4505783062a0a707c18302fa383a753c1c50632083a750c0e500f53a6e0cb80f50e053a561108ac09d1f153426a45978756165a744c51922d5384e709905f21ce16ec8814e139c26415c2d990609c2716dc2da90e895d72bac6f64aa395463782626cdf31d2a05fc7534aeb9d4205fc7474aa39d1205fc74d4a839c4205f470945d78bae4f6c53e8a8d0b9e2a122ebcc4d150629ec2eb8a7695272a4c57581dd15452a4e0f081df15252a0e2e885e3150531362ef85eb0be231329edd3db18a6176c62753db8baa179c62e53a18bda314a9b0d3a101c14d561118e42a6830b9c1c8517d807e4f6a84ec23b00f93bbe01f80789d070b9c3ff4e8196b604ea309c3bf0c252e7e36289bc967f042c0a5412b822204ea014c547167e00a2051c47f0a661db2014c0e7268200a404e92b91d02010c257837d213a3bbc5cf87cb11ba06ec47487270e4a1c2437881270256028c0838d310a2e235c74188cc9a63151c2bd4b9f8f960df42a384af0a3245e42ba93ed26aa34c40c98105173d3bbe257837d01ce3a04021809d25721f2c014854711ba06ec393872523ca1c24378933d00ee049c09580a3020e3a0c47485190af53a0e28186850bea0cfc355917d2a053a069a087cb0052151c2bd85170a32506c777809d257200eca108193032a4d845b78e811d05508693a88e90bea507677e83fb1de13bbe2a39341005215ec28b85191dde506e04e92b9241f483c4fd540988fe1db29f8d3f11d09501647486c511d54fc678084df1de14fb62a393ec8ea3104c1ff8f6085471d4415153ed8aea14c426751e7a3ce01da9f3c3d7006604ea9edc22d00ed4f16362897aa7770d3c894539b89ba141a9ccc39908e60f9299ec03b00f12ae626e896c8053151c33d857b0a2e146499e86bf00522a5c3058609157202845da40298cf6151c9a0857b0a2e132435f8577030605fc0bd809d26c200a42a3857b0cf6146499e86bf27321824ac54eef9a4a3bbc694539993164dbe050891e9d030fec740533d8a8e19ec35f86c526794cce00e9332a67b1b2c4e7860b0c124cf29b0ce8f1d260fec68940298356025c307861126de0f5c014803326c14dbe0d58097003200749b0c1790ac6305407f927f07194d560d7815e871f0c64186838ea683151c02a857b0a2e021299ec9210142263284ec10321394cce01983d6a61323a436588e6a13b06540c18043173f2e7c0dc470f832a1c3c0a44f239e4a0bd4791504ba09640f417d909ca0970be417b904aa60f1de437b52ff80a607e40f9860f0b4d4b8e07a81b4a5bf073410752d3821a47cc0ac4b6f822a2dba962c05102814afe0fa9245256b0b0c1a4805d05d54a863c183e5252f003c00a81faa4e308d468c526187ee121a92bc39b2a8949063058272a47f04340ae45738ac615ca906c123271947ee2358488a37346e4a5a51d3a9b20ba28e0c54727e146862c585caa33304dc8bd518588fe10d25d5c67d17551f162ad81670e3a1f128c0c34922f545c61a4929ea2db01845a84acf80e6258c56751658b7616d4858515f86c6199c1b28099223e18448b2404d81ee48fa00bc397009a005a8a1c18502f144760e88212a213026404a827110b5438e07b82a509121e7c3aa50af96ba07ca5e2c03d020a05f40768167178a01e25a6c1a309b62d3283dc47927b5405623684dd27b54016239839907c53f362048445252d3e4608a94369e9b068c92b4ee7872a0fc425a83b09bfb382c67d822b1bf91e1e3d187869d3f03bc03d4e5f81da1ff401e91a089c71e048a3814a8933040c24c84e29ba7137c3fd44c38cf619d426182ee9b2b181c5a0c3c527650aa614082a88c07154c5a045458a92573a1e0c5450c0503a62a683c0808b03a40224d4581ce4afa0a2c53f0289079e30781e6989315049834c3d806a4d52101c069040530ee03494209863019c8e0476b832e1daa373c0ed0dcd1186033943288bf118435e845e984f06545a64c19880e010403c47fba58a0fec8a387fb0026000c95a4c1585560382609c05f22ae04f2608c05101052fee3e9859e97ef017c1ea4bf18c6e19225f5c05b00be061a5f4c0df0c65119604a809b08c92f9e1668afe97bb19ac336811e97b703e405c4bd78b0e0efc2d3489b8d8a226a5e4c6710cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b344498aa32592087c11581f31a2d17e62c888470c72008c2fc87e3235e1a9c16a8095012e006c0158141030e206c4298e1123b22a8c4338857805a230c108485390ae214c461cd23298a54f245ec3c526164e42232c54d07961192286c3c50a19229e3f792e090cb151c28b92ec904f008c45385eb10c90cf619e88269177025404c92809147006c01681f8913f145c912484780464e0c01185f1108d149621493cf0a4922761428c30912f08ac11d8ec0911709541298eb0910f221c6a3486b8c0e2fc23f4c66d0ce2171a357c03b0bfa3a840cec7e90dd9059620086ae804705940ce889d0045207e9c38e868c9738647ba81811d31008e06b802306f65472011c02301ae0364067940126c2006c04c802d012e22d4a8e83670cda1ac41c4864b03e6207c420c22b047608d47f9464b916a025400d8099005a09c468281f8833b22740b28871045608d411e88b5033a036406b8023019e4d841a98acf201e0acc67d8d48833b22d443d8097292e5474445836b11960afc34691bc82cb05940ce884110d6181c3254887a592228a435c19d005a084443580950056006c04b88c30d324a34a588e890d620d2c0a08887030e33fc686488790da22ec2f9889e8c97036431b864a9083067443588870d324a34ac892a51082006c015813b005a084467f94b11a19221e0b280cf110e0acc9d3835902ca22fc438819d110e225c06782b3274e21ec19d8a49117a00b410880d90136344c85485ff0c6e42ca689c0d90b6616dc31b904899ff025404b8cff27ee2baa5a7c1811c3529260ce88bd005a084406780950132025c5a7914d1c22061c42c488790d6025ca4b419d90d6059406791ff110e067415d9401109506760b2886b23fe221c0678097033a525c159419d82ca21ac94692c911464e9c6918585177e1a742d8809b012a022c015801b0132025c358830706064c9ca8292a50282206c6908cf91a3634946938d131a520674142847307321bfa443c0950132221c303953d04ea006c01688b503e5221e06c863290d73504443816510d629225a7cd8b0b6e35ca524c0cf003602640168097056e181c45a836703e62d3a435c887251a026404b886b2a3a0d9c1c48d3f0cda1ac445e486b82ca183c9d38d4910d629226a4c0950132222c45e887110f62cec44b869103fe0afca8e836b04ee0bfc0ec91b891874eac4614887a51a221a6a3c8c30d8e232a575ce1515d5341604a80991a09221e45a8d4102ca036404a80970c6e34fca31888710da4a9411288571a0635240bf8d529a8300b41078cfb8132025c67d83669a7f036431b802d042655c42db88869a6b161434a85cb231650ba686c84f10ae17844284d058c1e09d267ed0370b6e422a451c8a3112d33ee33692ae9173377c2ca8dea916f14fc29d4165a51a0592451c6c9119505960b2889d8132025c941485b9abe35720b2c16510b6221c2db8840910f036431b802d0426026c6bf8099100e361c2d988b890d719b45c248079ae617fc6c341658132025c0b2866d06cd059604c809702ca19c41b3416582ca00b42e594af17090da626483d882cb16c442d809b012a022c04c809710d6228c94c889d06d23c240b28cfb1a6a350469e828508f20e6469f86ff80d603ac37f44e3a3aa0f921b4c4e30136026404b853f0a7619cc1b444e381b2035c99f856e82cb1a5445193a3253222742d880950056026404b84e31a1a353c6c78285100e1df43a0871d265605946b6817b030244f469648078136371c1cc8473005e006c1f283ed07e6221c6db44e38d2a16c404d802f0036026423c84df09c63634142880707d60fa41ca83ed1b62221e74483d8900f025c04d8d4b0132363404a8d0b0efa1d0438e932b02ca359c0bd8e8324a1138e2d88095012e201c3be871d110e138c67e810b0e6d221e04c80971a8e042c44344e38b62201c8ea8479034201ac0458097050a138c3bf80eb1a99227604d8dab012a341434a802f00362e2474483d921a6369c22f84451139138e0cd810b09be138c40348a3812e0264a71486b916e21ac43885ed2b02228a45ac099012e4bd2443c099012e351c69a8d8f10df201c91d873690d74dc4461486387b6107a42dc86310b622fc04c8d8b013636ec2ff8dc5116e036431993852b0222a4ac188a3075636ba42dc6950d620254067801b013200b44359401069607e46b2885b04e2403c13b485b812a342404c8d8b04aa2dec42d822f1b2d21ae34a802d041e172c3388b8490c72104ac2886f10d617542e9958110c521aeabc801b005a21ac1088d7d043e07fc6b28887069607e2437c8b50baa173c43748b5916a176c4355585916e17544385583805e006c45483db0852208c4595581805e006c9c2842328ba107aabcc6b101b200b434c8637042655c66e285b51af9518e04c8d8b013636ec6e285ff117e518c45c43cf8c1a0f3aab7c66d05d155ae30685a6aa57182c92c551faa3e092ca95551f806e05dca8f544f8862158c29a51e78c1e0f44a2741bba3ce06eaa97c6790cfa54ba583c6c5160d553663c954d19e5559e130872caac706640dc555fa4860e42aadc6c913a1555e28892faaaab19ec33e88d39246250c09188d2aaa70cfc47f554d87f633b2a99c0f101de333aa98c6c514cd54be13481f4aa53196c16b55238ef61ecaa8dc173292d543e1ac8cdeaa1b) (ReplayFast.packedGroup 6 0x123c0bd843f1d7a3e3466a859519bd31d633b867d055a2ad2400c3af092655f2205c2ad15a6102c156824f100205ec33b867b0cfa0d6455a813f159e060c6554c7180c20f6a569c6770cfa0d6455a8c86918319dc33e8359156a32d23f9c057028505ae02d86790cf62b4a0b3c2ad02ce03b40728ca923f231fa0b3c40b02d619e433d82ad049e059c65e8ce523f2097c0308c8d118250443f9416782d6005c33d867d049e059c63a8c71195a3224400817b0306498c64c4c7184be230435d86790cee19ec33e82ad0c1601841ed846318e219e433e806103f20714013867b04be23041ed843f002e093c31c8c8324c61fcc63d803d00f21bb43cf880f0912320464780c918fa44fc2908bc4990719e433d88c107b610fc35d824f02f6062c4008c8319021e648f2807d04563242640c639101e122464784690356288a63ac67b0cfa32a465b8c81100205ec0c18c9500be050a0b3c16b0cf219ec1348cb700b6059c569c39b29c1059e0b58269196e005c33d867d0c7232ec5698079007a059a569c46b0dc61bb43bd879f091210fc5698cb92446330c2d885b7042232c20b5c2ad0c72010463a816b04d232f4203807923ca1bb43cc8c8b193632ea645c269197a005c31c879f101e330423f8c8b087210fc2474c8b8a4214cc65181930cf619f45e2956d192905ae1568c7500820e9c00b86bb0cf619f4305863908ce05ac6468c81080e097c46080790dda1e7c4078c8f1926120c64d8c8b086a14842998c7d0316064c5e2926318f5326e22091fa9927324c238954509121104645416b802e093c2058041193632f40b590e49937010433d867d00f22004372817b03061bc493190e5193531d633b867d18e30d6455a8caa95a719e433d801f248d288e33c867d055e182c91b9239040b0254451827682d71bcc8f2807882cf2ee464a40178cee19f415683590cfa19dc1568ab5002e05ac086810f194a288c33e8679265e32d401886bb0cf60ab4102813f03160984942401781be05ac0868c9f021e32940cd867d0cf24cbc65a8a2300ca0404019801d00621aec33d8665040a06c466e8537027e329404786bb0cf219ec0bd818b04c202cc66483db086a070466a8cd9002e148c3908166840b327c3308667064a334c1078cc5043a06fc102416b804a00ac01886bb0cc2199c33b867d0cca0abc1568359156a2b3c638811f193e2b4c070816b03520c94669820f2aaa0bec6624ad394460ab433e8677156a0d6433c932f196a336c0788033003a19ec56983d919aa4d9c66f4c718cfa19dc15683590cf24cbc55a8cb5159e0454626cca50cf219ec33e8cab20c205f475e88d103c22332569ca23007e11a40398033003a19e433d863907da01e4376879f091210fc4314acf8cee19f41ac8ab5192d292647788f90246233251ec0f1081e123490d80789447007415782ad1195258e33b867d06a62cec63848cba262230a44dd1fd0911102e15783ed1136102c6798ce519d210040448c7691574da48c48276881719dc33e82ad06b222ac20582ad0cee19f455a8cde918f11f440948ab855a22ac461c6770cfa0d6455a8c70918300d4010936c91570fb4157808691370fb444d8405080e20ac63c489b87da226c14e954d07f2104463a489b8c1619241f686bb0cf2199c33d82af11560f4c44d846304ee3f3c240923916fa51ba455c3ed19ce10440438c7291371aec33c867b07a60184231839b07b1225e8e284611127004c1f1487f90fe404c823821d1b4521fe43f822b043e358243fcff5046a35da436c86d1ffe08f46ae486d846208cc6c2486786ce06a41b0486590ca219c68182251a01219e115823b1c79219672893551a1d2176110896315a5216e7d293f31ab5215e20086ae90ab517c49d41c9839207d2429c21f045635c2423cd1d108e34bc1118ec6908f225c1128d18908340d4423884110b5214636488ea909f288c5098a3c908f40d41178235043e35d2421c97b10771b244a94839866223d2417c3fb07de36e2415c0fd010d209e2b886be9047113c29694089037007c01a83d88fc723cc36489088bbb373420090ec88cb1a1c913433d826e153ca8b41878d8a2302074c6cb118d008e45a80e900461b1443f40e9908e0b54011809b0056006c19e8823030e05ec09d85dd0fc6182423280e9107617a441547e3907220bc21488428bbb026c04a80971d461f8c7bf81831c2d061e19e8023012a025c2ee881b030e219442885f5109d206e19e82d5012a00ac00d8097254604ea2eec33d012a025c95185dc8bf3145c2bd45dd8bf2008a19ec2d500460254015801b012e05040c3833d0bba17e642a85eb109d177601186a5012e0b5404a801b005605040c3881b189a0cf442382d5003600ac0a08095012e061c40d87e3005e4e14a2e85dd2686209a2eec095012e3a94749817f1be10cf616a8095012e006c0158141030e206c42380230d4600bc19e88570bf20fb42fa85dd10a6313428f9385263e348c43648578d4a008a19ec09705aa2174a4b833c8bf3008c2fc85df0b620b5404a8097003600ac0a08187103600b44278211154616dc57547e38136025404b8ea31d2117e616a8095012e006c0158141030e206c4238023019e17e419f913110a6008c16a801b005a1f8c455953d03e64b2444d47e380460cfc16a8095003600b404b88c310ae)) (q (ReplayFast.packedGroup 6 0x14ca9f88b911fd055e6f682111bee37cc1fe820f05e616c40698db102ae37d40d78dd91bba02fc26e8c8122621c6402a8785249e37aa0abcded041e11e426c8da711f6055c6ec4db19be606b40d88dd909ea37d426d88fa9b57377c11a8df69b4f136c0c88211041e16c41798ded1bee053c1fe87190f0a231e26f83e881030bcc069820f25be07146f18ddf01220a1c6d388c7010233e26d3c2f3041e007c06991310a5d363e0478c308db3003c6f183eb0b624da2297cdf7017f33e407680bf046a377c8c5918905e616c46f684010db237d40d58ddb23661c648a387850dd201e400387f51be102fe05f8df919f203b46f4819101be019463d8d8f05e6462c6ef803f042a083c96f80770b6217146f191e503a237b4673887708f237bc2978df49b1f33e40768ded08021b6403e8df50dc606ac6c6d1bb2366376a6bac6390c6502fe67c80ed017e376c0d58df50db237b26b8c81325be02446f146d981da137c23c87fb1be102fe05f819119f2023c6f685b308f6100436c8d71046a07146ef4d718216023c0c886fc817f33e405f8287051a378c6f481cd035a06a46ec8ddb1ac2377c01f8235239e35b6179820e9ac30de48c548c7836237744638df48e9f07346f181c51bbe00b40138d6d0e9e35826b6c1cd1bc607146ef802d004e37b426f8df524fa34fc07f4d67839a378c0e28ddf005a009c1438df91abe358693e8df509be37b26afc27b1bca1d3c69f4cfb835a0582658c30719f6379a5ddc22b17751f2623f8df48ab703f48988dd91bba33046fb80210072014c02a88b91bd637dc6f8840501fa37b4236839519621df43c087730f920ecc21f80492a8a10ec6fa852109be156a6aec46d007e104465686ed0f3e03c4320848c9aa703c4ab14d4f80e20c5c33a92170232444c2564d4d8c7637da119c2331bed352e1cc83e48e2b068403382fb001a1dfc8f087310022082a006c00b001a1c526a3c63f24410a5e23b8296998306540cb87559bb20c646f4474f812237b40358df701c6035406980cf1a8e33e46828df11bba3794236864304f60944117874f054a06643aa8df50f3e330463f8df29a8f37b46fb80e3007e100411a807b1a8e1b8a6a4c6431be1351e6f88d291bba37c407180d323761dec01f85b1012231ec6f683fb25861fd465684d700261ba43948d47018e0a141438de91bf2170c2e28a751bb2137c0a48df505e6478ca1a4a758632058408b8a749a8f019440986f91bb2064c0cb8ddb1bd20c649914d419a5237c269fcdf11a5237b46ee80fd19f2065404880651be2038c1fd87fb09be3bbc6fa86e30dda1be43cf82871bf248b49344d2988da37b2690c3892869091e13d8251048d34766f98de70d661aa448344f988de13e268dc6511a271af42bd4d0d90563792682c06d01fa0382681d2b91f2133fe0cb827f0df133ee200823d07ca48f403e4ce781220a143bf4ce5847a37da66ed217265933660388c7b22fa01dc6ef8039038a010401b92171bd532c61f285b10b6e32c46f04cc981ee0fbc3cc8c9b0c8637da660c191032a064c6ec8ddb09da04540ad4cbb835e056a645c3ef1bd601546454cb987ca32de2db8df6996302041084cad81e201ea654c0f70c861232652d46f194711fc29741c38122070a64ccde319270d746ed4c91844a37da645c3ed010932260798ddc990f11c46f84c83833237723dad2df1bc517ee1538df685534da46f142a788da01ac1fc8c830bf60aa411c8225045e379c6f08ddf236a37746f48197054e4c940078f8e854f320c2fd82a9045e377c11c8de71bba08946f091b51bd2065c31f80f705020a9c127846d00d647543bf809113c2378a2fdc5fb047208941178de71bc2377c8da8ddd070637a22fdc63f01ee0fe423685fb0f3212322fdc63f0b660fe43da86cd0bf5320e1fc863f01ee11b4949875498fb06b40af84ed1be60ff46fb4c7588da37c2626c1931bb92cee59d8db507f6436a59dc3ef07ea372a541c2e922f6288e02e813c92c72a0c74648cf81a644c2227c44f0d7d215642a899c8dab244446781231215149624b852482cf4d0c772404980923bcc2228df08093111c2208dee802f19dc33e82ad06b2005c63a8caa802f059c00b867b0cfa0ab402482f312c64b1436a48cb872a4c9236ac2ad0cfa19dc02482f316760d4c64b824f0daa321c00b88cb1912327a465c1830086065437a46d5855a0124179816718f901260b382ad1186005c33d867d258a313464882ad299e320c64586770cfa182c4658b3b25be083c64f8cb5192e09dc66481bd00ce040c3fe8049053a024438884190daa335c1ca8cd4919731341568c83191601c40b386610cce0abc30583251196007c10886490c5a0de45114c9180a6323e33c867d038a07e2626cc4d1917005c644d4cf0d7648542bb4c838cee5152640c19509ba053a63fc46d07ee1232626cc4d0cee19f4156835902ce005c33086670cee19ec33e82ad049e0c9c59d8963190e327c96092c5192d31360b386610cce0ab4626832718fb46944b14c4d8cfa19dc156835882cf19dc33e82ad06b2059a44ec0911139102e00f80b682cf1aec2bd867d0cf6005c205956d055a19dc55a8cab159e059c62686bb055e336c2bb81ab242a327c0ca8c7d07da018c28f8567144531f607686790cf619f431c8eef0dd21bb4394879f036a) (ReplayFast.packedGroup 6 0xbcc36b8c308c4b1c8431244a7894e2c9a397c0bf1bb2066c04780c3020230c2390cded18ea02fc0b187210dae170c6ec819b011e37b403380c3020200cc00e8025005600c40408c7b019a451c2918f4d0e5e37d426b84830ade12ac58a820e8e432f743f485c70cde047a296cdc51bc9148e0188d6c889f17ec6f840bf9bba14b46fc8c87022a376c0c985231bc201a408a8ddb011e030c01580250102113c07080e3019a1c8439b8def020200cc05f47379bda14b46fc85231bc216ec39b452d889e046408a803318f618dc31985b11bda1cdc6f78bc3087a505c29686be8e6f3a3401580250102113c07080e3104e37a42918de1022a376c061810108e61cdc6fa8c4d011e082495082f318f91cde034808f0e6d3a36015844f0a463a1e6f08cb9994a37da227c115022e1b5c2278366985b1b1c2ae4737833e03343908736889f04546ed8c4d08d2148c6f08069022a376c04780c3003a31ec066877f0e4247546168df91d0e37b46f885bb19720e546f58101006600c412681690a4210ec308844e997311a406a83e50fea32e2743c1151bb6023c06184690a46378403480cd0e4230b46fc877f23aa035400e8def1bda37c42dd839924460f9465cccf907da020a616c101090612046168df4994b0204112822b1bca341467c4c2d8e6e37ba5e1c43d086e150c29b482786d6045c08a83628a4732e429146d78e2a37c2312c0310421148e018820e8187030c018820f1bda00cc0158025003a030c36b8df9050e378ca8c828d1bd20d7418c811f09560dcc1408de50a4637bc21e8ca52451148e019802b004a007406186d71bf20a1c6f19519051a37a41ae8319023e129c2558031222637641798ddb050237944f08263018e040463d84270a4637d489a8df10c4a054426e88271be5054674681508c4b0fb41f791571bd5148e29184df209e189461646d78186040401886d7090612046f88ded1bea37bc5e1821305e638f47438dd909be3d34746d14920093a1e01880c3178632e41094e3d87f6322c67c4cb9859e045418c836297871b5c6f684811bde0e642418df51be2030c065810100660074012802b18f616c46fb83f907ca1df438e95190e6e1c7c08e8dda90df413c6ec46d7805600940618033003a00c463d95190dae084438fc5c317851b5e019810101020464255811d094e376421e8ddb1bde18dc2d88ded10de15bc6fa40c3804a00ac01880811bc20a2c13e82831bf237946f180c3049a48dc31940c5895615ba061cde1051637e42408def1bda0e642418df5004a37c41418de304fa37941448de901960314061810100660074015951906ba376c39b871f23aa431c6ef81bf0dae00fc67c8c8b19713866040815a89f3066427c4d8f832a3772005c1a123ca019c38a8ce71bc61b8c3bd81470016004c37c828904fe37846f28d8f19f238649b44d8f8ab64b7a154c1a100ce1c5470d8d8f0dc647943bd91bb0292004c6f6846d0fea339c2d882a89b1f1c546c780789c3706840038003007e05246ef871923121e1470cc5b10fea37b26a6cded1a9a16cc6fb4d4d9bda0e5423683ed07ca47543cc8d4d101d385604d847f0102341420f4e11995237da6e6c46b090d372e0408dc587120dea6dbc0ed00f10926143824888c311841f14db181020a046828de49b1f10446fb4081810237b26bac6cf101d22e63cf84868e2b03d46ee452f838e097c12640818102378438a8dd9035a37a41448df11bba03d42978cf907f611b445c80051aa708ac6fb452f9aa614ba6b0c3ef24f1354e6f8846d0e2a37640d38ddb011e06440408de100d2377407a81ad1bd20a243bf91d5035e37d406f83ed09f218e46a98df309b20fa49af85b10c6a37e238acdf108da02046f081911bba03d438a84df1bea06c40d58de91bb64cc414482fb1b1d354e1f684191bee470c6f547159be2377407a846d01023784034819101a61fec67c87151bd206a46ed808f1172354c3bf91d507d20fb40434d53917237c46ee846d01ea02046f080df051609f46fc8de51aa60fb41f491d50f3235d42464d539be2377423680f50ff620ac67c48b9810232dc6f047159be2377423680f5010237841448cb70e2914be069808682af03b46ee40bfa50e10f2040c0bf01a6020467c9131003e055a040c52f010237740768065035e37d40d68de9017e064403b86e923ca1ca445c92df1bc6339c2378df0917302046ee81ad1bd20644186874f9bce0e040dc452f8102036c06b8c7b007e01046ef8deb038a0844107869d062e054c66e4081817e055c069801f226237746ec8cf9017e03b40408df902ae07146ef803f00ee1b8c8dd852f032206a43a793310295020667c8c87010200fc6ef8d610a5d020605f808101da064445c807700164d9245cc065017e06440768081239e46dc6ed828d035237a2119c4dd1bd902fe06980bf27c602fc45c8dd901a60c346f3913100a608cc6ef48b99aa622e405f4da78e321e141f44d5381a6083c00f81c5226236ac67c48b981a6051c6fb855b1bca08bc8a58dde817f37dc67c8235047a377c6f3918b061a0c1c05f4157842237dc6f6820f05e616c40c880d302ae22e467c84011b4e37d423c8d531bb2137c4639149029d354e0d6830d1bd237746f380ed070201f437487291aa637c26d3c1af036202fe6ec80bf1bb922e66fb91312326))) (q (q (ReplayFast.packedGroup 6 0xfe42968de10b8a189411782391bbe379c029918b038a0c0c01b871f19ba0e4c1d08deb07ca37bc8ea8cc88c4b082c1538df90a5a37842e285c31bee03f46f28df10c8637b41fc846d0b6237740408c7b0c4a376465487990f3a47543a983e90e6a135c53a8de88c4b14b46f08df701fa37946f886431bda0fe423680e3041616c40358ddd00da00340ca8ca90f321e743ca91d50ea60f9412383e90e6a003c1cc8deb1bd21be46f780551ace2d42296cded1bee37c407e8de501aa008c6528522841737b46fb80230a5a378410580d501fa32946f285231be1082e6f68df70a5a37842db82a71bf2008c6ee806d010218941058de5089e37c40708def08da0fe424183991bea0f94891880e841737846fb802300da020411280e1041637c2312cded1bee14b46f085b70bf635246f245fb9bda0a9c6fc8df7004602042278df11bde1c5423683f907320f948ea8799090e4d0c2adc055226114b66ee821526d208448c48cc11bc6007c6ef9131012237b40358df701c603f46f28df104f60944117846d0d810a9e6fb82a70b6637b2153c2a71be10dc6140877e854f37b46fb82a71bca20ac1b88df31bda37dc1538de507f218ec38a8ddd083237ac1238d4d23aa37d43cc8e150ab50dc6296883f1bda37dc1fc863b0e2a11ec035802318fe1e643cf91d507ca0fa41cc84d909ba37bc6fa8dd906e211fc6d887028a5b37b46fb82a71bca03f41fc863b0e2a11ec30a802301021724918852d0bf637ac20c8df318fe1e648ea83e507d20e6426c87c91bdd17ee6f686150b9214b46fb802301020a9c6f280fd24620fe431d87151bba091c6a691d51bea1e6423f855b993637ba296cdf7054e3432291c27d08da0fe42db8ca90f324754398926a868f11b40ca83f709ba0d1c0078896868f0fdc1a3444f890234121bfc00d1c310dc66ee8199032637d46818dda868f065426e8460810b014c042424788da0fbc399423388da322c708420b9bda378413e871508d217ec6fc84831bea38f46418cb7254108260d181a50ea907ee10a91891bbe00fc6ee8df100ca038c66081c31bce08c403b91e526d234a46f18ce71a7e1d520e1c2f3061a0c1c6ec82a91bd106fe0df8de5038608ec6f391891bbe1bac3a986e30e7e07ec6f4820b1bb20c34104420b8dc61cfc0fd8de92312377c37587532376068410482f30466053a104c2171bc61b4c6ee41fba312377c1838213042e06f41238de28387379411d81bf0dd21d9c27e832d042a0bcc1a3837f1bd20c6c68e41bf823605a68c48dde823700fc6db8ddc8187055c67c40bf841e37b410883950b6237dc6f8871508da32c2006cded18ea377408d8df9089e1b5c00680bf1bb2030c08094a282371b5c0068ded017e376400e811b1bca37c46ee87fb22a233e208dcded023637842dd86d7001a02fc6ec80c31922363c0fd400d8dae02fc6ec8d8f017e376408d8de1001a0be46f382f3041237a46f68081196e05a4648852c82d3046c6f081691bb6030c0e18522801b37b426b811b1bc200340df8df4841337b405f8dd909ae046c6f0800d1bea0bec0dfc1bf1bf2113c2418cb70186046c6f0802b197208220dfc11b1bc237b405f8dd900ce030c2dd83710efe08248ea87311922082c6f28015037e0f946ef8df107f6490c67c4371801a37d40b48ddb004a00ac04080931bde11fc2998b2701c1046e6f886d702d2376c08e811b017e37640618101006231ec1b88cf91bba06542ad8df90e3e113c10982f31861156e6f680bf0062083c6fb855b054e37921b8c0bf1bb237c436b80c3020200c41b88d8f0df90dc66f683fb001a37d40b48ddb0066024c0008def00f211fc29984350dda10fc45c400d806200346f08d6d06e202fc6ec81a31bda137c0b48ddb0186040436b91e10122148e1ae8de286e337a46f68101017e37641b88f4d0e321e148e3800d1bc2068c26f806701861b5c8f08ce70db10dc600685231bc1003605f8dd9001a0bec1b88de8801b37b43128df90b7602fc6ec81a309be030c08086d7001a47821b8c3711bca02fc6ec808105e60be46e28de68c4b1894227c1691bb600cc049844f1bdd189636b80bf1bb2068c6f684df018604048e24371817e37640d18ded09be030c0808c891bba47140488de302d2376c6f680bf1bb204041ae8de905f63d343b48370894f32dc0fd444f890205dc21e41fb8f064a5c1f541699bda02fc6ec80670186023c0cd86251bc21cdc6f2872f191216c40b48df509be11e43818785118e0fac1f68015072a07ec6f5822316e233e20b4cded18ea00ac39b8de5004a0204644844f01c202fc6ec819b011e058c03380c3020200cc00e86fb0e3a54640b4811f0a42129a39bc6251bc202fc6ec819b011e37b406181010056020436b844f1a0a33e46f8871708da379c5908c311bea0bcc17d8d211bd1113e2278df9017e37640cd808f1bda019c06184690902120c3818def1bea37c43c288268e5f113c6fc80bf1bb2066c0478ded00ce030c6f28c890e6e1c0c3c2872f0902120c6f78df51be2209e1cc84df1c7a0f8a397c081089e37e401580250e5d1cde2278df9004a00ac04084690e5f4f5407047218a422c9a227c6d71bda1c842278de48e4302fc6ec86251bc21cbc17c8de705f637a43908dca8e5f37b423d872e8e4337b423d80bf1bb2066c04780c30202) (ReplayFast.packedGroup 6 0x4b44f4482780be49ba3ead07314ad1f264718995024624ca283c123288d03262338543087a117a060c5070f661e2c3bd872707c6032406081b48f6b11e426c83e32a46141a3c1d2e3233649523b4c4752669063602e805903191d9e1d7957c8eab044ca39474f8ace15e239bc2c3175653ca39ac60b28651cce96d81ed03f51cc608781788e5f3f7c2228e288e3b015c05b471594aa17ac5e9420983da1af410492fd05dd1bf637e85cf0bb22932381c87f045221b237eca4f0bca29da10dc87f10da089c10d8d6e8dbf1984895444983c2112416f46d9919611ec36f46d7806200740fb46d3aaea1662360d2db0b550e8e1d1843a8a9b1534ac646258c12446a2fdc5fb20d640a410e8dd68bf7214c6c382352001166ea4b931906e604549b4832a8a5b182ca2b44e98b5619c417743cd879a3d0a271c5852a91129e95a917088934e3c2cd43eb8b16171a1f3c303041a2bfc66e437f93c2531a1b8c60b0ca102060408e511c76094472443198cd619cc19242a98cf24ff211bd49d0b061f52118cb3b080e36fa105c4290892415a104c3bf07a2132c57241fb8c1e16b20e8d06705f63db20e6d2430ca1070e0f5813905dd06fe3088ac882d319c43348322823703ec02c80b9223e4742068c10f2285031e0798370817f3c1c0bf8e008103020483782552015020612b82532005005607a929a801b462c0e2918905660adc95f8d2300c246040f9400b81da374a001c00b05e602046f080151bb2046c001918b1bbe357c3da400b802a37641058cf90236000c071800b1bca09ec13f8de31bd237b46fb8401213a0d746c686e2801702046f0811b002a376400180d1019e082c67c800d18f607ec0058de9018e378c6af82871bbe37e48c581c50b8a0c4c05f40c7801637a40408de1037e00546ec820b19f2000c07181cd06ba376c8e78039007e377c8da825f215d002e0018df1010237840df80151bb2082c67c811b0196031c0718e1b00ee1b8c00594228103046c14482831bd2378c64980151bb202046f380031be206fc1058cf901c649b48a386e902d1020608d82891bd209f46f283890506378c0018df1037e00546ec820b19f2038c040835d1bb637dc1bd841105e6472c03e41bf800603540678e87041633e46f881d1038633946f3411b9a82000c06880cf041633e40068c7b023606fc6f0820903a20c1c189831b1bce08c46ef81c5017f081c05f8dea84670b1417741bf837e082608d82090122023c64c4209802a37640018ddd032a37c4071820b19f2019437c86e302d106fe00180d5019e32e208dc0151bb2000c071820b19f237a40d081bf023637820dfc0151bb2082c67c8ddd037e462c6ef8d7103a3082c67c918b1b5506fe6f481bf1bc207446f84207838a33720e8c20b19f200546ec82f3055106fe00a8dd91bd2068400180e3041633e408dcd53284d005608d80151bc1046e6f6811b0ef637c41bf84d7041633e41fd846d196e0fa200ac11b0ef6000c00a8df106fe135c1058cf903f616c46f68d41266d046e001801506fe082c67c8c7b037e37840fd869b023637cc27481d1041e000c6ee81bf1bc21c8c0718319061a33043a78de882370dfc001820b19f200540df8de103f61a6c3718df101c60344067800d18f6103c08d8c191bbe37ac8c581c5062e33720dfc6e3041633e46a980031be2038c1058cf902d337b41fd807c802b37b46f281bf1bc209f41058cf904460dfc26b82090dc61dec8d78169196e081c00a83e682d308243718de5037e378413e837f09ae082c67c83ff1be632dc27681691be908261058cf91bca06fc6f0822306fe135c00180e3041237d42768df307fe01f2104c27d041633e411184791906000c07184a6837f37941bf800301c6033c1058cf9001a02040ac869f061a0c5c6f38237037e1b8c66c41bf9bda082c67c8de5010200340ac830d1bce08dc18c8de904fe0dfc26b800301c601943bd8df7080208cc0df8df3242a37d423c8209256508ce040800d02b20c341bf869f09ae16c40b48d1d242a37d20b4c4790ef6000c071820b19f201941f5800f19061be20abc041080e32b2001c0031bed030e96f918b04ed00161fd8cac8007000c2d8816909c6000c2db8dec8007082c67c800300e23b846f040038046082c67c800d010231ec001822b046a08f46f08ddf1bce48c48c581c5061e11a4181815719ba37ac95b8dec8007000c6fc8023010200146f0823301c1001600280031bda1fa46f8820b19f21004011800d18f6030c6ef918b038a1a7466e8deb048e01043c286ed1959001600284e39bc246246ef80c31bd90a9e0e882108187082c67c8d5d1be100160018df9041633e414580c31bda11ec00242338516082c67c84690dae37b4002c4010009000e011820b19f202046f880e10e2a10442408ded1bde488c3c286ed000605a443b803f1bbe46241198de082d3082c67c822b046a05a46f04003804637c41058cf9090237bc6f692230f0a1bb42418df508221c541198de10b8a01e41058cf9001a31ec0018041007e37ac6ef918b038a3374179831710dd08ce1058cf9045601f2105c20b0b6214b411985fb1bc908ce6f8852d041616c46f682a71bf237dc011806d010211b41fc80e1090208cc6f787990732138a296c20b0b6237b41538df91bee008c036800d18f603f46f28df108da)) (q (ReplayFast.packedGroup 6 0x43bc26e810f1f3a044c16781c500a64694739918902fe4e2c99388dd025a07e2085c177021e04043b58313032a462c179841907da05248e3872702163e5c59f91a51cd1042e080819505e6052438c878501ea044c08782cf00a6323c0e2846d042216c41f483e509ba003c085871f221e490c140909682ef462c029817722610c6e1f48d4b09ba43fa085c19508da0d1c618810b1f3d05de0298c8f038a01b40678e2902ed0c4e8c58053191e0714036831306361f94086831f019e05da18dd2431e7d0c4e8c5876b07da014c64781c500da03cc5e48e491ed23d847a7846d00d646d4108831b06263d1c2d8838518ce043c0898f11264e1c7c0478193248a3dcc1278281237d319e03580f322da33747b280970132352c7888f3323aa064c6334e4980a6323c0368e489793462c0298c8f00da2f24724c7e5021a0c5c18f80cf040d2f268c58053191e07140368f6117923c3c8a69189061e0c0c2c280cf0222081a5e4cf690ed6462c0298c8f038a01b4035846d179238a634e918899ff04348f9815a97930e0c0cb836b01e62f2408881770372022c67f87228ed73f6c7f3846d08323fac0298c8f038a01b4921918b226246947db82f3019e038c7179189011a1a740bb8101059e043408781131e3e3e0c38f84dd03363fc414091e082ef33749d782e503f105468ff84191c521a742e3858b0cde071402981f90586491412783ed05e6323c036917b248644c48d291b51c36033c06a93df200e05dc080843d0ed63f1c7ed8feb1e3e3f840d084dd02a11dae7248f691ec23d3c79f8e0b08e201ac046876a9c9338f49608e771ce639a472583469c7b3b7c77f8efd1de23b4413f83469c53014c92281c503f2093c1798e291e0645ec7f891a51c3639f49608f729c53442c34e85c70cde071402981f905860bcc647806d28823fc486280f5248644c484d80cf070a401c080810d0e1e3dca70dc30d231538667f88fdb0b763eaa70ac53f25f53846262913688b311647c64dd58a06269a57acaf51ba934866908f2103263c4a690c19b032a3e1203dc07b1a4200f40014297852e15da6fcc501133137de03880370422083c25593269beb1204108876d09561c7a6f9c481086d047e255811e9be3357c96590e49bdf026489c4ded8cf64932681d46f1a0537ae17c8ff69bd306640d18f1e9bcf0be47a74de580da0144a594de3963a28b46f0c1df03c22a6a6efc8e7024624da6a3c4711a8d222e445800284a741dc739825321253776082818124cd376e8a488ca9bb300f4076807698cf024413d877e98b331646334dd381da03947124dcb8a9207be328846301f611720f3c60f03de079c9d746d3852a077c369445d88c6399422e4dc58246124c1d793948f0f53d4a18441589fe456c3c384149b7f12043b645978ba615fc2cb48c98d921b3446449fd940214144fe41ef8b4e4b6c0f785ae9b7b079caa84db19b621c9a6d9c4232b8136c68e388ca925f2644091892e9b57126c9874d8f933623a409189389b1b047c4f44d7181ce029a6b7cd6f1f6618f47f44d6f8c8618ec7dc4d6d8ce20b3caa84cfb85120a148154c89a6f20b725acc5610aed045e08b8cfa8d031a1c3408b58967f064c59f4bc58d1232222cdc2cf0b35148e0c98bc4844b089429148c788f2231a1a3c0f5068d31fe07a8c7e905f0fe44174d6781de42722b9c53f0ae50136238804c82e300c40b841d38b22074a057c591015d3586239935c8dbf152436f4d5f88da35826aec611280d354e13291749a9b014c922444f8136113a6a4c53f289d350630492009a7f039499e4d29855a4902690c03b1d41347634d91a09a1b136483d4b498c162d22681c54125b133e624d93ec987b00bc61e4b2d85862cb255dd15715752906a0b8a40900711c4401476b81e61daa0b8c01d02e12c7616a94ca852f14fca6e406980d20a5a16cc67d1639096616c825899cb17a4a3c4cd980ba45da59fc0e7232104ee09d813f00be3122465c19b167d046e134811a8d8714cc89f462b87e6232a0d2c1a50d8618aa59dc6070c5a529a118c23116760ffc1fb83f11b6508c61188cd90812100c6de4cd9a19e103c6d7423184624342287c50f02b245fa664c60b2551330615893048e07182c1568703169132e63a5825c815b02b407f4cb78b0a3dec2e34c8b99162f52658c611255132b6090959a994b15fca5d4c998a8e14642ba4c93875e322ca434c918cf64c42645cf790f4d31a62bf85d30b79318e2a4857a846308c48754c5d824612fa62ccc5918ba188c6314c598c32186c62c4c6798c231a430b8c669913160c31185be85b3322428182d8991325ac280896c94af132452b436980be0da2643c05f0992455c0a04c8382e653ba153c2a7064d31f61a791d289e71464894415989364b9c266805f07ae00cc1cf84f309ee06bc0ac8f95278d2cbe1618b2e98f711b42444c75808e0ec498380a4989b078c3e98759183354a42cc470383ea07e4305921284371c0c10d42fb9fea403417d8f2497bb0cd44924a8f8d8a2a3a5e9c1730add2c86241863695ff254c564c6cf12ed1fee23687fa94eb06540da4a5987864f6a429ce031ea51f563ea885314b1295e02f947507b1265649f833512a522e600f8031027921fe0ca927490df00c401a9535079e0f62436c447088a4232429ca570faa0ea4526483f8266) (q (ReplayFast.packedGroup 6 0x4746f2875509520d745938296817f462c029913123121a7406791a5009a323c0e2806d017e170c97f82c30e3e444c175811122d204f205fc0bf2316014c8c4869d009a47fc922824f07d60312064c4471ec50316029913101c603548d292431eae3da479f8e0b1e3e3c447b98f610192011c0c984710502205205fd18b00a644c48c4869d01c603548d29243009a0fb42e380bf0b160314064c43f1c0610dc7a984471c0d03168c580532262462434e80e301aa4694921804d07da47fc2e392450b1602fc06286110191031621b80c4817f382404680be818b193c12984870f3247540628643131103167a08f390c563cda05fcf1d1ed63cec7ad8f0b1eaa0a0403581930db1022e308912c809b0fb40298c8f038a01b420c808b0046490c8c59131234a038c8c4869d0626081c02680c5021a044408785850b8650b492281f91e1e193c127812d02621ad4925843f292e02fc78e8f3b1ece0e047a240bf819602fc7868f6f1eba3cf40478193050201ac6a340bf817e1e92065cd6f1e2e3c6c7908f1908da0a0411c90e2817f032c3218385091e380405f8c5f0f2d032e7a08dff1e0a3cd431d817f0d522832062d18b00a644c48c4869d0116008c647806d038a0c4c1039217083203140bb85a31bee2b2c1a340c58116008c0299131231204648c5869d191e01b40e283132486081c06a80d3234a10648da8151032203342bc80cb018a1c7a065d1ff0536032c92240cd8116008c029913123120464647918b0d3a01b40e283132486485c06a91a50832033418c829a8337010c0c19402832301b402984190116008c0e29113244901368c580532262462434e808b0046323c03681c50626490c103921701aa469420c83ed028e01340c8866f0b0a170c9228177236a0a6c18c8267244a44d492541918832022c8c5805300da0714011831323121a746478207159619d4255814d80a60d1c89840cba496099c89a404d828e462c029913123121a742d882f3234a490c0118c8f038a01b410381010222043c2c285c3285a49140fc8f0f0c9e093c16a81310d6a492ca4b804d019605341c78471288606448598fdd070a025a0a6c46d08f6425488390bd07023fa2026c43f068a013426e83e90f02451c0a6404d80ce01347158f811fda3ed47f28fc3011a066c11c8802809b06540a487110e321bc43c2879f07ca001c6b88e711cf201347274345887e038c1c784870f321e748e387650ea60d1487a90ad210e3f5c140823923610d161f38fbd1f5e08e4354834487cf06540a4438f9faa421487590ab07030e143d24347964e15e218cc9e12a3e10f2189c2cf05864ebc0fc429b8d3a323c0e287e923fe171c1928207248a07e433782e72836133c13a86112495094e236847108d643a20c8cd6f0c8618ec84c86430c763d041a3908a82ef071417581f882a31a749c5942d07ce0c6208cc05323161a7464781c500da386c18b820702324c9c8bd81f882172a3450e829b1485025e5cd85271751022e0e2805300da042c0bb808b1ed2386c0a88f9d012e04549d781f9030345ec107415180a63f9c75390cb032e386c85d83811dfa07140a891a51ce505460be810501ce010c8ce8c430365022e0bb810b00a6323c0e2806d2486054410885c52316022c92281f9049e094c13282d5058644c404c917b19ba1c7c0718e1b023a3a147888e0b00863772045c1512316071410885c30b621714921838f07da042c0bb808b08da014c647806d077216941e18191013235b49d78acb1bee0c4c6a78e851eca3cfc7888d4b01ee1df437881811c1609945ed41818086060499c41918322014c392c0cf226106462d283b902a2462c0e282110b86490c1c783ed021605dc0458053191e01b46b693af0322046458a4191a75e0ee410885c30b6211b403583ed1eca3cfc7998acb1bee0c4c0498d4b01ee09ec78891d50efe0644a298701890615ba0a8c1c502a10e3e0e280cd02a30544107431f87360c7a0a8c1c502a2084218fc3c3086d03361cd805300da07145a8809b191e08442e285c323162c5416684ab0e01022e0298c8f00da43bc7788f611d4e386c7ed90c9216203d40cb838103721c9439587290de21e7c04580fd001a09a41278d451cd1022e7ed80f523160c7c18b8197038a0e3c844827f063643e4108871f023245b410390e70116205c23580cc863711c49194177a31605dc7f381c5042205dc20c83ed0b620c6c236872d0e321e141f484dd1fd51cb61798177021610647558feb020613740a6431b82ee3f6a189c3b9012e4ebc08e8b1482ef042c20c83ed00a6323c036819502ee462c179831326d216c40a885c30ed61ff438c91c70f0a1c9c18d92e302f6060c73482650e590c6e2d8809908da0c6c46383e90736137458a8ca322191dae77f8ef108da320426e8da68627490c8c483ed083205dc8c581510d3a16c4179810b00a6323c0e2806d0626353490383c3058644c40678cdd020237d43b591b522f51dae07a81951c7a1ff48a4876a8627462c8c4815100a6094c2d2831322611dae18d90752192439c235889c863711b418d431381f209d2129d1890d3a014c64781c500da07e41619131234a033c13a92170e3e184488983da82a3042c0a84177838a083c0858efd05e6490c8d28e732582093c4f08252821710643b5918b0626051c0bb810b220a) (ReplayFast.packedGroup 6 0x6493e476b8032458a3b2c01922751d4e00c912081c300640704037803200da397c01922251cb600c91148e3f19f431247199f9202ba388c123124d1c3e1d789688dfb2dbc19246d98c22480a35ad12b03a51aa605d80fb0c991a169798a9c8d03184492c464b89fa15ea31ec5eb0ba2293a319c5df1499179e2f386fc860f0c1c96f462b803204cc57b45ef821a056a2e6c58311590bee17d8deb1e463c9a2e2c3950761170e0f6860f15f913de306836b8a92480a19dc2bf05b50bde1b582ee80e304dc96b8673220501b609b92d70ce6133a031c6092405009e09e82ee804b390c11e8d008033509417b84f70676009400c88490672207200cc32d0b862074196806300e201b400c802704424fbc10d45c3aa0e1ac44188669281d00962e6833b09ee0cb42e18889104245145ae85c50c0e13cc01245c580c60064013940b03ed170e03194011091164e24995d28b170eb42bf8c8a8a4f0a3c12ec0a104b913dea12952d05ef147417b44d5869e1ada255c54125e112a674485190cd6489222fc85b03062192031c063065a54b417b8063065a54b422f851d1191123e23683e286d719cc269433b908a1b1c42642f780da108a17ac60f1555036e0cc81b480df04dc881867305d5018e03188c908bd018e9868062804b009400c8aab0279018e35b80db06f601c4037882900c60cec17a848f05ee10048258f4a85ef01c4037806d1af20be469c42f580c601c4037806d06d60bdc17a8d3308023cba19dc45f01b60dec4148063095201c4036888510be0cec10d885d10ea07b45ba44a990521ac434a8697107a174c254836b104912a624790c907c2220a23dc60b24050dae1b5807100de427c17b82f51e61117e23d845e891f01c4037909f1bce413223dc6c51131117e22f80db00e201bc44a847b2b8222349cf888f091e1a5434c837b112222041f0904b1e960bd4797448f88be1ac444a447b912a1adc22fc45f113111de1168d8288bf0cb422f95c100da14746d944618a8e17e222fc6c511290fae08a9323034e4f321f3c3e707d6313c2f68bd887d717842ea8bd087cf294c53e85d315090e061c08dcf194e43ba1d0d02d044e36421c7c6710cda19cc3a285ca870b018487d4381a43a20bc6e1435fa2d60d1633485aa863319ec08884c519b10c5e2c481c50b510a9686190b108f20a92005c6031b9243f48738fe100163d92152d0b11f8a42ec7a3800b1b4506ce0d9881e85371ae432442399fa23e4c0be8ee88367192c0c1817d1c1905260a4859320fa2f3c2fa8a7a829305245f193a1151905262f7907d0bce294a08fc6c513cd0406050800281930f641ea860d285d031662e81231911029e053848a809b0134042400f912e003c23040bf811a024c70b408b941e28242aa8a04809b01340299243231644c48c48319248a0dc402981c5009a047c8c591312312032417392430d3a02fc0a38319248a093c2d880e301aa033c17991a507da01b404580c5036618542e3858b13d220fc21b8101062e08e414d8195054a1c640a442a588e21e143cf848d0c7642249cc908e85373ec470f829b1f5908e623882810c7e0c6c3cc879d0f2a471c3a982a5068a0e0411c91b31f050d16033835f032a0d147df435fa59a1be40478f8a862f019c1af8281062e3f0485a90a31caa065423b92ba862f0e047e583170e5e3f9c11c8a5a87030e14387435f9f663e2483f8e4d10da05fc46c43459f76388414d8fc0836702fc0a3811f038a0134029913123120324173918b0d3a03149218319248a4694045824f01aa033c17983ed00da18cc2d881470b8e34842c589e9086e04041a2835f1f32422c86b8fdd216606cc735435fa7321e048a38148868b051c690909121b23f8c73790b91f3606ce1c2804702fe06ca18cd1ff1a464ac208fc1c5023e084218bc63d0c7e3f9a0bbc69f09ee50b43398176823f01340e280c9023e46048c5411f823e071402680c924860b848da8053191e01b4a8e941306c64b7c1a59131234a034c9a7869d0b861c7c06692b9222d0a7e52e8c090bce300214ac295053e2b7a189c6850d010a6e023825388d6110c24380a7a3fa029a103c091011a024c72341918a2e151c26a4181a226134a0bbcbaf17cd054662b86c718a5047e02681c50302032208ec09100d611ec8eb41198d8a1b2c60540cd8cea032e25584a9006d02fe05f918b062e386c02991312312033c0268c8f038a01b406482eb021a33fca928036817f462c8c4869d009a071405f95910193014c06440bf80a6462402681c5017e03260fc858525fd02fe8d28053226201b4921918b019e03548c480bf236a03240658319086e51a4922861104e9032e1d08baa8193032c8c580bf05ce46d40299189234a490c02680c908be1a7464792b9282603344c486cb1315033632881190c160d7a065d18b017e0c0c02991312312033c9218c8f038a01b4066871f019600dca9284a90239032e029913123120334067806d191e490c8c580bf06060b9c065811f1596047659392b10233505432840cd80da014c89880cf2312462c05f830305ce5284065c66f1b19032670188530192381a05fc0bf018b462c02681c5018a19c416192fe818b462c029913123121a74067806d064a03142c289e9021e05da062c0532262462c8c4869d01a6033c0268c8f038a01b497f867505d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22f433c8355042a15e489885110aee1a8429f84ad04362422088c67905d62bf409e85a3022118f608f863c804f00d4019802103ee009a516d44911dd047e08f854b27262eba511c673059229b2503c2e905e204cc41049f78c560bba447c62b10420baa08fc00d00462ebc08f888f077a348c1e483b91042181ca9e81e9189e1a8c8aa810f06ae2d72447c11f175e54f459d8cc1179607a4293447d867225420d2c47d03491d2e17482eb0dae288a293c24d0a4d1a9e163888e8bd7551c396452786ea504a232c9f71701047e1de84651b2a51a4691953d074e0f240ec81f3038a287c0068527231a17ac19c811f0d8a2a6a08fc11f0d8a2b3208fc11f057e33fa2f5c6c51551149e30385eb0d4e0ce436286a50a4e27b45868b19163e19440509159051e32e43d34527a9ae1d743af874b0f52149c5009159140d149e2838bef0a4e1942353c00d0d8a1a9c3528b5313e2141c5784a1f8d364f922f5c6c50d4e1a944ef8a2d0a0e299a232c4650d8a287a232c1f5077a00343518a370d8a1a9c35284650bd62ca40ee83552022145c75e813f1d6511960fa83bd001a1a8c5168a7f259e078c3ae87d706aa404428b800d0d460d54516813f1d6647d42c084652772299a51bc00d0d8a28dc2f58b609a4354e42254d1d8ac2283a67fc6a51863048c9bd43bd96120ef49e24b7583d21cba250c54f026e2e3403684cf09421d4a581c6111bd922b659385768beb1b145b343bd877a17d21fec3fd1b5121a633d88ac82cb059486988691b5d17a65818da1080242aa1dec5e9077a2dce33d86072621231e09f8002877b0ef49a683bd0beb17d454743bd877a2dd42fa88c693ef4f5c28389f696b30d54a0543bd877a4f122e3c2bf14f90ef61de85e92a7a1a8c5b9843d8a3e1fc21dec52d0bd2161434d85c72a7a348c030802315e619e40068b5903d233fc06683bd07aa462c68e43bd8c0e0ef421e8dca96b3181c8c38c311b9615245ac843c99ff19f41c74c158cf2168c60a4cf5877a55aa5adc111027912b65ad918703e612b48a0442189fa108412c4ce580b201740c74cdd8d462e0a66cc0cb0a69322640185aa801b003464485f1142d32de4848ca78d8e2412651c6c51211322ea1786bd196e15da644c00d151f1b2c5474a698b5616bc3378a6890eb183c43a4c5f81a60ada0b4c6690ce219bc33c82a7021a056c0d68168801b00345d0c52d14bd29163518ab48bbf1b1452285df174100360068a5e987b1444211400d801a2ebc3038c5f094e46048b881e9189e043ca4b400d975e181c62f86490ca2003415993d50c0e4ecc34e953d079207cc18b93e4801b00342cdd153263100365d78c5f0c0e00342d48c3d0cd2166a640c6070ca200741e495771879003666086070ca222f49d9869d2a7a2d6c5dc800d27c9317e5d786071922317a633c305254d317e5d78c5716122ebc30392e90b0a30c45d786792905315e33c862498a30e24a528bf0989f008c401884d0b4d310e401841e987b181c01185af176e200a0b4c589042205a2618c607281e49cc2d44c15898219d2600d49304e92f9e0428b710b5d2dce893930496131b145b98b0897b32c543048bd91b9510969d68bdb08492f8e58a860928fe372a5ecc61527952f3e29f86be8633008c18c4a87806a00840fb463d8c7a1b1453f85df18a118f636285d10bd62a1a319cce50c7a339431945c78c5a171a184c309064d2f2e01180e0975f1b145d7432585960dcc19245e98d8a17a21bfc7850c9d0c96a4b931928ce0dfa0a9c69d064a054c9e44bc9aaa624c25d7c9090bd626f25d5c67b0e5e214a1bcc37901c1287e50f8ada973b1ae432847fd80421ff25cdc423290244c25bac6c5148b1b34522430985860c240ad810d05d52d4636286cd148a17ac5ce4b2f8a0623ea577c13915dd1bf616586fd06c51c5613981f904e917a638a85f50bd12cb600b91aa8bd317a453f44fb8cde13ea58ac6090c912c469bb84ce95f726ac280899c95ef18b42e4409795ae178c366809682ef05540bb4aef826200da572c37307152b7e36586cd17352b5e3659208953b2dbc1954a97841a2efa546c10d064d2a161bb80e094fb124c0918c89097129a635e84cc894b12944324a5b821e04f2527d3c514d1283e2a38a0e949b142c6d54a0f8a1615d236cc5490db128369a68a9693d300fc43f47878f0e55120fcc05903f1254ea33832a9193182c64846338c662f2a463c6cd12a522b624d8864913b0b8442f489989a60bdc250849f03d6079401b43839b360e0c6ad489786aa0e4244ac0fb05750e161708384912307fc76347118e22235a447c8b905dd22360bc87310dae08ca444c51f19e9221607d80ba8633182c3ce86508033006418c418180320602441c0191bdd05de00c8176819b006406640cb8032032a440c01919b1079e00c81e690eb00646de420980320822360c0190d811cce00c873290df0064437475580321d52436c01913d1219600c954a907f006441f473780321cda42fc01919b9216e00c916c90a7006458a484d80324b6a424c0191829211600c8afa907b00645a8483180322cb2417c019162120a600c8b2e904b006493f482180322bba40fc01915ad207600c8ae4859b00641664817803251f21e7c019079d205600c942a900700649d747fd803230f23d2c01924711e7600c92368f0b) (ReplayFast.packedGroup 6 0x3e9c824903b208203b423885b3256d0a0e30485ff2a8a505c152846907420244141822720d23eac6f4886c8bff17fc83842839b0a36446ad8d0f1a862bd414180e705f24722625c05d228219d4440858703ed2ec652a86c514a521b607683810e4e479469f807900823902145c2830516364a36fc1ff1761096612c86df18962eea36fc2590dbe21b2625c32d0bbd21b69dd91ec8dbf147c1a786df0d6219b43adcaa30e951b7e12c875b0a3e0d3c43686b10dbe2f861e981648adb15b41ec425984b22f369e180850465201e68985a884b30964351851f0fe24d3209ec033004204f230cc6cb0d8a2b822c9c2c5046653bc02f8a5a868742fc7b6906705f20d0a12cc619065a2f3440382590b2625e2506c1651419164e4e685931335201e30c832d07220cb4358866d05d20bac02e813d021e431a2ffc5ff17c208a440345ff847a089c1d0906b0bfe417a61fc22720d530e66b28d6907de358a5e5d2191795201e4038d7e870303b40dc416582ca0e0260dc05f00c20bc25f0cdc91b2217fc6eb4ab98c322ae4ac545eb8cde19ac2f543cda316172a17bd3c3010a2dc417b40299cb200a47e243bb89920eec1e64bbba78602141784b418ce6134255cc519277517a62f48da321760fec8584309869e45c4161869906ee462418447af95de0baa30ccbbb09fa0964990834f16ea1acc33686950f5e0bac31793c30c3251847a48ab92165186630c8b411b49186630c8c1b0c4613fc61c4bbb97761d245f04a7394ba10a453945939352164c4dd4be1939a2eee1a7940117c230fc9d186b10c5e486433690c505d242cc04292c71b4a2eec8244c3f97c20d3c9d191290d6218bc33682e905d6021402e813d006630fc1ea84f706d130fe85386170c32271261ac6c713792ff636389aa97cb1b1c4ce4be192ee269c5f089988d171a2ca604be189260d3c4828be129be2f344dc4be18bc24e8c4e04bcba8c22f925d1c5812b3d2d061ff90b2938f124c61f45df9746271c2ef49cb85d20bac02e912e938f271c8f64181878a14e45a0953f0d7a0b9c0c049c7869e271c27e9128938f0d3c9d1851d138e18bc86089bf0c36272a5d9d0b3209216dc8624baf875a55cc5ea45df9746177c8f64ba78bd22f2a436d3eb03da2ebc17845df869e177c89445e7974e2f822efc9c70a32265c1a7939f10da177c28c85e717662f362e18aa29767312c5fe8c35179a31442ec8b8d890a0ea420a45e78b222ecc1e985e72149177e28c85490bbe0d3c358866d0dbe1d2a436c34f27450e9624e83a5073614ea429d32910da214a0c0c1e903010f2e1e58a168cb3196425e481d8132025413b46b58b06188ca5d42058c16026410243d1971a0bdc1e8881c879f07b49d393eb05d20ee41e48820841308249d381ed0d6a4bbc5c683d110410c5618a8753079d0f361e682ea874b12741d29030896312c49be4d398d46477a694c06f067a0efc417464782e2191a67fc8f90d0a23da67ac29d2786063a551caa3058a45145ae94ef03e2296a65cd45b12ad2a5629f847a837f507c41e81be9427284c42781df152932066ef8998944719b45114b798d8a2de2628cc4b07c22f32399d3a70c1e16a433887328f8b03d4a144733aab2211235ad3b10e6607ec33881c28c6703943e243cd8ce60f3227dc66909f50f9e2a886b4863718cc1f340f781ee0c6a151c02d0545313e07a8c4e836f03d40db47fb81da1fea1e7c315079d207e40f8a17867a285a250c33d094101b62a7806c95070e747084171806605c218ac58719e902fe04780be822f0c5408b46ff811a1bfa287c6970a1d08de31182368e6f19f439b486f85862a0a0ddc0ed03751f160238fcc833f067c3e248318cde20c2151c01f10dd00560cc801481df03bc1514c4f88da49820dbc199036d08269d382088e674e9c39945cd8d1e1732417c82f140d300613386be9797429485883ef21752ebe02f927a96eb48fc0ae82c905d5207e19e881e969f18342d443bd8d960ef2590d217163f017c1ed4b19875a0eac4be4afd8cea485c2628bf6876f0edc9c84af78a0a267244fc6c515f5140e28189aa879b0b1c57783cd10410d0e83c90bf0686419a1dbc3c7076e2bbc397889e9553152c95c810f03152a8e0f486a6942f04dc038910303e22dd245ecce50e5b09a498d463d806a1cb22efc60d240514e60f884e288cb30fc24b8c4682231b2c0888a16877b37e44d3413b821e04ea18cc2bf1861044608883190c160ef445e863c88170b14554431982220c64305840b002e0e1a205c37102210c66088840b01a6035418c440b881614e4088440b881604441de852d28d22d42205c111001a119420585398a5a177a205c60b15ee083c20580c282eb05d455185390ce62df2551c1750a7521f63058c011a511196088863d001a1a8c29683570b862a8c691953d074e0764352887d08c92aa63ce825f10cd2a8e088860b17e1119635184648c7b2d442968110871f199c1c7411f9546383c5a78f768223047c088863d0c0e19245f88483277929b633882c7059228de401940e895b2c843274111895a0ef431e8607117a047c982864917e232049ea84830cf2003435180230af244c4288841f0d420ee4410811118a228dc1779153282528de351800d0d4204f4089950a895b1b141de811f0c7a320400686a30c0e19245f8848327aa)) (q (ReplayFast.packedGroup 6 0xbf40ec82e1231607c40f485a50b46059c35f84ef098e4c0c2b8800b04ba2c244bc425d9612241c2f089c28017097458286030016024c152940500eb0c54a0e827d00ea060c72e8e431876382a18acd2f1ab6060c68742fd950211dc11982f18992304a14bc06d08ee2a0428583d284bb2ec4907825d14e225e212ec80510121d1c39d823f05e2097414b42f1956e07fc54f41b38ad2159c3b540ff83663452037c0ff09ee01ba13ecfe707f63f6a037c0ff00de0b8445a834f00da19f42a486d92a4e1b5c631857709d62c0442f816481ff01bc07f81ed03e202f41a782e70692462c982827c852f1b7c59e40ff80de0b9c03687cb069e0f4c07f852d141909f6984825910d903fe03782e700da1f2c1e988b5069e52ac506838d0ca21af432780ff0f0a15da12cc45f108d08e63c2864c841307a40b3c58501df2e1c2528036809301240b38ee280df01bc27b823300de0d2403680ef0a161a9c609953f04262104036850b18260d3c0b28bb081df01b4037838d242201c6a16880680df08cc171806d00e2142c353806f0db20e341ba80ee80e3318c037c34f04fa05241a4806d00de142c353807105de0b241e9838d041e46541ad88410faa36e480e8f571fa208e44f4407180da01bc28586a709fa0d3c13e814906920f4c196838d041e484442087d51b72420c7ab90551fa21fdc47f890705fa33fa037c34f04fa0524036867d00de0bbca9387cb07a60e34038825880df0d3c13e834904121a9c037407180e210242018dce80e336e420790dc80df0f4c1be820f10821f540378071120e141447c420985c60d3c13e88b5069201b49d88cf9149a21a4104427d846609f4353806d05c614b429380ef94d653bc1268561021e0a5a038c0ef00e2015c12780bc84fb01b42858c6300da29343e58d1d24ba14b4535425987a619b4339837d06b652345a284710fa9082692e821310821fc403740719b6a414c038908081df36d48299081114201c680d827d01dd01be9a68a5280db2f34037834f16ba0964038937f025a0c5412c806d00e21b640e98c35137101c612c806f069e01c41c8854b05e222f495c407184b204cc037834f0722152c036867d18fa1cb40c586bf04d605cc359406f8686096433e807126fe152c1c8851f026e01bc0c78c1b070e0eec98e40718686096428f8071079609641a1851f00e204dc98b92b900da19f41c3845b02ca4d340e98bd080e309641a1851f026e4ae42a788b500e2285c10483d103e202e42d2857701a60354a19856e80e309641a1851f026e153c95c88b5069201b433e838700e2016c92e931d041e0cf49029344867b147c1d38149065a13f496b952710820e3c48383130b9a1aaa038c1370a9e01c4255889919ca22b405c41698b0a05a2184c5ab09d216242c3862a823b04cc17386c080db096408e806d06120cf43038aaa867b047412c806d06120cf4acb83d2867b0bdc1a7833d15aa0eeca9593448613096428f94ed15e619f41848fc926890c262a78af3026e4ae402d83d7073e460492e820f25ae19b42568c9085ef153c2a883d280db047412c82f715e60c2409b806d14f2133a184c25915e6047403183d2823b0d0c17b825906fa177c1a793a326fe0e441c5940b05620c245ba82150aee1e149689203058a45145ae915506ba2a1c0c2811c8bbf096428f8af3067a04dc038910325722264335866f19ca53b49019245095b15dc98e85cb09590d0e295825885ef152c12cc2590686151c17b434384b2177c1a18a7b098e4e4c12c83431572177c29694ed26892ae61a18259157213241194ab99a6209621a1c34315030d3c37f4a7b868611de1a7847694f3127c0308a77a9da0f5a535c2c529de149c39841d1a19a074459141b38366087408f45cd90121f8440287d30b9a50349be8a808b9b29dc53d8a6b0b9a29e22efca290bbd1ace45682b68bbf0d0c1968ab90bbd0d0e5dd834286432dbc190434386864512309cd1b1aed0d0e1a1861304b2151c3598d3127262cba359c25917ea4c3c33586b30dfd2fd612c85190dfd2b8e5fa8c0d0aaa2fe2309c25906862b8c0308d310a8e132417588b510420eec309920295c70964571930f0cd61acc5064ae384b214645064aa18c5e05942f38ae3154243e48708e7d1bae11b40238447245e30fc8624ae39ba2442c73a9065045604448a786ae95a32b445714bcb935226d42aa89d0823b05944ba811d11e92cbe03084c921f50d0e12c837d0cfa0b5469b917105d20bc45ba82c71796084c2a39311055231f410d831b2a4e2cbc1c88263068613240b24bcb9a6e0ba416391710ce219b410785ca965f2cbc48345e79796179a3d7c8210f5d34de1c882590cfa09ac98845b59a6e16d42db90b29a6f40f42d990489a6742ec85284471cb1346e81e8c5187f64102436ca8f120d1bfe0b2952684b3096437f875ba78608ca37fc25918fa147c23bc7f12a4d11c62388d991ad6088c8044471a06611dc7fe43a180be2d6a013c2e300be009c1ec42a59946241a145c05f07b10a1e525894e850719b43a5425984b20a0c1a7851f1a360a0c1c4852f28250a0e5ae825905ce0b94a05875a823b0a0c152828704520a2c6d08d9f1aaa369469b8d891b3a03d42db8395032a0472143cd511afa35ec6c38d011a6635cc6c0839508e216cc14381950dfd0a96115823d207a) (ReplayFast.packedGroup 6 0x41b4156953d176e084c03685048ae700a451486072a7a2edc10984950ae61b142c98a6717de2804566872d183915ce0368029092a5262282c6a30e1d12562b9850509fa12545148a5f0d8a14045a145738ae61254514953d176e084c52f806d02221a8c39b82ad169241b43a3870f13ad1d1e09186548e6f15cc24a8a292a7a044439b83a72a75195632a94650d551cde39b88050d56195c3418c3113dd1cde3ac87a318ba12dc4eb951513c515ce24a806d0d8a2bc224ac49514521cdc03689d52a7a27ac0ff868714be044449a85730d5620243f08bc513d91cde036849511de01b452f8a29092a2edca9e82130c0e1a8c39b82ad169241b438747378d46164c3628b0d15362cac05081ff06aa38fa2b9c06d09fa14142808b06892b28a40148111092a1b1434386ab100a1d6490688ea892b297c27e84950a021b144fe450199822e6a24ac50109fa0afc343920d0eae1b14a9e860716d219242be86db092a2fc4241857328d630ca399c60f285d04ae365812b14660ce4576472d83fe07740508e308e1f0d5456046ff8d0e2e4ca6b46e186722b9a014c029078a145c53440298a8e0aa4014806d0d5328b419c8167867e248a095ca33145500a6365806d022219e4354882b00521614a9e87ed151e1b843b0880d0d56059c67c87cb0d3604aa370c91d126e535c4a6402980521a8c036821506aa086a014c6a9110a297c547806d02221a8c1aa80292a751ace0ee93888d53297c03686a3112d1a9e307827889871a8c4f241679baa25da053c0eb014d01b603687330986059c03644c380da0bbc5148a5f00162d246608a590e3906064a9836280db060445a864f0b561acc0c086a7074e22d43278b69046604b40909145065a207c08886e1285e51a44018a9709861aa403693bd0a22322c92b83130cd61aac1e088050ade2c9c3d1951326c64edc1c6835d0d8a020425f8acc8dc31a8c0c088b50c9e2da436fc00b26951a9e0c088b50c9e2da435386b389fa1aa629581808d4f1a8c3538181074e08cc0909145065a207c0888b630d5620143d184bf2a191a9e8b8934a8c9f19c42c3858913ed177e9b4954e8b5b1b1429c4181830245c452f459381764f54354453995ee25ea271ca8b12cd060636286a30302130c2c9800b2a760b1411986a729de296c2718b630242451419681110d962e0c29c89c70bbd164e35385928987451435183568303451411982c5116a1a8cad393b10272002c42683c5030216b435e850d0d42130c2bd45398a72002c514860717e214443a74539801619f434d8585071e14e45ad82ee8c6b1b1423ec47d1211180e3648a908bbf1b145c18afb0dc21aaa1a0c46100150a5647f834112b9042e14a810a8197032c39b45bd813216f22eeca390d9e29422dec023012a16f22e6c461278516f604088412211168633e925a8b1f469492182748adb26d4214898a866f0cdc49e426384c60e3214cc9dd14ba028450e421993b635f410c8d96852b0a545d48295053114f6a77845f222d14de162836710ce2232293c0590e59128640f8d290942285c1708c1489f72c7c63882ee85330a6455944f784264b1ca4541c383860ba40f287ae89e307a44268a3689d704e4434433d87c20cf2238c8b908e1139e57584011a2912b692e92170b1d12ae1718afc800b00fc00244a591163aba190c32106c511de278857488e353bc398845f849a219a1e8cbdf176a10a45e343cba2a60eee1b0886706f50a2e264828a86ef19f442f82ec86d7449c328435b92d61c3c4b8428b827a0a2a1a1c5e52ab90cf62bf85bd2626166218dc0d50c690c562ee841127fe370217ec5370a7a1af4a4f8bc2852f173c4e642278e5e0eda104d55b12c906ce050947a823b1b1c4c440758e5e2d6a037c4fb01dd01b60b6837524c9002e5e6807500da465c005939f0a9601bc36c82a9023901be33e937f072201bc29582b701f64ef495c8aa909ce13ac8a282e51895047e50381e503d6223a03ac00b072201d4005806d07160ddc0e5869f0586129c8c091710cfa21bc5ad89cb00560c9c8c4858509f606cc2b3884880eb002c1c88075023e01b400582ad03962a8a08fc075055a01b400581cb058a1d2a03ac00b0722089c03a81ed0db219f41359311001601b49cf811c80eb002c1c8811f00160bac113806d23a2462c9cf820906b621b403a9308823f089c8e8918b116a002c03682e500ba072c3a584f7023e1644609939f1541089e00591448413002c1c541cb8a1634c20d9c2c30e95047e33e820880eb01d44b1411d87a61bfa03acd15044e047a013c3f5203d002e01384f706d6002c03691970cfa2a0422d8075277a206427582e3104d01d62a8857a80df06cc9de4027801619f414b8027070e1694119867d00da465c2a5813305c64a9c2bd84eb2779009e14b800b00da19f4013838704660b842d0852b277a139c2758674804f002c14b88b5025a0472005c00b09ee002c36c82fd0cfa01bc0058a8126ae0e2445a834f069201b426b802705c20b9c8e8918b00c21b5c0fb90510ada21a40e58b01040e53b418d84ef2a4e2c1430182a500ea4c22013c2fd150201b4285802704650bf6631800a84fb26e41d68998801711dc14b8a8105e2002c12ed2ef03da059e33893fa801711dc54082f1052e13f40378389051e22d41a78349065a01b426b867d275a))) (q (q (ReplayFast.packedGroup 6 0x1a7c16182e91396462419341bf825a06fa343c3730df91a1633383868bf3037c31b45f1885e297a2b5c37b16fa4ef2217c42f0cfa0914514854b0c961c6229bc54b0cfa2f3c902826b26824f72217c1110d5210ba261cbb908cd10be12284c30a6e02cc30893bd085e1544059818b0c2214cc89a4537848a130c63184fd015d130e26185370d8a1e1a29bc4c3289914169028bbc89871a8c5ac859108fb07d418942458d8a11f412244b18db21d2a12dce430b7639a2122c11104b6091438f8a28866715242fc425b848a096c33d83330c224c42199c33304b615ac36282450d9653b45b387c115c10cce122825b0d4653b4a1e425b84b64f842b586c516a652d4533425ba7c215ac362833304b627c2199c6c512a20afc3438581241a1d1c3ae87570fae12c436d425ba96a277a122c591048a1b144c6424594be0444362847d048a0d0419942458a0a0cfc1998a8718e21b1452586870016076449084c31842280470e80a10fb61f5c3a6880904b61aac12284fd15f6385429b44c38d0e1a1420d8afa8667044426183330be2130c19f81d90d820afc36293a9180d1b063628b4a8be3130c3628b0c8987044452f86c509861b14360833f0be21d3c3c3c6cb0d462a3c5b394b523d91d3e46481f48be30cfc0ec85f116a6299ca5a8c208d830cfc0fa86a30a5a50f232ac5550a49138e36284e2897b0ebc25e433f8caa297a199c6c1067e0ccc5174737814210a4736472d8c2a539a387c1e3014238ca37fd44d067e2a3a32ac655062645c459b46e19306264c1d4897086b72c641ad46c18dc22892341c1e30be9195e196940a8cab0c4c19691450d51133e2678b1127ce1332172c2e503e9194e2ea8ca4874b15041d242cf8586288a0a9c2cf02a50e1623f878685cb0b941c241a5851a069227cc0f509f1102e45a840a8c330ab443e45e58bca162a11bc689046d046ea97811a8c0b1b1442a45f185aa0ebc2cf87db0ec217c22f1c35d26e50c4e18985058a5a28a2192d2a904c70dcc131931886271b1419285e3163a0c4c8b88505001a18644908c4d100a18143ed876105ae195c06e86aa8c8f11842514619862645c419286c50a0a151c2f18b1d001a248462688050c321f6c3b082d705be195c09086ab09fa133c32391c10a62525a323c7cb0945186600686058b32194c35584fd1a61178e362831322e224ea282c98d0bc624ec58e800d1242313440285050fb61d8416b86570d5614e45308afa8bc724ec4c6800d163a178c2f8875d0fae14162cf8505075e299a2f8c85505bd14169d28e9d0a09178e56689e7075e048ca22431382220c4a2c9c5930bc618122c9ca190be22b62285c1e115310c4e1898ca28a074e3ca0c43138a160c4a192c6c5005226f2189c0290d8a0c9428189bd1242077c0058a6106262bec35588050fa638749d28c070a0b0ebc6104503864a00a436286a30a063784282450396522d842c98ada864b00a43628503064a08cca4789bd1242077c4c6901d075e28042fac0a11c75140e36280290d460d5409f89bd1bc2140a2b9c3af0b3d142e1a080290d8a1a8c1aa89bd1bc2404a281c8551d6514064428b7f01750c9601482c5046604f427d43238a7e555a153c83d19b1094e0aa82a684330b2c54e836282cf03ac12940298052297a095c9db04323592014c02915e628a2014c181005228a427e850080530604230802900da140c156812a805300a41b983250302142c2888503110a00a4303953d16d254ec3248bb7273a19c433493d1074e1064108832b06462dbc19688b702cd142e2818885005201b4088850b2632525c126803118be50842bd450b96d245843234503a60a0c96036812b822204aa0c0c3250a8e192c0c044a38a0625ea232d22516223092192c5ad03030604192854f055200a40c0846515e6544c9de83250a9e15ec285949702da546c2b743258302186419243bf8a964ed2192c02908ca060457988610ae6093498c418188ca00a40c08585064a0aac0fd8f8d0bea183c13b80990b0a07ec8f383bf09450c9601481810b0a19e419245f5822201b40c0953d02572cdc095449585960dcc98c89e1064106065148b73005219e42fa860f092a22ac9fd86710cd20dcc5e781808c8f04fc83c90251cee3bfc12a86d482cf01b409f86c500da04440b345f580524c6412695350b1216aa251c24b17550fae2a385770af6142c59343258d3a0b2c1b99319292e0c944f084a307d6531a2b9c01f006254d43604495966a16ba232c02906730dcc1c6416786721a0c35588050f46059a19cc7c9183a19545954167906a03fc475412b8d461b2ca1e8b8319021952014c06d0052059c09540298052059c36585f480530ce406e802886731b2c24a80290672044434386ab100a059c03689370d8a1eec3ac854b18ca311c605938d02421f2c0c484652a01125608886870d56201436580290eb2059c24a806d145653a49fc43398052059c08886870d5620143dd87a30a9615cc36586a319ba1b148f681190672311a2b9c06d0ae600a224ac029092a18663078b16892b00a40b38495022218642c9c0dd0dfd15ce2a586468a0b0d54809449582ce01b4a264339aa6e32b48b9416795e600a6014806d145a0ce4014806d02cd0ce6014833300da0ce447740298052125428286c516a5141624a80292a62297c51485731692) (ReplayFast.packedGroup 6 0x6cc0f8c2d1010a05920d9c1b304664f0c45c821302ca07da0d9c00b06ae14640f8820d010a08c40d942539d161342106c00b041a0d5a110cb4105dd07c617381f1278608c445c8213278607de005862f0bce17ec2ee41f180160d5c98781518cd63a22098c1ed001607da096c13100160d5c0a881f10d5a50fc250953522ae04b432782330cfa12aa0f8c1f102a204c40058357041a1694555420d944e0bba0f8c15102620b9c02f8d1310890546098815100160d5c0fd86ad0cfa146411981f105c2054c95341fb8cfa054c178416984b2235a0a8c15104ba05a4170800b079507ae22f817929dd05a6119815182620b9c005835702a2304c306930082a3132c2bd413182d20544005813103d607de9688b6b260907ae0b281b380162bfa0b4c2e706120b9c9e1800b06ae19f40b486ad0b5e16ac9ed953b0c1e19bc15a911d108218bca4781650bce24344ec8a510366291a0b4c2e700160d7c1ab41538c1a446a0a8d2ef03da19c40fd4131a78602145b884e8825b19f444e411f92f627141f089aa819b534448f40cba07a11e482240758a7e14d2037c819116a033403a8819065a01bc2c28829253d01be065806f026207da037c0cd00ea1a7c40c9171094e01bc2d092bf105901be40c80cd00ea0b0c8c084eb065a19f4a92811f00dd03361968819019a01d494f917b00ba04b2098c32d00ea1a7c358412d83d204e441440cd819a01d434f80cb065a1ac40fb40cd80ea2064196832680eb04c434e80750b0a2064161867d025a54f4691806103d20334196932715060baa03ac0cb103201d4ac981f6825b01d419681310d3a1ac49a540759032460400584a722e204c4161832d0dfa01d441e84f119822cec542815280eb04c419688190586460437e820d22e201340058075025a310c0a8407582620cb440c82c323021bf4106869d02a205a403a415181962e7c065832d02624e8c0a84131903207ac248813115e620640f5832d253e0b0c8bd812d101a1a64248934a83d708840f584e284431fdc10481eb865a20640f5822103d20b0c1b982110641088640c832d253d07ae40c81eb0263032c196813103ef0a544dd413185861a64176917b0262203494f41eb9032460400584a722e20b0c196955f03d604f4258886283d70cb4434881883cb23644bf897d14fa24a209cc6790cde161c09c41cb8c0a363a09cc69f059a094c01b4101979226ea05dc91f131604fc6c780bb020223a2074c3151609032e40c8591019600b400d832d01d21fdc94f888703ed032e40c82c30cfa16441968221019604e40e59525023d072e8bd883f026604b494f82c30cfa2a1c92294bd0a961a7423b8880837f298400541398196088440c832d0272072c037d29f03d645ec0f287550586272c52d867d00de4e2c1b38571180104e606588190586164419681cb0e95032e110869d10321fdc0748591065a04e48cc929f22f604b4099880703b2079409080cb163627240df84ef133504e611087f701d204e44e480e90fee266c1968819058645ec09e929f03b21bf402681210b221734638898b084256ba2e6c67d0c4a562a09cc81902720cb4161822122f619f43fe81c2827320641618591065a04e43a544ef8f46262a09cc22110320b0c2c8832d22f64a7c37e813924891246196868680eb19f41618675094e01d48c0422190321fdc33e832d04420c9c2779199253e45ec099812109223f249a544918d3e20643fb867d01d216442ff860310be27244cd859124b618942488767131513be196881904421734360447789de11da2ffc5d710dd17360e58220864f1a7c16191710016462428883270a5634c44e542218fee206433e80e9065a1fb4110919922f6048440f934b0c4a27244c58b8110021c5a110c7ed0fee03a441a881f0fee03a440c81210cfa08849a5860b152a18946488b1b1392262c3b38b8084431fdc0748819058619f42c8832d10de4a7c3a5805d150e173492290510c4a180c4e48221294a2dac21b85fe90df042c15a8846906b2064161832d05d5207e40f885f106921b60d785768c07180c5214869a2e2002caaf88678a2e108a42fc5d5138513ae09884ea908f18bc42346fd8d3a1bf2423cc59213520f6a0592be906b1b24521481f952217546304495a816125240cc7f7156a1fb61968ae48d0f0b2c343931906e61a749b483208fab1b24492474f8e9e24d2176c2c305da45ec3ea81e5253d142e3f6850b14351fb60ef81e314550bb616188070fda0bb436b880da3122cc2403c2c3253e45ec099812d248a2cc23fbc69929591fb645c87d584222a3459847c18006222c12b8ec8818b23e446680c511dd1eee47b83af11f11d1e3a388ed03c2242a24ad4b90d3e125209ac135078e440a3d7c51922f10cf60f1833c8f47569425e47878d1e174c9df931329810cf62e9833c89ff13fcab4474f892613fca6f471798822e2a313c0f10c4e1c5a3a6d01720320fec61c40e989c603a42c88b37094e45c482893188e8f078cac346fda97a043459843bd87c2408a113c591142503a6113832d09c6502c07442278dfa1b6411386fd065a4a7c8bd82c30cfa1644271800b2abe0ef434f8b2110f10ef68bd940b077a4a7c0ec81210d4604645c195af23d9089e37e832d253e07948bd805d044e002c27146ff90aa1b1c64046fd865a2914a0586fe8d83)) (q (ReplayFast.packedGroup 6 0x55c0bd817f82fe14843988f8683e33e9c07c8e3f09f641040718447008e313c3cc879723aa1dd437890150b8a3b9c0528f2d095e3b0c0bd905881ef001482080e3207a02a471f80f701fa40bc7d3835d2076111c02390470c8607c43cc879723aa1e343788d5f02ae135c390435da32603da13dc4d71abd03de002903d01523e9c71f8d77208211b427d80e30bca1c9c3cc80f72076121c59f843f088608367c380a3814640fa0abc0e301a63d440528d610a9903de2368447090d02a627d80f901f635dc81780a91ace411a054d041207a11b427d80e30dda1e7c24680fb205e055c82040459b9a40fa002d045207a001471f8fa7011a01ac820846f09f6038c0cc804509f21dfc2f28d7701fa055c817404581ee4104237820d1aee03f4817827f04f640e481585bd0f2e1e343788045207e0e64221876906ba3e1a022d04101c6179c0228ff522a6093c1ae85dd0151179e21f84471be60e6c81d420d8332410423784fb01c603542f287990f8e121c246843f0886111c81f903b0eda148461640f7a08211bc27d80e3209203dc81780fd1aee08342e6d03f0886179c243420da09203dc81780fd1aee3e9c03584fb20821734106880f0bcf17943cc420d81ee40bc7d3819901fa35dc820846f09f6038c06a861f0c42083481d85e50f321f1c243855d087e14843b645e589f6177e8f28d3e8b9b3e9c824808d208213ec27c82818c76411a07bc08d00d6410427d82810c7e13e47d34005a07a01ac82284fb208203ec8178fa701ee40fc049800520920a0431f84f8800b411481f80931f4e03ec817806b208213ec002902b04f613e40abc643208d001681f80fb01f235dc82081570b9a35dc74a80051fe9055e820846f09f6038c37186ed0ef61e7c911848d0b6218e418d40f781f640bc820846f09f6038c0ab86e30dda1dec3cf85df090e03dc1c9843f0b4337cc824415781f640bc820846f09f6055c2d045df89f6410407d902f01ee412423780e3091a18e407c8d770fea16c418d41579f4e03e46bb904109f6038c3cc91d5000203ec81780f91aee410406a82812092055c21b8393239a1fd20abc0fb205e09ec81580f91aee4104058845322a640ec74a81568bbb05fc7c345cd84ca454a000c0650f321e548f28015000201e22dec4fb208216866549046881b1034823454d9d8613be277903e8a0b060c8d38c2689f70fb48208613207a0fbc5b8903a89e3104c82344ef82f605fc7c3810f1a5513aea1b8f8689c717bc79644d1862e083a265cc9d0d7d130634a869b0a3d087675f8d2f043a3b1a258c59d09571ea432c44a78a962d246728702894b01bc4a288fb07b20cd40058958894714140fa44a194ae0f4c22d92b889233af42f88d8e88f3396485d8da3218634cc01d846f014d11de388896a88bf297458581dd157d050e00d802b10b222a443d88af0286048c02444218076010c6974167a1764d4c85b81671cb1102e237847521f90f6647d833112590f362648bb887971b1c49b438f89820f621afc7c109490246048928881df00bc1c780ee864f0c9c005892706a320e4037893e866f152c5de4327959201bc4ca8a388643160409182dd0eae1b6c249933f12d901b60f6806c862b0d2c06442198596177c10c43098d3a564217bc92305e32f7447742ed8946293429c42e382061c12170c3510d320d62166c6070cf2192424093d1281e2f3c3b642bb8882326c1cb92dc8547087c14c428b80de0cdc558425d831e062c08792c4844f089c4278af903ba2aba12ccac714ca2c4a119c1e32515054e33c8152844317542bf85c0841b111c892824683f711ac220881083e30fbc63d41b3a3761dec26f847911261d0a0afc15d02be007446741698cfa485c27d413393561b1c4d3412d81a60aea064c00b06ae04b434a80c902d204cc250858503f606ca099c00b06ae04b4099816903f607c433786950a9619f47e48ce524b505a60058357019204b409981fb0b0a12a40b441fb8d2a0f320b4c13305c2002c1ab812d0d2a19f49a3812d00160d5c34a80c902660b840fd867d0bd602148c585c917d20deca09950b1aa6097c0b2816883f7002c8c585c90c5a0f2c305840b0ca104ce096838f026507c6005862883671a5427493e50546083a099c2ef0193002c1ab812d05c60b9c0fd93c3026604dc33e869503e2083433a863d019206ca106c67d0cde1d120f8c00b0b9620fc0f885bc83f704b410681fb05164f0c0d941fb85ce07eca9f420d80160d5c929812c83e3033c5bd88bb057504b645a800b06ae04b428c823283670594106416982d207c2096c22100160d5c0d9812d0cfa097414a854d04b24d1214ac62507a509761108085001608c442142218466002c1ab825d27862dc428c822084bb002c1ab82330a320972119c1b3046608340d9812d0cfa18945f0425d8fe2083212cc54708f508ce4158b7f010d0836005884283e328e43648a54836706cc09681f100160d5c1688b71041a0bdc33e86bf05ee12a41e9845b031d083633e82e3026e096441341f183e21d6c0b282d0836704b400583570cfa06cc5b882d1041a0184170823324de096635687f0846708340968e830465083609682d103662dc4005820d04660f4c151821304b2210436c82b484b323e447d890111fe17944824233801612a41ab420d96e207de14587f08367) (q (ReplayFast.packedGroup 6 0x11c76180eb80263e9a052c0471d86004e0c180128087410c81f80471d8635dc01e9041081e11bc03c8a3d0dc61dec03e804320760226686903c80fb40fc240814a8087410c8208d77081e11bc0238ec3007a01e4376879f090e10fc3b685211aee410c820840f008e3b0c01e80790dc61f0c2378a3d207a136436385588027010c21f903d002601f482180890736029426c954520890296820808900260e6c021843f208e029431d85a0814b410481e846d00fa410c20680eb091a1e643c586a50a11010e820903d08da01f4821840d01d6011c761804301ed022603e9043002641040238ec30086001481f8443022e35dc05283ed011102960238ec30086410481f844301d6029437b879f1b99045e207827e80fb045c6bb86131f4e410403e8012822f464c009d0412076004c054c3ef2079004e820903b16ca1bcc38491d5008e3b0c0218013096602a4092903d16ca1bcc3ba91d50dde111c046806b022e0e546af824707661b4434781db0b9e0b048ed40a9808e3b0c08181051e5a3e1c5b7827b2079004e5b286f30e1203ac02180a90026049a08bc46d088e0fbc08b415782ae114c0028f8d008e231402d845307360f6c662800508a64d8c30783871f19055e229805b07364c7a0a3c005011103ce0798712827b040c26f855f0e85044e686956124a903e626b84df16de3cb202fc0471d8606bc0d58f2d1f4e3e1c0be8a7480af536c90d81fa808f011c81e4041808236da023c0f92076017c821804707e2015c2578547099a044c09e8f2d09ba4e6c3d9877b237606cc80288cb208a13ac81f413d80ae151c07c805f099a044c52684af20760e5482183f10f6a06da02bc047000a04f402b8e3f29f2051c796810d0db21fca0a3c00500be410c07c903b07e213740a3841d12d9051e02f904309ba051c02b8e3f01f240ec27a85610ad203447c385512081015e02b9040827b017c82180f920760fc402380050e3a38fc09e903f088a055c79690591aee18cc69f81ad0dc613643b790451ac23e9c0d7817e82af04f481f8005008e1c7471f80f92076017c82183f109ba055c1ae413d800a011c38e8e3f00be410c1068f2d09ba04f40658fa704de52dc7c3426f9b622cfa106c05f208603e481d83f1008e41646bb8d3f0dc61dec68690451f220a4209ec05f208603e481d83f109ba49e43c087b70a120444823405780be410c07c903b07e2011c002846d0a9a03ac02b84871aee1e643f291d5202a3cb207cc05f027a40f410680f9207e208c2bc420da07a017c82183f7208103e6002835d08e6011c002813d08b238fc69f86ed0f3e410407880f9041a121a0a5c281209104f602f857a81f3011c82080050e3a017c82180f1081e0112051ccc52409017e002914d1aee40f402f90410c2611b4078805720761324051843f090e046c3cc40a380ae40ec0788047000a3e345fb8e3f0736173202fd03d2082145c023813f027a0fb4002914d1aee11b407880572076017c823811b0f32121c2468ca9087e18e481783db079e0ada02bc0470a9a536c90d8810808f05ec0238e3f00ae06147d38f870326028c81d904101ea06d439391e529b603e46bb40a38a96052c6bb80a30af5052e0238e3f1f4e06147c3819302f6410407a81b50e4e47940028cc51a363bbc7fa826f070d011621f84530089011e0bd80472076052c6bb8fa72082184c03ec0e51a7e01f437490450e52036a0a5c0472076028c29540e3832a29d426e814b0e45011e02380e71f4d011e0bd8005008e3cb41f18c11208240f41f6846d01c50f8e0bd8d771f4e0f8c53a4047808e410c0bd8005021a485482287e51aee3e9c0cc81b507c713ec39342919f0e102469f86e90e522cfc7d3404785223cb40bd903d07e2011c2239040808f011c002827f0fca35da148c3e30f020a4481e43e382f61ca453a8fa685234054820427f9a7e039494a420d888638fa0a5c77b23760f8c009814a80fb03d401d8d3f0dca1ba43788729014a4cec59f843f041900060cc80f50f321e6c00091e50e5234fc03e8eef070238fc1488ff523a240ba063c005018e09fc82487852071046e6bb800523ca34fc03e8e3f10ba086c137811a8aa3376c6af454d800a10fc223871d1c7d13ee8f291a3208d13be30392d109064e8c5f844e39306262c2e8898486bb45346bb42978ba20a5a0f8d511133d06de65d9044835b0ffc0abd5091a7d045e075889b014903e600291308153111c63a408f800a4a3c8c9903b1f0e3b0c082817d0326023c90a904501520fb48209047207a032c07a806b01c638fc02780f902b606b481c8f8f235a40bc815956726b215442bb40f987da05f426b8d5f0f02475439487991aea06da054c087000b00140548e3e81ef56b405240e3888e56b45b240a388324f0a003c197032a40e408b8f2c800b3e9c0038d770076001427d90411b6e1b9437486ed0de21ca43cf8b3f1f0e03dc81d80e3087e110c05140e389f6410407180d31ea202942438ec308d613ba07bc0071aee00ec27d8db70dda1e7c37286f120820014069844716ca07ec7a8854c800f40f407c8e3f01ee410c002904103e240ec003843f0886495c81f4007a08211b47d380f91c7e03dc821800509f6034c62787990f2e47543c686f11ea23b0c0ab800707c6135c26e84e282af03e471f8fa71ea23b0c07180d3014a) (ReplayFast.packedGroup 6 0x40c01b80068083011c7618103000e410407a8001207e11d42458799238e00de3a1903c802700440528e3f2082000481f805700f9004681e83ed014a38fc003904101ea0664000903f000a0e6401b903b0026410c26c848f0f0247543948010806f000481f8399000e410407a84750882015c2438d770f3200248ea848e80270fb40528e3f000e410407a8199000a106408d872700231e6400881b48013001c02384d901f2137c0479042800f000481f800708d64102003c007208600242788d77014a004c71f4009808e3b0c82280092092001401b9039008601140208cfb110606ac7c3817d035e3cb4003904301c640f2022c06b2079010682280092092120c01b9039008e3b0c00280a51c7e0254020817d1f0e06ac0704041832e000481f80932351002600480a51c7d00260039043001213c40098d768013002481d803720720a3481e806b2082065c000903f0126001407a8e9b23521e7c008c17b008a3e32004c03720720a340cb80072086000481f8093008e3b0c25a80411aee004403380091e5a013c71f801300961104820404b800240fc1cb80471d86012c1d887710eee1dbc385842d024e14840bd817d28ce3e1a027c4451ef90046000903f0126001c82180372072065c14680411aee011c7618011002638fc073844529e21bea008c007208600dc81c8011008703d48204011800240fc0498197051a01046bb8397008e3b0c25a804b0efe1bec96687090eea1d0439183b1087e111471f804f20da2f6c0bd824f01e64954817801126b20924815404180ca1024076918f008100de0039043208a000481f80471d86001482080a501ea38fc04a8785209200dc6bb803d00ae103c6db8a3d20761b8c376863f00b61cfc3cf902f008a02e49ac8527049e40ac7fa81c1049100de00390432082001482280a51c7e02543c29049002640f4000903f0732411c31d932523aa1e6463f401387da0a72003c007207a004c044903a8027001c81e919318a235da003c0471d8641140548d77007a03b403c86ed0f3e1b8c38d91e500be40f482080a51c7e016c0038f2d032a02440d591dd1f0d001e822805f014a38fc02d80952082004c021896d207a000481f84730732011c76180a91aee00f407680790dc61dec1f2868f0dda1e7c8f2806b09fa024c0028cc5035e02440c98007032e3e1c81c811526461e1418e9049242e16e401b81bd0da2041c08487b10931024604a8001207e11cc1cc877b07ca01ac04980050df2031c070902f09064124048861f2056028c24440a980be004c0a3407d853a35da02fd03b0026000481f903d08e6011c761904101ea110402b84871aee1e5c3788f51053a38fa021d03d000240fc0238ec309ae13b480280cb1e59004e0238ec3002640ec02583ed000240fc81e839908e6147482080f50882121c3cc91d50eea411c12383b30b62164414b8d4109c5004e1f68001207e40f41cc847300d6011c7618005083241046bb904701ea00f403c802302361b8c393877b07ca16d43c29039032e339c815805f110500060238ec31f4e00040098e3e8003000422b8455198a1afa000cfa700fa40ec0238ec3000a410407a804301be11a423f8481207a4114054904907de06640da817b02fa41b405b8f871aee0074a6d92b7000205e4371880f0a421f0c30d855c8197452461340438196010c02380eb1aee41b42b881890a665592075d04100fa40eca6d86e90e52032c7d380f50136001402f80e081973e9c82080f500fa40ec8228199015206d40dc817b20da35dc20380011ae902a681e8723015201f481d872723ca536c6bb91d5208a3e9c02180471abe03e40d9808f811e3cb2054c07d015240ea060d06d1f922f6a051c43f26b102261f9904680fb011c761807d01d638fa03ec04300b6001422980b726c60e6c2a582a928b9010e07b8e3f0086013c04490452086011c7618005207a136403e80b7087e114c820903b1abe5394773407d81124114821903d09b2032c0238ec300fa3e1c08280f71c7e05ec089903b02ae114c0cf8521208e36fc2da85c91345010e0449045084e010c8204089818203dc71f80471d86410c229903b096a012c8208403087e01f47c3810501123fd405192550e1a1de482385950769028e0238ec302fa3e9a044c0c101ee38fc0448455014502260238ec301ee38fc060845320764104747843f00fa3e1c0828005022e022405a4117808e3b0c82184b50096100c02780591aee3fd4a6d86e50ee61c1c1da812901e3078c50a40c1808e3b0c92b903b08fe01f47c380f71c7e410c0608021009e10d46bb85210812148c7d340c1a4ae40ec07b8e3f000a02dc044c17b1f4e011c761904300fa3e1c08281930f06410203ec07d208a02240bd943700661b0a044d041208603dc71f807d208a11fc29993d32076011c76184b50096022479687c51f4d022603e9045035611fc04d8005022a4a441658379065101f682080f71c7e410c21380471d8602247d38199018203d40da87270e56471c3cf8b4d1e5a069c078903b08a61034407807d086d03c607a8199036a1cac3cf809b084e0014201880f00fa0382044c0f71c7e109c8208043208611bc0bd906d087e114c81d840301e2121c3cc91d5011103c682080f51f4d010e6bb80f1008503060238ec307260e6c81d903d096a0fc426c80c081ef))))) (q (q (q (ReplayFast.packedGroup 6 0x1adc89484f311f6002c27e88f90b8e23ba012c0790d921b1c21f804b008e0cb4198807f051624e442589cd0016009433982c714da019c1db89bb13360ebc0348885072101a60348e6105ca38ea034c32d045208f4718955f1a010096005804700de0cb417482eb2956557c8c580691bfa0be4012407f887e011c037832d267e1adc3588695094a0204005895f132a01fc3144081887e24cc493893700ff0f842f085011cd101f60258047065a076403f833103be01f435886692ade24c45b4893680ff0764483890511e613cc35886950a0231f433488ef027e1d1c5b48eb7000501f6025832d051624e4425800b05d226ec33882c70592322203cc04b12120cd419889d1065a1adc49d800b12cd01c66c788c680d301bc196810d13964a448e0406780de083a025c06f0c69011e033828b008e012a009c06f0025019e023854b065a0e2c1c8852b26fe4ef40d880e1102e341407d818f03162aa402f8a61037e0c9c1e6816480bf06c45e9404f80de1aa45538938808f0354196805f0d6e021c02f832d009e0e2c2a5925901aa403c023806f00be0cb43588695009e0e2c33683bb042e1adc42e816511e9011e037805f065a1ac434a804f071619b41dd854b24b213cc35b8067008e0ba460d82670b4a4142023c06f065a0854023406781aa152c03382b905ea0f72033d5972a0e0f4a02fc28b277a159c2a5832d072247a429580d500de017c28b80670cfa480c16282e9039e557c13585c9083e49dc35085a502d1019e145854b065a0e448f4805f00de1aa44e8806729ce53f2033c54b23d20354a898067053656a2033c52b0a2e152c1df816f00ce107c9b183cd2571019e5ed825c80bf0354196852b277a002c27e85670a3e19ec954805f064e0e442958043010e09b40b284c92571017e2a5871927260402027c54b00de0cb433b86b7225213cc8f586b109fa130435f800b00ae013c38c9507042a128c10d88fe80af0a7412e404f864e002c196839102ca128430795128097012c2a5832d0d6219b499f9259170a013c1ba8391277a20942b780fb02e64dca027c06f0ad5012e2a5832d0d6219b499f949506c605b43ef404790ba2ab2022c6770c490106037892305e201bc02086a9127101062a4806f065a4e8c32b8041126213bc2bb4041924624cc2c8821511de1d1c0fa94c2806f28141f089fa802b19bc2d184d280270cbc17b400994ee5352003c0070d960022008c9171262077447f4009800e2b7c1ac8ab50012142c0fa90128013025c003c2b5021607d40668ab51731001661e8515000e29640148011000a026404a80090c1e09da004c023012a0264430808110e5001600980150792106400385150cf200241aa80371a260012004c007234a00542ad80fd0d4e0ee452c80d5086e106400880290a2a4ac4a428009021645c416782ef25a601c2004cc591386211c72990952122110c00440158026001c28a85ab0b5e4fa433885870b121af4286801515d20d64028862b14b653ba00ac0070b5e1af42868a5927d214542d58013002200548a684e906aa0adc19c40158b12161c338802901aa01fc07e824d086e005432782ef14b60d9a00acbdb04ba04fc6c7804906be2afa009c011000e145400980410b564fa433882e9156a00540218ab48083004c28a804080870adc1c840418516156c00ac0fd0721004e0038013002a16aca9f85890421005600980070792106468985a9285e0c5c09c821280274694008800714b200a428a8a1f0002004c898855b0b5e4fa435e850d00a213a495c8d8f00063acc1518eda8027270c06a863100250046003953b07920054898400780a61c940088053000e330489840078022001c00ac0fd2609001e008800700a6213443a82b32609004600380532262033c42680110b4e1af491a4011800e014c89880cf01aa034c921804d143e14541f683c3078a0ee440184190ea6071c5dc801106360c7c00a89c30222385429587c91dee05e43e48f031d9a3b447558ec71d2e064c0344015a2620c6c8d284d71c260054009931906a9005603786a90029004628a80532262033c00383b90ea60d64145804d143e0c6c0098040800f145400880072695010652f89c2800f106c20c80110786013450f851507da001c9a889c2800f168c33c805322620c6c06a9243234a00dc019802b0062013426b84370082384c41081ed049a001a01bc02b006205da003c00726ea005408880370086096c2218118802b31640218009002a33f42218e6b044a3912021ce19006e43e4781819b1cf901069218acb112d004e0098000806f418c88585bb21dd005683285b721e1004e8b28bb28023106c2d281cc801329742ed8c08800f0bac0878366800b16bc2d483c90ab6033c42640019f4e001400381992082029407a8e3f002640ec000843f1f1a05ec0da80090e4d00060528e3f00220004032807c8003001c82080f5000240fc23a8199012600dc00a86dd0e46492201bc0371e5a0104004c011014a38fc81e8009053a184a004c001207e0e648f291d5208203d40238ec3091e00245878d768083029471f80132076016c04a8007208203d40cc8553000240fc0238ec3000a1c9c3cc81b5037244cc0bd817d052602d422c8f87205e0984134811528ce0a9c0eb8534806f001c82080f50332010401b91c70e4e492201bc0471d86) (ReplayFast.packedGroup 6 0x6631c8c57000a0fb4982801300324ef423085790a3a006c442802d005e01a472b402f8c72315c00283ed260a004c00c93bd08c215e428e801b110a00b42888bca805b00a408892432176368c7e28e592186203c2ef879880370fb431c824f055e0f3c09f801b00520444293924302ce53ec23c401b879e04fc12786391b1e3b6476b8edb08de008c0f3801d006602dc898843b00e2347c76a803b0886029a00cc0050c0e15e4288851d0c92185462b80190a5a0d6403681ed27f615f4aad80791759006600286070af2144428e84fd00264ef498284610c920fb462b808100320d5c5b582c32a7a4c9c0f4853c803300142bc851d18ae0fb42309305277a004c27e851101020e2445a8a6d00320484177852f06c1006662b930507120b3400283ed08c24ef4009857909fa14742888081110a18e400c80290a5e0b9c103801a8033315c00283ed08c24c149de80130c0e15e427e851d0a22020445a8a6d069213441668471110a0bbc0018019248600b40178d2d04563b12040c8850b2218e409f835919c60e240e58003011a006c0178ea91df63bd4073844316162afc22f89ff17da027c15d9446805f022c56880a115c500b67808efd1dee110c571401b8052044429792431d5634bc7808efd1d9a3b7c032828509f100664428003053200a408892431a5e3c0477e8ef70842102ca6c400580320014303801b005a181c06f81ab03624c145f8953d04be0d92016d2d100321c040d585f9000a2c9c3c2953d22a60d9200dcb270ec90066002801b0032159c43540198d36348c2c2953d0ad2315c30387650ca203f461e802d0f962f5c00c402d80c2161433c83d525d254d48c382d901dd006e2b385690f3a4c12002cc572aca181c33c801b005e02540678089267e00140418af3005a4e9c35f8c910ae20f540a186c504622292016cc572aca022499f8005005a2bcc04a8a5f010100b657980cf0132186404a801b005a002c0f98181116622a445f887110f6216435988728113036406b856e8103008c4398859117e22a439b88b280ff2bd43a883ff09b643da03ccba5172e2e2c32a8b7680c703fc0318aea806f277401b812a80eb01d420983ff219101d61fe8dac80d3262c9b788e880cf0dd41c64063938629bc1f08a528063422482e8f611fb643244588dc2804b009401886090a86480c9c981f48063150c018943f2a7a009403180310c1254f42188bf080972a4c5108a1103c628c2020cde314fe2b6c0ee8b2880631824018804b0a8651bc21986c300821afa008c7470021012e0188609004a012c2a181ee80c718242318ac508b9012e0b98041070d011e36489bc8083199c1b34031808200c4299946e806318240128041049a075401889e1086610c404c8543008e1c7c58a81450aca50e431b844f0ed6172c5df869506f6058452f8353019a086c17d8a34808f514417e40418c1247bc30490210cca0f0401285430c12487c22e40258c12150c020802502ea1afc00b804704f209cc05888830c99011e01286090a861afc9c98d5d0082011c1329020808f005c33382050c1209d41b080b10471009602086090a8614cc21880470d7e199c00b8b7d06ce1e940588024808f01042188533013618241698b7d06ce1e943ce80b104f2150c9c98d5d265d0106a3785430c12514429a40258c1209d413c95b10496216a009c06f065a012c009894f267e1adc89484f30d621a544a88945127e13f44a1866b0cd219fc4a583e1092600948b3915b0d8e154c2aa85570f4e1e844a689470f121f843d684e5008225242e9857f18d2105420b86270b81010629f85350c0e4c0c6a48bf0804b0e9c1d683a9129255ac4a040138096011c196802511d24cfc35b84f30d621a5447588dd11ae236c471801311c21e1c4724013808e012c01288e9065a1ac402080130d2a23ac3638be311cd01060238025065a012c47486b711ae1ac434a88e3267e23741f0867f0cd219ac27988db225213f447588d92a860ea43d386c722ce1f5c47385530aaa165c46f806711c10096196802500c64cfc35b912909e61ac434a84fd0cd619a433f804112d226144c6897f12fa01a403a83a7281e047203ac96907c225f436391671312154c2aa860713024c0c03a40699306174c2c5404180c615243408063065a1ac4334912909fa1a54279933f008e01a402082bf00f22f8c48e8999134e29f40ec81e3169e26e203cc06300d2011c020832d09e604fc35886950d6e4cfc5fe80790d8e271203ccbe50c720c9c1f085d902463bc2020c93b00820f2a034c063065a1ac434a86b7008e002c5f1862880c70094025898b0a92013c03c86c700c62732012c02500d2012c196828b28162734363807880d3009421f832d0d6e13cc00983d300d2502c421860b065a1adc328807d90560592034c02500260cb4358869509e61adc99f843f064e04cc1e98069138226e413e83e106864352034c43f090a30d458c834321b9004e19686b10cd244a435b933f0b864fec307801300f202141ec9259281614fc2b8832701d21554561833111f9009621f804b065a009448f933f0d6e44a427986b10d2a2484489890d09fa244433586690cfe2464aa183e107521e9c8b386c70fae154c2aa891d0b2e245448b80678a7e181c9818534804b028421f804b065a01e436386c900fa009448388f3267e)) (q (ReplayFast.packedGroup 6 0x24e4017c51918c500b6493893b087e000c2a3893100364f8449989390d1215fc2cb85d30a1e1f4449680150fba0f843d785c1124607fc477401ba7c224e4929801b0a3224aa00dc93127c224e492986950a2652c4496892711de17b43a7401992624f8449c8515124e165c3e887dd0ba6144c47786c9124a45e449186b5126900563ea893a800b152489540038cf2181c5e78005002a326462b8019002a00bc3038003005a54d403b8211003200540178607000600b400d933f18ae53ec33c806b00ca01dc01e805b12da10040f889a30b6e35fa032c03d00b6181c001802d18ae00bca7d83a7002a006c00c807700ca10041fc83e1137e26bc4c2820b0852137c69e4065803200540178607000600b403b8c57007a016c1d3807b12e625bc4b5897512d2160c2d985250c021364975403d80b6181c001802d18ae00bca7d83a7002a4cfc009801b0032001433c807700ca12a41ea839300f201fc035803d15ea020c03d80812201020e1f083fb137e26bc4c2820b0852020626f8f64807b00f44b6406ba2ae4cfc0ae930d0d32319a01ec06b03e2268c4d2883722023f846e48f6507be066401e80ed0206471409e82370402497a03fd15729f63bdc76d86ad254e01fc182815c80f300bc62b8019002a181c001802d00ee0194254915700b653ec99f80050aea44a48b5854b062a1a640ae80791dee01fe9f881f080f311dc3e483e12991016e3038003005a315c01794fb002a4cfc00d8019000a016c03b806521ce12a48ab807b03e201e48b590f30d32057403f407998ae00bca7d805b002a4cfc3038019000600b403b90e700ca3bc40f8807b0952004c858831516d207641d3867909fa1ab495382bd070e1f248fb81e50b0610a427f899080ef315c30386792746494c34a851927ca4a9c1818d3480b7181c001802d002a315c01780190cf2008c02d93a324a61a5428c93e525d234d48ab830310a5016e0028579002a4cfc00c860700ca016c0178c57095201dc18a92e900062da40ec83a70cf213f43568675057a1a1423b87c90bc2031203bc01b18ae00bca7d8013003242a42f4807a80cb000c5b4802f0032001462b8131190e15d42a58547027d016e00d801918ae00bca7d80811dd5000e62b802f002a4cfc00c866922ba1ac48ab800316de46549ef815c80070194017801522ba315c33c8671003219a4953805b0072161c5fb8585267e168c2c486a30036001403c8077000602040418d2d1a22137c04585b70111022e61b8c2b08522fca044c2111a31020e2c8863908021abc11a822b04223ab2040cd2500f61044776407798ae001400d8015267e16242c2802f0b46006433486b10b0e45745fb86790ce24a9c01c805b00ca01e418a91570d4616440f8807b00ee02041f089bf135e10a44c240819a12355c69d8d650306065437a824f04aa09346c54077812618e404080770802020c045823513d205ec0c1892f23ee399c2158088811738d40c1887f045608447fc4089832a100411a8dd913d2204c37186e902f6139c0c191bb0e5205e40d48e5b05c60db41c040839c0a3ca40c182351bb247947af872701b501ee4b78975085225a203bc08100f6022403b8f1501063c6a044cfa31fb2020e11a885680ef024c23a84df03463e8411a80770dc61bac8dd87e705c617dc179820304263ea203dce2d00f63892040cdd301da0394716807b89be37ea03cc1f115ea4fc403c80ed01ca38ba03cc0791fde39ec7b8902703060654373821120d101e66f4807909be040c7348fdb2046060c0da89e90dea1c9c384929c80f3382c78f8f2b03061b9c1088f3080cb005499f80190cd21ac418a802f22ba315c33c8671254e016c01c91570b0e2fdc2c285a30b1253ec351801b000a164431c8e2700ca01e477b91011fc2439c7368f651bd20202032c05b1c4e4cfc0ad8b6f232a05745f580bf061a17e470987c91dea349c76e8ef900ca069203cce270c72020c044807b02f601e42008fd31dd6060c7314089845608d41088ffa80f70224200807b033a17f2044cfd310fe3d62041ce271ab2371c6938dbb1a1634f40cc808189be141203cc13f08ee000c3578d2680db255c364899c80ab242447b88fd0caa240a017c015267e006430385a70cd21ac418a915d18ae0e8c2d7801b000a19449de81650a4e04fc23b804912d1005600d801918ae005403683d102ca315c00a8005277a01b402a802f0aee151c09f857909fa006430386510026006c1d391572a6a020c03c8b0b17da141c61881d9057a07aca9e82ad042202045394083827e24d460f85071862076415e81eb2a7a0ab41088a8901032ba410d407988522c9460b8c31057a07ac1568c2280db315c01786070c9200149de80150aee151c2bc84fd0c2a00640098d8f12f227244c589b511d224e44cd917307521e9c4538c3080bb283c4d440559416282421489fe805315b44e440159742315c014802f15e6015402e806d16c6006462b802903b200bc009800500f2283c350801480f316b408886ab050e20143ac94a927c1005662b8029000a181c2a380150aea169c0e48c1480db0014a7b86070b0a00b46918c57005200640178b6c80bb297c62b859b0051015602e8e80805f00bc00c803b8016297a017c01900160822016cb570b51006e00c800518ae181c1b585a92a76161c02a94f707a9) (ReplayFast.packedGroup 6 0xe404e818b02c602cc4da8bc122de54da059c54b007202740b9818a807301f400d805528ea2c7c4dd898b13360ebc090955b02f6032c00a80b302e255b496281411c46341c719803903c206ea059c98b136a00a46908bc080fb26ec059854b0312058c95c809d0036262c4e493f9136a00a403e899b1992562a03ec3af25f254da00dc0c500aa006c03e80b383a626ea03ec5490c2202cc98b8aa91962130a00dc5490196015400a80cf02a626ec00d912b160604fc06b401b9392054c4dd8581019e015400a80cb123e033400d875d0fae1fbc03e8bd9139a0524199813f0c823aea06bc0b71929033e02a8d8f29da562a065c0c7018a01540fa40bf874e0eac0c88978816f078448340758baa522202ad58b0e3e03144dd8055018e247c0ef80751336262c1d789d10d92259405f80691392160491587930fb2109c01487a9255a14fc05b40c7ab162744364852d12c90316001958a817f002c02a891f1316077c4e480750a96266c91587d90f52298405bc9a90c96521a03ac9d10d920d044b2403183a200c402d807507fe0e0ca2540b588b64dcc0c7810f079902c616382ee805700ac01981c30dad029e34f867b095a4f1a013c74d1872101c01340a3a4160e4204ccc970d7d021e0e281f8809314c4232400f8092003c5b887f100b5003e024800f09ae016c118857b010e14fc1a340498af61af4053930122f2003c26b91290846057c8d28073069e151c2a5813f0a7e2e24631803d065a15e4593855b226200848c280a3027e005404c81e11d7a0122053c4230af614fc00784d70299029610f9270814739fc46987c91d7a07fc05440a1827e027e8d2825c801f003c01e40978a064b3a007d25322520d3c00a80a7225202941a780a303ea14ac3ff80a1013e025c1f6832d22f2237400781230e06263c1e38252814f029c8bc9129065a0d3c04f80a5014607644a2809707da07d419d875d0fc22684007872d0ca5029e04f89a28147029405180a1013e025c2959129069e0cb48bc80a68153175412040a787da005446e89a312fe268400785d516921a0c48940a58006027c09940a38a8a025a050c097234a108a007c9a31342175400a89451346268400789a6813f145404b409b83c2077455e4099802a07844c14097906644a4196834f002a45e44a28097271a1d743f089a312da17844d586b51349025e894852b11ba04841a78015024612a44c7409583c20ebc16d875d0ebe1f5c258409384f2178c138400f83fe0afc348857f03c24e043e887db0ec61f7439e82ff060216fc110823f03420a3430e82a1001d02463628647113d023e420803c811b018492d4089926a044470e4083885e2e7a03ece9d0079011627b8000805f00bc022891b0b02016c01e85ed05aa1d1c2cc87d90f5216440fa8609121e4cfc48995431222146492983bd1231011602d802f267e244c02289190ba60f8401e859105aa07840fa9022808b00bc009867705aa016c34a92531d1213f4488874727820e1c36a402f8cee01f47e485470b2200bc28c82d5008901f62c8805b01060f4c03e8370810719dc002406b824601960f082df089212ac3af405b92ea0b444bd883b00b6182c001897b12e200f4a938677001600540f09401070e324449f88d712d60afc346832080b7000c4b8897b007a549c48680651086002c00a8351280224fc15f806b272e25cc34a86770c4a3a241ad404582a2133a01ec2a5007a23e404684fd011223dc02a8015010623fc8b5867f0d2a1a5c34c890111f623c42bf82bf1b8a14ac466403d996e0a9404684fd011223dc02a8015010623fc9298901008a1454405805b11f644a433588f1007a0cb4adf8135057e332409793d900220e9c9cb8902808b020c47f808d09fa494c480808911ee23d42e985970fa21f7402288fb12061a2c48440458106023427e80890d2e4dac2a38158807b015404188ff008a00f2046c2a5011e048402a808d09522922047c2a50026022404188ff011e1eec47c84bf0f561d8402a8015271a23c4a0087e2811f023c25482a4811f328c483808900aa023409f808f008a32da047c055027e020c3ff88cd11ee005447f88ed0022523c0508e390a2e132447a83ab0e1d023665189070cee020c47f89090d8e1c6448240899212328c48386770d8e18944824055996e0a94044867d010623fc4818581011a19ac33686950d2e565c7e4890111f62424311805525ca320c2b183c1006a2902046d4b101171ac499f831481130a9465b808901061f8c1a786b128160a0a044c08900161f8a044c0891946241c1a787e281130a9428b9128810724240018ca6808b182c041403d807a0114041c677262101162c8801111da10fc00a88f90f762924a488232807b10fc4848015119a1a3c2bf85910c16240c47680110c46533419e805511f223d401e851d008a3122040c39d071d01fe2c68a9680f7546c1b98325071a0fac15b4079869e1adc00540778bda2eba035c5d50e724c4c35a406592e2077c486405b8d32202a022c49d0a8214ec22883a4807b4bdc28c813a805b1f3425d401b85be0b740378019857e253a00ad503002a4f840228938802b00b4495893b125250ec0018931003624cc00c892d002a00f4493851d0a5a14ac477801103ea242c21288d10baa17d201ecbd528da165a016c03d12521184016403da7c2))) (q (q (ReplayFast.packedGroup 6 0x1ae433e8905045e31b40e28c8f010e07d4030846718d61c54639801da5be111c0068054803708b474f40178e2a07d2003c007003619e433b867d105631e40a48111002e07d40668c6c800f006c02d80070cee19ec00e8ced07fe222200ec67b0036016c00386770826100428f8cea8037006c3338b848037017433b867d009e006c0888cde8037006c02e80390cee19f400386610cce0d641aa8389001a32bc00e832b2462018c10c401d8cee19f41ac838919c20d5417980070cf20c340ad8cc7003a4cbc1449151198631e4076919e803719ec02e86770cfa0fb435d86b900d201041aa8389001a008c65788090e76006c09f84cb10da19dc33e835505e6013c14786610cce32841958e5f03fa090c01e401b80d21aec00d40418cee19f40278cdf071600340d893bd0081018e35d91e929a500e633b80d301aa018c1558039003219f433c80250cee19f40278cc3196a019e006835480c719dc33e804f0cf20d6466f8b510031015633c8677053d001e03f8006807319e433e88a3109207d2003c0070cc2019c33185ca800f00e40fe82f3000e0df426b828f0cee018c1c4830d00aa33846578ca1032e006401e814f0046471c40487270e760e041214055807219dc02a4063807219dc02a8cde80831aec33c86770cf61ae433e813f00e100e600380410cf200e402e40418cee19f41aa86790cfa005c0fa867700c5001e0038041002e1ae40338663112a030caa0404180d219f433b8353156a19e40fa8cb5044e012c1bd804106de334a034cb2d0259001e034806f00ce19e433b867d000e225486f824f00fa01bc2d884d70cee19ec33e83ed06b2230c5698cab19b6335c2368df10ff60fa466a8c9f0efa05543788bb91a8a2b3a03ec1492a1d019e03386790cee175c03e80670cee18bc62c8cf680ff19dc33e804e80fb019c088862f19ee4d4433c867d00fa188c30b8c55166617c401188050fa601d4482407d8cee47b203bc0cd192901c6248809880d3005c33c867d03ea004446040678cee006400b80670cfa19e40fa800d1986005c33c867d0049019e33b867d009e19e40fa835500c732d401280cc80bb19dc00c40378022330a018c3550162083a015c6c912b5009636280408047297c36586c5139e0b2c5c2949726320dcc362802501221a7c001802b00460cac1768539022a19ec24d8cf929da21940534025801a01bc36286ab0cfe0b2ca4b931906e600ac195802516dd00ae96a89e0804b12541a48003292e0dcc037815525aa01040fa847d004a1894a338cbf242a4ef2011ca610646519c195852d13c10026004800b2b26293a004c02300120592011c0230696002c02e4023801201bc5d38085253d002601880090d3a008c015830d27c900ae2c2869d05864c9c8bd82c30cfa485c26283a1116a20ba011c0090d3a2dc4161867d00de01fc0319217006e008c174806906ee00ac9a3406380c60024184807f0d3a00c4161830d177e0e7c038807700cd01c60048031061a2efc1cf807106d219bc34e82c30cfa0234177406380120c2436f4037a162368c1ff90bf06d20baa004c0092b261b7a004c0090cfa000c01b8137052900de5b8800303ed00260018031058619f48bd8311242e0024a6a82ee801300c48bd830d0622564c16187cb0cfa485c5b7803725ae153c0c68008806f2dc43f88b6f16e219f490b800b098e11ec03b8be3067e4ccc9d689c302b6018c8d5803680ef018400440698cfa485c577882680cf19f490b800b28ee2ba441394eb15de184440e403180620b0c038806709920bba033c071006201a416182ef0696147c34f82c30cfa209c0a98aba806301a41a5800b00ce1a7c018934b0cfa01c428f862511924d12038cb710fe100c60f685a500d20d2c033869d061e0c2c34f8b710016000c15a803100d20d2c033869f0a3e131ca2c4031801601540184067858619f403385a30cea019c45a8b7100d20d2c0388831087901c62d1806103d20b0c33e88b50e5e19d2033c67d00c22dc4033925b01021fc2033c67d05864d1c030921700cd01a65b8806f0bd1019e58183d680bb02149e18ae880ab003400c4049875e078400980950cb619742ce946d097900e62178ad6806b078403b40338d9226da014c2bf13f1008628e800e803f1464007401b86ea05b403381890316457c9ad836480330154065801b004e006401480c7123e01a40108d8f027e02ec03880d5017a03ec21c801f1d9e3ae412682511d95008606280550036009c00c85470042031c03480291316032c4e489bb019a16043c98e37291e02fa010c43b006a00cc010849f1029006602a80150e92273400189bb016e1d244e68003137614fc02a8015004e23a400d898b2ab625944e4884b299a266c24e8d03070a158c2b288b70ed6012428b805b07220e341d5832d06e600649cb4027818a006c4c589bb0072009c1d5846112f1009e02e817300ba274401c849d0a96006c065805503160e949c8805b053a009c36380cd0e6a273202ec0390a96006c4c589b5005201740c5809d08961e3c27087b913522f2c888405d803600a44da803900fa26ecaad89651316032c4e4805502c6061402e87bd0f7e1f3c3c887ef26924df4a5f87f9019a18ec5a489cc80bb006c01489b51316272488c8529092e154c02e403980fa04844dd854b0036262c4e4899b075e) (ReplayFast.packedGroup 6 0x32000c54b0aee04842a581892572001c00080d501f60e34006851300bd00060908001009e003495c854b00860084005854b000e33d49bf8785004e4ae41c4834d0d5a0184028808f042a018c33793f480a307d402c860d0171013e0008027056e0e32003c00f0019000609092b9277a00041c6937f0a56001c055837e800f048495c80270a9606249de8067017203540d58007001a144c95540018a560ac401392b900ce00049b180710019010e1c8804f01f609b4021401f803e0032019c03300a2241203ec6c9138901ee03790ba80b70fbc02d407787f2016a039c3f500b501be1fd805a80cb101c02d40578822016a02ac40100b501462f0805a809b17b402d403b880a016a01cc3f300b500962f9805a800f05cc00340238b220d6a00ccd1704563ab2006c019001a000c514400d973e003403785f0801b00942f8800d004620143e9803b067e076470e8d38804b17c40068023100a1f4c01d833f03b238740268051093e19cc0128039030e0d240e140398be2003401188050fa600ec19f81d9007101462f8803b067e008c40287d3001a01440ec859f074e01341d5939100b500e63ac803880a31b2c026802500760144122800d067e076401188050fa638744648c0480a30094366803b004e2de2026c5f1009a1a8c5c0800d004620143e9805103b201342b986cd00762de2028c03b067d013601d8313004620143e9800d03b23874a4d81d900760034011880517f60ebc3e98e1d130d00ee00280258d8a009456e802514be10bc01188050fa600342c88051007645c48c081d9257e4c542cf83a718b6106c026405194be10bc012800d00de008c4028c4d1269009652f842f004620143e9800d0b2238740ec9171004900e660c8088806f003c02d86bd003e00dc02b816480630ea402d40278a960aa42a580270062469495c818b0af60144288915122624ef41c680d500bd00c601c838d277a06c42a58027004201747bd8391065a00149bf8a61015a0154018856f150a0d5429b807280630e340d880210722158c3f485c9236a028c1838093006203441b34055804e298401c802107220014433841f00ca0d5435082c502d100e6013854b009e09ac0108005002601ca013c0270a9633d402d8005003e2f82013c54b19ea002c013803906aa01dc0518055011d01de013826d00c100e62a5839104da013a013c00b00ee01ec01c801f004d01ee253807a80ef00142a58cf517c2016a039c313004d01962a58263009d00d603280350006273a01ac51d00b6144c4de803d006a26aa032c51d00b601941d4898c80cb004c28e805b0a26146427e803d131a26ac2f984852a862e343d3811f0f22113404e806502424ae442a406580ca511c4de81d903ba1ccc49040718a3a059402d400180020302034c0011f91019e000862480c70004a46406180020e1a02ec00120b50156000920480a71b3c4e7404f80021afa026c2c306921bf2020c0f104b100fe2a180068073020c52f4037800202d41c3402b802642c41158d9e800f00ac0208039001e13f401b800b000e00fc02d854b0a2614644a38015132200f44cf82bf0d26550c24987ab0ec2535c48a89b117460aa44d640419302000400383e7287e26b201fc039280200aa01bc0392baa001a019c5d900b5007600083e6803700240644007800e00aa00bc3ad00b5001e0038038800b00040024007a802001c00c8017002a53fc00785130a32008402d84fd00362d545018c0f185e0afc009800318620eb4614401ba9fe003c01084fd0036237c4a389b3057e000c53e89ad03c600ba00dc00f0a32264200bc01b006e00e401f8017069e003c28d874b0cda566200bc03700722e2400d89b7002e010401f8039006e0074009803316722e44abd81ff015201cc28e84228083564c01c403f807200dc28e800f172a00e401b851d06e20abc5cd4039800e006201bc00b005700ac4db401b800e26dc0018c450036000c26a8b94803b26dc3648a3a8037000c0058b94802f1b245c740078d8a26da000c0170cf21ae433e800100a607d495e81c70b1d00060038121000219dc33d867d1b1e005c8d292b8800f005c35d867b0cfa028435c8007003609e400086790cee19f403b40018cf619f400086c5006e2152000c0010d761ae401b801d099619dc33e8066806f19ec00b86bb0cfa027a00dd1a5002d000603f8cdb0002016c66f83f919ad000666f80071996336c00d80170cf219dc32194cf0832335c66a82250002013465a85950222314a00bc01b002d007633d867d027d006e0038b9c802f006c00b86630cc2172a00dc017000e19e433b85d718f233446798cc7044619144824017800e19e433b86b90cfa006c2eb936918f2334400b8cc304e608b454780cc802f001c33c86b90cfa071400b401b803a006c33c867d03ea00da00dc01d18f200746768039003a16c400386b919e6553402d841f00aa09e4661816b007e006c678923d244500e600e800719a1007600386bb0cf21ae433e8039199e01040e28055010e07d46668467190a007438a40418082001c01c8c6f196608d44824041800e00e43208cce807316c401c80410c8633a4200805b083e013c02ac061191d013e11d80072a6619e433b86b90cfa32f401f887719de05ac646827904ae164c0664041807208ec482403998ee190c00386bb0cf2)) (q (ReplayFast.packedGroup 5 0x3c000860f17ce0064031801f002200d4640813f007a0d34196806f09fa010c10a805f03b2141c0188b47180600cc4484005801a006401a8007065a01bc00784fd000a008c15f8c310062005c5ff4023801a018c00f8011006a001c640803d069a00dc0374005800a000200cc011006a239a000c011006a000400180190092239c006803d006a001c1a6832d00de003c27e8c310a0e0afc0ee8aa48033018c00f8011006a00040018c81027e00e2000c03d006a01bc00c800103c201040ee803115b2019c04d40018032018c0fa801f002204fc01e8001004a00ec75d400180c607d400f8011027e000475f4019801a018c00381f5003e004409f834d001e0cb40378023004e464c40d80191d7e234c75e80970da90066006800700c6007c008813f007a0d34012820f0031009e031801f002204fc01e8eb5004a4072011c00d0022001c1a6832d00de003c27e80630096010418c89d2802300340008029004e00840078007267e00f401a834d065a01bc27e8011129a24744e789a7057e4e340ee868d09261d84016865f074e00c400b857d131255ac4dc4011801a001c2a5802119ea009c000803d069a018c00f80032b2e0f4c0fa801100463ad480e8d6300ca0154115820f1ff100a60068027000e0084000834d00de007c02480032b2e008c4a18993132e00a44884049806a007c4cc4035806a007c5f2404180de018c00f8040806b0034007806f00c61b1c01a800500021b1c490800d000e00f4363800f065a01bc27e81dd05be1d7c3d484b909264cfc4d54043801a001c1a68d34800f0034010800700c6007c0008013027e002a01bcb4700922d7a003c007072200dc2938063003e0cda003c0270722016c8c18007003e00dc03883d30026010a038c00d00b60e4401b80072a42018c0078071190e4ae2038c00d068a1ac201bc00d004200da02dc00d2b2e004c001801f000e0f4c1c8882b008500e601c8ef100763bb201cc03900b63bf201bc00d00c600dca38406f80c60052032c063003e55fa02fc21d0033029400c4025804a013464080031d79015e02f8d9f00be42c402b90aa80c701e40064045801a1adc004402ba67e0032004c03d001a018c34b831516ba4f0c00680130012018c34b83150d2a011402f802a80c7022c0064061a252003202cce890019010e02c804280bf017c02a80771b41017e03d8da280b301646ce806f2141016602d80651b3d014692182ee809f004c16f4043a146368403990aa8047008c370400b9db63b4c03b8ed68003001c021852d0086000c000801f00ce0f4c00581f50022292475e804d00464072021c01f0016000437f40078042) (q (ReplayFast.packedGroup 4 0x6e00d804918c5002e0058003003e008a005c003001613f400780228017002c018401b800200d400b8003002a008401c804d0025002e019800b0b0200a2005c001006a00ac01b8c93009a00f2001c00b0036015400189bc80371b2400880310017002c00d8015009e00f4090945f004e2484034802e804f009c2ea857f0da6027495c401b802a00f4016801d0d92078403a87db0ec2006c32e87d90f5200cc1d780dd096d00b600a804f02461b24016404f802a00f403a8015007a07843ed80458ec2013a005c005000301642308000800f1af400340018002002a009c01300d5010600994468037004c16b401180060152005c01300c20044022801b0016215400a86c900b5002e02280610022006c09f80490015006e2a58061009233d400980610092015a000c04100360002017c053004d0036017800c80030004170405b800232e202ac0010c51012ea58800c809314740064043a2d60032020c697001900ee34a800c807300044f940378002256201ac00112ad00ce0008954806300044ae402d80022352014c00112c1009e0008966804b00044fa40238002257a010c001147d007e5c4800c8033145400640118a320032007d2530019001eae7800c800b01b4000c00d00420004002852d00910016000852d000a054c0068007000a) (ReplayFast.packedGroup 3 0xaa0014000801100150006000801f00fa000c02a80058002001c02586510cda00148f88050800b000402484230003002400880130002093c00c80548003001400784fd015e0002002c01d001500060008013002a002c00d80050246005c02a801d001e13f402081e300190076001807c803721440054019801a0052009c0470017000400a80350062002c01e81e1003600ec02a804309fa007400c8017009a004c01285812692298c3e8803f0fd601745ec4019800200d400c803700b6124c25c80450f55006e018800b00360076018801d0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31928 : (runProg 6 (evenMask 217) (s31928,get4 s31928 0) p31928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h87 h93 h94 h99 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31928 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7500,(R u1 Z4 1)⟩,⟨Z930,(R Z5020 u127 127),Z930,Z930⟩,⟨Z1828,Z5741,Z1828,Z1828⟩,⟨(R (R Z2740 u54 54) u61 61),Z6907,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4318,Z7708,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z6046,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),(R Z7046 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z7840 u116 116),Z387⟩,⟨Z1365,Z5355,Z1365,Z1365⟩,⟨Z2245,Z6718,Z2245,Z2245⟩,⟨Z3388,(R Z7170 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z657,(R (R Z4851 u12 12) u76 76),Z657,Z657⟩,⟨Z1612,Z5615,Z1612,Z1612⟩,⟨(R u57 Z2512 57),(R Z6813 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,(R Z7303 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3986 u12 12) u76 76),(R Z7549 u99 99),(R u65 Z23 65)⟩,⟨Z975,(R Z5073 u84 84),Z975,Z975⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5785 u117 117) u127 127),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2834,(R Z6936 u80 80),Z2834,Z2834⟩⟩,⟨⟨Z267,Z4506,(R Z7741 u99 99),Z267⟩,⟨Z1201,Z5212,Z1201,Z1201⟩,⟨(R u121 Z2119 121),(R Z6226 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3069 u127 127),(R (R Z7075 u80 80) u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z440,(R (R (R Z4783 u12 12) u76 76) u127 127),Z440,Z440⟩,⟨Z1388,(R Z5393 u117 117),Z1388,Z1388⟩,⟨Z2295,Z6739,Z2295,Z2295⟩,⟨Z3446,(R Z7201 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4870 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5646 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2593,(R Z6843 u104 104),Z2593,Z2593⟩,⟨Z3707,(R (R Z7404 u80 80) u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4032 u12 12) u76 76),(R Z7592 u104 104),(R u1 Z39 1)⟩,⟨Z994,(R Z5124 u84 84),Z994,Z994⟩,⟨Z1925,(R Z5816 u127 127),Z1925,Z1925⟩,⟨(R u64 Z2895 64),Z6963,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4720 u117 117) u127 127),Z7765,(R u7 Z306 7)⟩,⟨(R u57 Z1244 57),(R Z5267 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2164,Z6390,Z2164,Z2164⟩,⟨(R u64 Z3219 64),Z7096,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4802 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1412,Z5452,Z1412,Z1412⟩,⟨(R u126 Z2380 126),Z6761,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,Z7247,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4895 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,(R Z5679 u127 127),Z1749,Z1749⟩,⟨Z2637,(R Z6866 u99 99),Z2637,Z2637⟩,⟨Z3739,(R (R Z7448 u80 80) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4132 u84 84),Z7622,(R u65 Z71 65)⟩,⟨Z1105,(R Z5148 u84 84),Z1105,Z1105⟩,⟨(R Z1973 u104 104),(R Z5868 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2949 121),(R Z7014 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4745 u12 12) u76 76),(R Z7817 u116 116),(R (R u71 Z333 71) u87 87)⟩,⟨Z1316,(R Z5311 u127 127),Z1316,Z1316⟩,⟨Z2210,(R Z6594 u116 116),Z2210,Z2210⟩,⟨Z3337,(R Z7145 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z545,(R (R (R Z4834 u12 12) u76 76) u117 117),Z545,Z545⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5498 u127 127),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u112 Z2428 112),Z6796,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3570,(R (R Z7276 u99 99) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z879,Z4921,Z879,Z879⟩,⟨Z1773,(R (R Z5704 u117 117) u127 127),Z1773,Z1773⟩,⟨Z2676,Z6888,Z2676,Z2676⟩,⟨Z3789,(R (R Z7477 u80 80) u116 116),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3862,Z7518,(R u1 Z9 1)⟩,⟨Z942,Z5034,Z942,Z942⟩,⟨Z1833,Z5750,Z1833,Z1833⟩,⟨(R u126 Z2812 126),(R Z6912 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4362,(R (R Z7716 u99 99) u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,Z6070,Z2053,Z2053⟩,⟨(R u57 Z3029 57),Z7055,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R (R Z7846 u104 104) u116 116),(R u1 Z396 1)⟩,⟨Z1373,Z5363,Z1373,Z1373⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6724 u99 99),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3415,Z7179,Z3415,Z3415⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4856 u12 12) u76 76),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1637,Z5622,Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z6819,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,(R Z7348 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4002 u12 12) u76 76),(R Z7566 u116 116),(R u65 Z27 65)⟩,⟨Z979,(R Z5080 u84 84),Z979,Z979⟩,⟨Z1879,Z5790,Z1879,Z1879⟩,⟨Z2848,(R (R Z6941 u80 80) u104 104),Z2848,Z2848⟩⟩,⟨⟨Z271,Z4548,(R Z7748 u99 99),Z271⟩,⟨Z1207,(R Z5221 u127 127),Z1207,Z1207⟩,⟨(R u121 Z2126 121),(R Z6294 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3091,(R Z7079 u80 80),Z3091,Z3091⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4788 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1392,(R Z5407 u127 127),Z1392,Z1392⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6743 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3472,(R Z7208 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4874 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,Z5650,Z1723,Z1723⟩,⟨(R Z2608 u116 116),(R Z6849 u99 99),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3713,(R (R Z7416 u80 80) u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4042 u12 12) u76 76),Z7596,(R u1 Z43 1)⟩,⟨Z1046,(R Z5128 u84 84),Z1046,Z1046⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5837 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6980 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4730 u127 127),(R (R Z7780 u99 99) u116 116),(R u7 Z315 7)⟩,⟨(R u121 Z1271 121),Z5274,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,Z6454,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7107,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4807 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1421,Z5462,Z1421,Z1421⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6768,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3530,Z7256,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1754,(R Z5686 u127 127),Z1754,Z1754⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6872 u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3754,(R (R Z7461 u80 80) u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4154 u84 84),(R Z7630 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5157 u84 84),Z1114,Z1114⟩,⟨Z1977,(R Z5872 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R (R Z7020 u99 99) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4749 u12 12) u76 76),(R Z7822 u99 99),(R u7 Z337 7)⟩,⟨(R Z1336 u94 94),Z5319,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2219,(R (R Z6634 u99 99) u104 104),Z2219,Z2219⟩,⟨Z3355,(R Z7150 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4838 u12 12) u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5508 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u112 Z2434 112),(R Z6801 u104 104),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3609,(R (R Z7285 u104 104) u116 116),Z3609,Z3609⟩⟩,⟨⟨Z899,Z4946,Z899,Z899⟩,⟨Z1790,Z5708,Z1790,Z1790⟩,⟨Z2680,Z6892,Z2680,Z2680⟩,⟨Z3800,(R (R Z7482 u80 80) u104 104),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,Z7527,(R u1 Z15 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5058 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1837,Z5759,Z1837,Z1837⟩,⟨(R u126 Z2818 126),Z6920,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4450,Z7722,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1187,(R (R Z5192 u84 84) u127 127),Z1187,Z1187⟩,⟨Z2083,(R Z6094 u116 116),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z7062,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4774 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,Z5374,Z1377,Z1377⟩,⟨(R u112 Z2273 112),Z6731,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3424,(R Z7186 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z705,(R (R Z4860 u12 12) u76 76),Z705,Z705⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5627,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2560,(R Z6827 u116 116),Z2560,Z2560⟩,⟨Z3675,Z7373,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4010 u12 12) u76 76),(R Z7581 u99 99),(R u65 Z31 65)⟩,⟨Z984,(R Z5096 u84 84),Z984,Z984⟩,⟨Z1899,Z5794,Z1899,Z1899⟩,⟨(R (R Z2874 u87 87) u117 117),Z6946,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨Z289,Z4614,(R (R Z7752 u99 99) u116 116),Z289⟩,⟨Z1228,Z5244,Z1228,Z1228⟩,⟨Z2138,Z6350,Z2138,Z2138⟩,⟨(R (R Z3119 u116 116) u128 128),Z7084,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z476,(R (R Z4793 u12 12) u76 76),Z476,Z476⟩,⟨Z1396,Z5415,Z1396,Z1396⟩,⟨Z2334,Z6748,Z2334,Z2334⟩,⟨Z3501,(R Z7225 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,Z5658,Z1734,Z1734⟩,⟨Z2613,Z6857,Z2613,Z2613⟩,⟨Z3722,(R Z7438 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4076,(R Z7607 u104 104),(R u65 Z63 65)⟩,⟨Z1077,(R Z5135 u84 84),Z1077,Z1077⟩,⟨Z1956,(R Z5856 u127 127),Z1956,Z1956⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6990 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4735 u12 12) u76 76),(R Z7799 u99 99),(R u71 Z319 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5283,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2186,(R Z6526 u116 116),Z2186,Z2186⟩,⟨Z3317,(R Z7126 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z519,(R (R (R Z4812 u12 12) u76 76) u127 127),Z519,Z519⟩,⟨(R (R Z1441 u76 76) u84 84),Z5471,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u126 Z2394 126),(R Z6780 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3547,(R Z7265 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5696,Z1758,Z1758⟩,⟨Z2668,(R Z6877 u104 104),Z2668,Z2668⟩,⟨Z3775,(R (R Z7466 u80 80) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4184 u84 84),(R Z7650 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5168 u84 84) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),Z5990,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z7027 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z7826 u99 99) u104 104),(R u7 Z341 7)⟩,⟨(R Z1340 u94 94),(R Z5326 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2228,(R Z6666 u116 116),Z2228,Z2228⟩,⟨Z3373,(R (R Z7156 u99 99) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z632,(R (R Z4843 u12 12) u76 76),Z632,Z632⟩,⟨(R Z1574 u29 29),(R Z5597 u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u112 Z2481 112),Z6805,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3632,(R Z7290 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z910,(R Z4965 u127 127),Z910,Z910⟩,⟨Z1820,Z5717,Z1820,Z1820⟩,⟨Z2684,(R Z6896 u104 104),Z2684,Z2684⟩,⟨Z3823,(R (R Z7488 u80 80) u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3974 u12 12) u76 76),(R Z7541 u104 104),(R u65 Z19 65)⟩,⟨Z971,(R Z5067 u84 84),Z971,Z971⟩,⟨Z1859,(R Z5767 u127 127),Z1859,Z1859⟩,⟨Z2827,(R Z6932 u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4466 u127 127),Z7729,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1195,Z5205,Z1195,Z1195⟩,⟨(R u57 Z2099 57),Z6138,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3048 121),(R Z7068 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4779 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z5381 u127 127),Z1384,Z1384⟩,⟨(R u112 Z2280 112),Z6735,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3430,(R Z7192 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4865 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z5631 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6835,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3691,(R Z7382 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4020 u12 12) u76 76),Z7588,Z35⟩,⟨Z988,(R Z5115 u84 84),Z988,Z988⟩,⟨(R Z1921 u117 117),Z5808,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2878,Z6955,Z2878,Z2878⟩⟩,⟨⟨Z296,(R Z4696 u117 117),Z7758,Z296⟩,⟨(R Z1232 u87 87),Z5256,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6374 u99 99),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7089,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z486,(R (R Z4797 u12 12) u76 76),Z486,Z486⟩,⟨Z1403,Z5435,Z1403,Z1403⟩,⟨(R Z2345 u125 125),Z6755,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3509,(R Z7241 u99 99),Z3509,Z3509⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z4891 u12 12) u76 76),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1741,Z5664,Z1741,Z1741⟩,⟨Z2625,(R Z6861 u116 116),Z2625,Z2625⟩,⟨Z3733,(R Z7443 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R (R Z7613 u99 99) u104 104),(R u65 Z67 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5142 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1968,(R Z5864 u117 117),Z1968,Z1968⟩,⟨(R u57 Z2945 57),(R Z6999 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4740 u12 12) u76 76),Z7807,(R u71 Z326 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5300,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2194,Z6546,Z2194,Z2194⟩,⟨Z3322,Z7134,Z3322,Z3322⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4829 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5480 u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2422 u48 48),(R Z6787 u80 80),(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3564,(R Z7272 u99 99),Z3564,Z3564⟩⟩,⟨⟨Z864,(R Z4909 u84 84),Z864,Z864⟩,⟨Z1762,Z5700,Z1762,Z1762⟩,⟨Z2672,Z6884,Z2672,Z2672⟩,⟨Z3782,(R (R Z7471 u80 80) u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4306,(R Z7683 u116 116),(R Z163 u12 12)⟩,⟨(R Z1128 u94 94),(R (R Z5179 u84 84) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),(R Z6022 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7033,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R Z7832 u99 99) u116 116),(R u71 Z361 71)⟩,⟨Z1349,Z5346,Z1349,Z1349⟩,⟨(R Z2240 u99 99),Z6713,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3382,Z7162,Z3382,Z3382⟩⟩,⟨⟨Z647,(R (R Z4847 u12 12) u76 76),Z647,Z647⟩,⟨(R u93 Z1591 93),(R Z5607 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z6809,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3641,(R Z7295 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R Z914 u84 84),(R Z4990 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1824,Z5730,Z1824,Z1824⟩,⟨Z2689,Z6900,Z2689,Z2689⟩,⟨Z3833,(R Z7494 u99 99),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R Z7510 u116 116),(R u1 Z5 1)⟩,⟨Z935,Z5021,Z935,Z935⟩,⟨Z1829,Z5744,Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),Z6909,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z190 u84 84),Z4334,(R Z7710 u116 116),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5184 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6050,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z7048 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z7842 u116 116),(R u1 Z389 1)⟩,⟨Z1369,Z5360,Z1369,Z1369⟩,⟨Z2250,Z6720,Z2250,Z2250⟩,⟨Z3390,(R Z7172 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z663,(R (R Z4853 u12 12) u76 76),Z663,Z663⟩,⟨Z1614,(R Z5616 u127 127),Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z6814,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R (R Z7305 u80 80) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3988 u12 12) u76 76),(R (R Z7550 u99 99) u116 116),(R u65 Z24 65)⟩,⟨Z976,(R Z5075 u84 84),Z976,Z976⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5786,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2836,(R Z6938 u80 80),Z2836,Z2836⟩⟩,⟨⟨Z268,Z4508,(R Z7743 u104 104),Z268⟩,⟨Z1203,Z5216,Z1203,Z1203⟩,⟨(R u121 Z2121 121),Z6238,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,(R Z7076 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z459,(R (R Z4784 u12 12) u76 76),Z459,Z459⟩,⟨Z1389,Z5394,Z1389,Z1389⟩,⟨Z2310,Z6740,Z2310,Z2310⟩,⟨Z3469,Z7202,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4871 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z5647 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z6846 u116 116),Z2596,Z2596⟩,⟨Z3708,(R Z7408 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4036 u12 12) u76 76) u117 117),Z7593,(R u1 Z40 1)⟩,⟨Z995,(R Z5125 u84 84),Z995,Z995⟩,⟨Z1928,(R (R Z5834 u117 117) u127 127),Z1928,Z1928⟩,⟨Z2897,(R Z6969 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z309 7),Z4724,(R Z7766 u116 116),(R u7 Z309 7)⟩,⟨(R u121 Z1265 121),Z5268,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2166,(R Z6394 u116 116),Z2166,Z2166⟩,⟨Z3231,Z7097,Z3231,Z3231⟩⟩,⟨⟨Z491,(R (R Z4803 u12 12) u76 76),Z491,Z491⟩,⟨(R Z1415 u12 12),(R Z5453 u127 127),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u126 Z2382 126),(R Z6762 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3521,(R Z7250 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4896 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,(R Z5683 u117 117),Z1750,Z1750⟩,⟨Z2652,(R (R Z6867 u99 99) u116 116),Z2652,Z2652⟩,⟨Z3750,(R Z7449 u80 80),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z88,(R Z4144 u84 84),(R (R Z7625 u104 104) u116 116),Z88⟩,⟨Z1106,(R Z5149 u84 84),Z1106,Z1106⟩,⟨(R Z1974 u104 104),(R Z5869 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2951 121),(R Z7016 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R (R Z4746 u12 12) u76 76),(R (R Z7818 u99 99) u104 104),Z334⟩,⟨Z1317,(R Z5312 u127 127),Z1317,Z1317⟩,⟨Z2212,(R Z6602 u99 99),Z2212,Z2212⟩,⟨Z3351,Z7146,Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R Z4835 u12 12) u76 76),Z599,Z599⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5502 u127 127),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u112 Z2429 112),Z6798,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3572,(R Z7278 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z882,Z4922,Z882,Z882⟩,⟨Z1787,Z5705,Z1787,Z1787⟩,⟨Z2677,Z6889,Z2677,Z2677⟩,⟨Z3793,(R Z7478 u80 80),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R Z7520 u116 116),(R u1 Z12 1)⟩,⟨Z943,(R Z5052 u117 117),Z943,Z943⟩,⟨Z1834,(R Z5751 u127 127),Z1834,Z1834⟩,⟨(R u126 Z2813 126),(R Z6915 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z194,Z4364,(R Z7717 u99 99),Z194⟩,⟨(R u7 Z1148 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2054 u48 48),Z6078,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z3030 57),Z7056,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4768 u12 12) u76 76),(R (R Z7848 u104 104) u116 116),(R u1 Z398 1)⟩,⟨Z1374,Z5371,Z1374,Z1374⟩,⟨(R u112 Z2269 112),Z6725,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3417,(R Z7183 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4857 u12 12) u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5623,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6822 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,Z7356,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4004 u12 12) u76 76),Z7568,(R u65 Z28 65)⟩,⟨Z980,(R Z5085 u84 84),Z980,Z980⟩,⟨Z1885,Z5791,Z1885,Z1885⟩,⟨Z2850,(R Z6942 u80 80),Z2850,Z2850⟩⟩,⟨⟨Z284,Z4572,(R (R Z7749 u99 99) u104 104),Z284⟩,⟨Z1222,Z5235,Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R Z6310 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3095 u58 58),(R (R Z7080 u80 80) u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4789 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1393,(R Z5411 u127 127),Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),Z6744,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3475,(R Z7213 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R Z5651 u127 127),Z1724,Z1724⟩,⟨(R Z2610 u116 116),Z6850,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3715,(R (R Z7421 u80 80) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4044 u12 12) u76 76),(R Z7598 u99 99),(R u1 Z44 1)⟩,⟨(R u93 Z1054 93),(R Z5130 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5853 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6983,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4732 u127 127),(R (R Z7789 u104 104) u116 116),(R u7 Z316 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5275,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2180,Z6494,Z2180,Z2180⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7112,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4808 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1424,(R Z5463 u127 127),Z1424,Z1424⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6773,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3531,(R Z7258 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,Z5693,Z1755,Z1755⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6874 u104 104),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3756,(R (R Z7463 u80 80) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4168 u84 84),(R Z7632 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,(R Z5159 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1981 7),Z5954,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z7021 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4750 u12 12) u76 76) u127 127),(R (R Z7823 u99 99) u104 104),(R u7 Z338 7)⟩,⟨(R Z1337 u94 94),Z5321,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2221,(R Z6638 u99 99),Z2221,Z2221⟩,⟨Z3357,(R Z7152 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z626,(R (R Z4839 u12 12) u76 76),Z626,Z626⟩,⟨Z1553,Z5590,Z1553,Z1553⟩,⟨Z2438,Z6802,Z2438,Z2438⟩,⟨Z3611,(R Z7286 u104 104),Z3611,Z3611⟩⟩,⟨⟨Z907,Z4947,Z907,Z907⟩,⟨Z1791,Z5709,Z1791,Z1791⟩,⟨Z2681,Z6893,Z2681,Z2681⟩,⟨Z3801,(R (R Z7484 u80 80) u116 116),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R Z7529 u116 116),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R Z5060 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1838,(R Z5760 u127 127),Z1838,Z1838⟩,⟨(R Z2821 u117 117),Z6922,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4452,(R (R Z7725 u104 104) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1191,Z5193,Z1191,Z1191⟩,⟨(R u57 Z2086 57),Z6098,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R Z7063 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4775 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,Z5376,Z1378,Z1378⟩,⟨(R u112 Z2274 112),Z6732,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3425,Z7187,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4862 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R Z5628 u117 117),Z1659,Z1659⟩,⟨Z2563,Z6828,Z2563,Z2563⟩,⟨Z3677,(R Z7375 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4012 u12 12) u76 76),Z7584,(R u65 Z32 65)⟩,⟨Z985,(R Z5099 u84 84),Z985,Z985⟩,⟨Z1902,(R Z5795 u127 127),Z1902,Z1902⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6951,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z293,Z4644,(R Z7753 u99 99),Z293⟩,⟨(R (R Z1229 u84 84) u87 87),Z5245,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2145,Z6358,Z2145,Z2145⟩,⟨(R Z3120 u128 128),Z7085,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z483,(R (R Z4794 u12 12) u76 76),Z483,Z483⟩,⟨Z1398,(R Z5416 u127 127),Z1398,Z1398⟩,⟨Z2336,Z6751,Z2336,Z2336⟩,⟨Z3503,(R Z7236 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4880 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1735,(R Z5659 u117 117),Z1735,Z1735⟩,⟨Z2619,(R Z6858 u104 104),Z2619,Z2619⟩,⟨Z3725,(R (R Z7439 u80 80) u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,Z7608,(R u65 Z64 65)⟩,⟨Z1079,(R Z5136 u84 84),Z1079,Z1079⟩,⟨Z1957,Z5860,Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z6991,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4736 u12 12) u76 76),(R Z7800 u99 99),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5284 u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2187,Z6534,Z2187,Z2187⟩,⟨Z3318,(R Z7130 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z531,(R (R Z4826 u12 12) u76 76),Z531,Z531⟩,⟨(R Z1442 u84 84),(R Z5472 u127 127),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2401,(R Z6782 u80 80),Z2401,Z2401⟩,⟨Z3550,Z7266,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R Z4904 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1759,(R Z5697 u127 127),Z1759,Z1759⟩,⟨Z2669,(R Z6879 u116 116),Z2669,Z2669⟩,⟨Z3776,(R (R Z7468 u80 80) u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z141,Z4248,(R (R Z7668 u99 99) u104 104),Z141⟩,⟨(R Z1124 u94 94),(R Z5170 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1990 7),Z5998,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R (R Z7029 u104 104) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z7828 u99 99) u116 116),(R u7 Z342 7)⟩,⟨Z1341,Z5340,Z1341,Z1341⟩,⟨(R Z2236 u99 99),(R (R Z6682 u104 104) u116 116),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3375,(R Z7158 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4844 u12 12) u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1580 93),Z5599,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6806,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3633,(R Z7292 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R Z911 u84 84),Z4986,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1821,Z5720,Z1821,Z1821⟩,⟨Z2685,Z6897,Z2685,Z2685⟩,⟨Z3824,Z7490,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3976 u12 12) u76 76),Z7542,(R u65 Z20 65)⟩,⟨Z972,(R Z5070 u84 84),Z972,Z972⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5780,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2830,(R Z6933 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4468 u127 127),(R Z7732 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,(R Z5207 u127 127),Z1197,Z1197⟩,⟨(R u121 Z2112 121),(R Z6150 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R Z7069 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,Z5382,Z1385,Z1385⟩,⟨Z2282,Z6736,Z2282,Z2282⟩,⟨Z3441,(R (R Z7195 u80 80) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4866 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5640,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u58 58),(R Z6837 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3692,Z7387,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4028 u12 12) u76 76),Z7589,(R u1 Z36 1)⟩,⟨Z989,(R Z5119 u84 84),Z989,Z989⟩,⟨(R Z1922 u117 117),(R Z5811 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2884,(R Z6957 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z297,Z4700,(R (R Z7761 u104 104) u116 116),Z297⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5257 u127 127),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2160 u58 58),Z6378,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3205 126),(R Z7090 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4798 u12 12) u76 76) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1405,Z5441,Z1405,Z1405⟩,⟨(R Z2346 u125 125),(R Z6757 u99 99),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3512,(R Z7243 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R Z4892 u12 12) u76 76),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1743,Z5667,Z1743,Z1743⟩,⟨Z2632,(R Z6863 u99 99),Z2632,Z2632⟩,⟨Z3735,(R Z7445 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4124 u84 84),(R Z7615 u99 99),(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5145 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1969,(R (R Z5865 u117 117) u127 127),Z1969,Z1969⟩,⟨(R u57 Z2946 57),(R Z7002 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4741 u12 12) u76 76),(R Z7808 u104 104),(R u71 Z327 71)⟩,⟨(R Z1312 u58 58),(R Z5302 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2196,(R Z6550 u104 104),Z2196,Z2196⟩,⟨Z3323,(R Z7135 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4830 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u93 Z1485 93),Z5486,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2423 u48 48),(R (R Z6791 u80 80) u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3566,(R (R Z7273 u99 99) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z873,(R Z4915 u84 84),Z873,Z873⟩,⟨Z1763,(R Z5701 u127 127),Z1763,Z1763⟩,⟨Z2673,Z6885,Z2673,Z2673⟩,⟨Z3783,(R (R (R Z7472 u80 80) u99 99) u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z164,Z4308,(R Z7695 u116 116),Z164⟩,⟨(R u7 Z1132 7),(R Z5180 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z6030,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7034 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z7834 u104 104),(R u71 Z363 71)⟩,⟨Z1358,Z5350,Z1358,Z1358⟩,⟨(R Z2241 u99 99),Z6714,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3384,(R Z7164 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R (R Z4848 u12 12) u76 76) u127 127),Z652,Z652⟩,⟨(R (R Z1604 u87 87) u127 127),Z5608,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6810,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3642,(R Z7297 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R Z916 u84 84),Z5000,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1825,(R Z5731 u127 127),Z1825,Z1825⟩,⟨Z2691,(R Z6902 u80 80),Z2691,Z2691⟩,⟨Z3837,Z7495,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,Z7512,(R u1 Z6 1)⟩,⟨Z938,Z5027,Z938,Z938⟩,⟨Z1830,(R Z5747 u117 117),Z1830,Z1830⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6910 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4346,(R (R Z7713 u99 99) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5185 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2042,Z6058,Z2042,Z2042⟩,⟨(R u57 Z3021 57),(R Z7051 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4765 u12 12) u76 76) u84 84),(R (R Z7844 u104 104) u116 116),(R u1 Z392 1)⟩,⟨Z1370,Z5361,Z1370,Z1370⟩,⟨Z2256,Z6722,Z2256,Z2256⟩,⟨Z3412,Z7177,Z3412,Z3412⟩⟩,⟨⟨Z683,(R (R Z4854 u12 12) u76 76),Z683,Z683⟩,⟨Z1623,Z5617,Z1623,Z1623⟩,⟨(R u121 Z2535 121),(R Z6816 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,(R Z7306 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3990 u12 12) u76 76),(R Z7562 u116 116),(R u65 Z25 65)⟩,⟨Z977,(R Z5077 u84 84),Z977,Z977⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5787 u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2838,(R (R Z6939 u80 80) u99 99),Z2838,Z2838⟩⟩,⟨⟨Z269,(R Z4512 u127 127),(R Z7746 u116 116),Z269⟩,⟨Z1205,Z5219,Z1205,Z1205⟩,⟨(R u121 Z2123 121),Z6254,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3088 64),(R (R Z7077 u80 80) u104 104),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4786 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1390,Z5395,Z1390,Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6741 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3470,Z7205,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1706 u99 99),(R Z5648 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2605,Z6847,Z2605,Z2605⟩,⟨Z3710,(R Z7412 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4038 u12 12) u76 76),Z7594,(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5126 u84 84) u127 127),Z1023,Z1023⟩,⟨Z1931,Z5835,Z1931,Z1931⟩,⟨(R u64 Z2898 64),Z6970,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4726 u127 127),(R Z7768 u116 116),(R u7 Z312 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5269,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2171,Z6410,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7104,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4804 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1418 u12 12),Z5454,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u126 Z2384 126),(R Z6764 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3525,(R Z7252 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,Z5684,Z1752,Z1752⟩,⟨Z2657,(R Z6868 u99 99),Z2657,Z2657⟩,⟨Z3752,(R (R Z7451 u80 80) u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4148 u84 84),(R Z7626 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z5151 u84 84),Z1108,Z1108⟩,⟨Z1975,(R (R Z5870 u117 117) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2952 121),(R (R Z7017 u99 99) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7820 u99 99),(R u7 Z335 7)⟩,⟨Z1322,Z5314,Z1322,Z1322⟩,⟨Z2213,(R Z6610 u104 104),Z2213,Z2213⟩,⟨Z3352,(R Z7147 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4836 u12 12) u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5505 u117 117) u127 127),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u112 Z2431 112),(R Z6799 u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3583,(R Z7281 u116 116),Z3583,Z3583⟩⟩,⟨⟨Z895,Z4931,Z895,Z895⟩,⟨Z1788,(R Z5706 u127 127),Z1788,Z1788⟩,⟨Z2678,Z6890,Z2678,Z2678⟩,⟨Z3795,(R (R Z7479 u80 80) u104 104),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3864,Z7522,(R u1 Z13 1)⟩,⟨Z958,Z5054,Z958,Z958⟩,⟨Z1835,(R Z5752 u127 127),Z1835,Z1835⟩,⟨(R u126 Z2815 126),Z6918,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4422,(R Z7718 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5190 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2055 u48 48),(R Z6082 u104 104),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3031 57),Z7058,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4772 u12 12) u76 76),(R Z7849 u116 116),(R u65 Z415 65)⟩,⟨Z1375,(R Z5372 u127 127),Z1375,Z1375⟩,⟨Z2270,Z6728,Z2270,Z2270⟩,⟨Z3420,Z7184,Z3420,Z3420⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4858 u12 12) u76 76) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5624 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6823,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z7367,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4006 u12 12) u76 76),(R Z7576 u116 116),(R u65 Z29 65)⟩,⟨Z982,(R (R Z5087 u84 84) u127 127),Z982,Z982⟩,⟨Z1893,(R Z5792 u117 117),Z1893,Z1893⟩,⟨Z2857,(R Z6943 u80 80),Z2857,Z2857⟩⟩,⟨⟨Z287,Z4582,(R Z7750 u99 99),Z287⟩,⟨Z1223,Z5239,Z1223,Z1223⟩,⟨Z2131,(R Z6318 u80 80),Z2131,Z2131⟩,⟨Z3107,Z7082,Z3107,Z3107⟩⟩,⟨⟨Z472,(R (R Z4790 u12 12) u76 76),Z472,Z472⟩,⟨Z1394,(R Z5413 u117 117),Z1394,Z1394⟩,⟨Z2323,Z6745,Z2323,Z2323⟩,⟨Z3498,Z7217,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4877 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,(R Z5652 u127 127),Z1726,Z1726⟩,⟨Z2611,(R Z6854 u116 116),Z2611,Z2611⟩,⟨Z3716,(R Z7436 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7603 u116 116),(R u1 Z45 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5132 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5854,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6987 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z7792 u116 116),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z5276 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2183,Z6502,Z2183,Z2183⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7116 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4810 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1427,Z5464,Z1427,Z1427⟩,⟨(R u126 Z2391 126),(R Z6774 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,Z7262,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4901 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R Z5694 u117 117),Z1756,Z1756⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6875 u104 104),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3757,(R Z7464 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4172 u84 84),(R Z7636 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1118,(R Z5162 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z5974,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z7025 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R Z7824 u99 99) u104 104),(R u7 Z339 7)⟩,⟨Z1338,Z5324,Z1338,Z1338⟩,⟨Z2222,(R (R Z6646 u99 99) u116 116),Z2222,Z2222⟩,⟨Z3359,(R (R Z7153 u99 99) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4840 u12 12) u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1558,Z5595,Z1558,Z1558⟩,⟨Z2440,Z6803,Z2440,Z2440⟩,⟨Z3613,(R Z7288 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z908,(R Z4951 u127 127),Z908,Z908⟩,⟨Z1818,Z5715,Z1818,Z1818⟩,⟨Z2682,(R Z6894 u99 99),Z2682,Z2682⟩,⟨Z3805,(R Z7485 u80 80),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R Z7532 u99 99),(R u1 Z17 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5063 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1839,(R Z5764 u117 117),Z1839,Z1839⟩,⟨Z2825,(R Z6925 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4462,(R Z7726 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,Z5195,Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6114,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z7064,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4776 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z5379,Z1379,Z1379⟩,⟨Z2276,(R Z6733 u80 80),Z2276,Z2276⟩,⟨Z3427,(R Z7188 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4863 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z5629,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6829,Z2576,Z2576⟩,⟨Z3689,(R (R Z7378 u99 99) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4014 u12 12) u76 76),(R Z7586 u116 116),(R u65 Z33 65)⟩,⟨Z986,(R Z5100 u84 84),Z986,Z986⟩,⟨Z1919,(R Z5803 u117 117),Z1919,Z1919⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6952 u99 99),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z294,Z4684,(R Z7754 u104 104),Z294⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5246 u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2151,Z6362,Z2151,Z2151⟩,⟨(R Z3121 u116 116),Z7087,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z484,(R (R (R Z4795 u12 12) u76 76) u117 117),Z484,Z484⟩,⟨Z1399,(R Z5417 u127 127),Z1399,Z1399⟩,⟨(R Z2342 u125 125),Z6752,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3505,Z7238,Z3505,Z3505⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z4881 u12 12) u76 76),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1738,Z5661,Z1738,Z1738⟩,⟨Z2620,Z6859,Z2620,Z2620⟩,⟨Z3727,(R Z7440 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R Z7610 u116 116),(R u65 Z65 65)⟩,⟨Z1082,(R (R Z5137 u84 84) u127 127),Z1082,Z1082⟩,⟨Z1959,(R Z5861 u127 127),Z1959,Z1959⟩,⟨(R u57 Z2940 57),(R Z6996 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4738 u12 12) u76 76),(R (R Z7801 u99 99) u116 116),(R u71 Z322 71)⟩,⟨Z1288,Z5290,Z1288,Z1288⟩,⟨Z2188,Z6538,Z2188,Z2188⟩,⟨Z3319,Z7131,Z3319,Z3319⟩⟩,⟨⟨Z535,(R (R Z4827 u12 12) u76 76),Z535,Z535⟩,⟨(R (R Z1444 u76 76) u84 84),Z5473,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2413,(R Z6783 u80 80),Z2413,Z2413⟩,⟨Z3551,(R Z7267 u104 104),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z856 65),(R Z4905 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1760,(R Z5698 u117 117),Z1760,Z1760⟩,⟨Z2670,(R Z6881 u116 116),Z2670,Z2670⟩,⟨Z3778,(R (R (R Z7469 u80 80) u99 99) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z160,Z4254,(R (R Z7671 u99 99) u116 116),Z160⟩,⟨(R Z1126 u94 94),(R (R Z5171 u84 84) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),(R Z6002 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7030 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z7829 u99 99),(R u7 Z343 7)⟩,⟨Z1346,Z5341,Z1346,Z1346⟩,⟨(R Z2237 u99 99),(R Z6694 u116 116),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3376,Z7160,Z3376,Z3376⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1582 93),Z5600,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6807,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3635,(R Z7293 u80 80),Z3635,Z3635⟩⟩,⟨⟨(R Z912 u84 84),(R Z4987 u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1822,Z5723,Z1822,Z1822⟩,⟨Z2686,Z6898,Z2686,Z2686⟩,⟨Z3825,Z7491,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7544 u116 116),(R u65 Z21 65)⟩,⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5782 u127 127),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2831,(R Z6934 u80 80),Z2831,Z2831⟩⟩,⟨⟨Z247,Z4472,(R Z7734 u99 99),Z247⟩,⟨Z1198,Z5209,Z1198,Z1198⟩,⟨(R u121 Z2115 121),(R Z6162 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z7070 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4781 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,Z5387,Z1386,Z1386⟩,⟨(R u112 Z2285 112),Z6737,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3443,(R (R Z7197 u80 80) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R Z5642 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6840,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3694,(R (R Z7390 u104 104) u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4030 u12 12) u76 76),(R Z7590 u99 99),(R u1 Z37 1)⟩,⟨Z990,(R Z5121 u84 84),Z990,Z990⟩,⟨(R Z1923 u117 117),(R (R Z5813 u117 117) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2885,Z6960,Z2885,Z2885⟩⟩,⟨⟨Z298,Z4704,(R Z7762 u104 104),Z298⟩,⟨Z1235,Z5262,Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6382 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z7091,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4800 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1407,Z5443,Z1407,Z1407⟩,⟨(R Z2347 u125 125),Z6758,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3515,Z7244,Z3515,Z3515⟩⟩,⟨⟨Z811,(R (R (R Z4893 u12 12) u76 76) u127 127),Z811,Z811⟩,⟨Z1744,Z5670,Z1744,Z1744⟩,⟨Z2634,(R (R Z6864 u99 99) u104 104),Z2634,Z2634⟩,⟨Z3737,(R (R Z7446 u80 80) u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4128 u84 84),(R (R Z7616 u99 99) u116 116),(R u65 Z69 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5146 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1971 u104 104),Z5866,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2947 57),(R Z7007 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4742 u12 12) u76 76),(R (R Z7810 u104 104) u116 116),(R u71 Z329 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5309 u117 117) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2198,Z6558,Z2198,Z2198⟩,⟨Z3326,Z7139,Z3326,Z3326⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4832 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5487 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2425 u48 48),Z6793,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3568,(R Z7274 u99 99),Z3568,Z3568⟩⟩,⟨⟨Z875,(R Z4919 u84 84),Z875,Z875⟩,⟨Z1764,(R Z5702 u117 117),Z1764,Z1764⟩,⟨Z2674,(R Z6886 u80 80),Z2674,Z2674⟩,⟨Z3784,(R (R Z7473 u80 80) u99 99),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4310 u127 127),(R Z7698 u99 99),(R Z166 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5181 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z6038,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7036 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R (R Z7835 u104 104) u116 116),(R u71 Z366 71)⟩,⟨Z1361,(R Z5351 u127 127),Z1361,Z1361⟩,⟨Z2242,Z6715,Z2242,Z2242⟩,⟨Z3385,(R (R Z7165 u104 104) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R Z4849 u12 12) u76 76),Z653,Z653⟩,⟨Z1606,Z5609,Z1606,Z1606⟩,⟨Z2507,(R Z6811 u99 99),Z2507,Z2507⟩,⟨Z3644,(R (R Z7300 u80 80) u99 99),Z3644,Z3644⟩⟩,⟨⟨Z917,(R Z5001 u127 127),Z917,Z917⟩,⟨Z1826,(R Z5739 u117 117),Z1826,Z1826⟩,⟨Z2692,Z6904,Z2692,Z2692⟩,⟨Z3840,Z7497,Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R Z7515 u99 99),(R u1 Z7 1)⟩,⟨Z940,(R Z5028 u127 127),Z940,Z940⟩,⟨Z1831,(R (R Z5749 u117 117) u127 127),Z1831,Z1831⟩,⟨(R u126 Z2809 126),Z6911,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4348,(R Z7714 u99 99),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5186 u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u48 48),Z6062,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3022 57),Z7054,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z7845 u104 104),(R u1 Z395 1)⟩,⟨Z1372,(R Z5362 u127 127),Z1372,Z1372⟩,⟨(R (R Z2264 u12 12) u48 48),Z6723,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3413,Z7178,Z3413,Z3413⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4855 u12 12) u76 76) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u64 Z1626 64),(R Z5621 u117 117),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2541 121),Z6817,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3653,Z7322,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4000 u12 12) u76 76),(R Z7564 u116 116),(R u65 Z26 65)⟩,⟨Z978,(R Z5078 u84 84),Z978,Z978⟩,⟨Z1871,(R Z5788 u127 127),Z1871,Z1871⟩,⟨Z2843,(R Z6940 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z270,Z4532,Z7747,Z270⟩,⟨Z1206,Z5220,Z1206,Z1206⟩,⟨(R u121 Z2125 121),(R Z6266 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3089 64),(R Z7078 u80 80),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4787 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1391,(R Z5396 u127 127),Z1391,Z1391⟩,⟨(R (R Z2318 u46 46) u61 61),Z6742,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3471,Z7206,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4873 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R (R Z5649 u117 117) u127 127),Z1712,Z1712⟩,⟨(R Z2607 u116 116),Z6848,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3712,(R Z7413 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4040 u12 12) u76 76),(R Z7595 u116 116),(R u1 Z42 1)⟩,⟨(R Z1044 u29 29),(R Z5127 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1937,(R Z5836 u127 127),Z1937,Z1937⟩,⟨Z2908,Z6976,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z314 7),(R Z4728 u127 127),(R (R Z7777 u99 99) u104 104),(R u7 Z314 7)⟩,⟨(R u121 Z1270 121),Z5271,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2173,(R Z6442 u116 116),Z2173,Z2173⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7105 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z493,(R (R Z4805 u12 12) u76 76),Z493,Z493⟩,⟨(R Z1419 u12 12),Z5461,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6767,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3528,(R Z7255 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1753,Z5685,Z1753,Z1753⟩,⟨(R (R Z2660 u99 99) u116 116),Z6871,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3753,(R (R Z7459 u80 80) u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4152 u84 84),(R Z7628 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,(R (R Z5156 u84 84) u127 127),Z1109,Z1109⟩,⟨(R Z1976 u104 104),(R (R Z5871 u117 117) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2953 121),(R Z7019 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4748 u12 12) u76 76),(R (R Z7821 u99 99) u116 116),(R u7 Z336 7)⟩,⟨Z1328,Z5316,Z1328,Z1328⟩,⟨Z2216,(R Z6622 u116 116),Z2216,Z2216⟩,⟨Z3353,Z7148,Z3353,Z3353⟩⟩,⟨⟨Z621,(R (R (R Z4837 u12 12) u76 76) u127 127),Z621,Z621⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5507 u127 127),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u112 Z2432 112),Z6800,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3585,(R Z7283 u104 104),Z3585,Z3585⟩⟩,⟨⟨Z897,(R Z4936 u127 127),Z897,Z897⟩,⟨Z1789,(R Z5707 u127 127),Z1789,Z1789⟩,⟨Z2679,Z6891,Z2679,Z2679⟩,⟨Z3799,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R Z7524 u99 99),(R u1 Z14 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5056 u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1836,Z5753,Z1836,Z1836⟩,⟨(R u126 Z2816 126),Z6919,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4434,(R Z7721 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R Z5191 u84 84) u127 127),Z1182,Z1182⟩,⟨(R Z2056 u48 48),Z6090,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3032 57),(R Z7061 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4773 u12 12) u76 76),(R Z7851 u116 116),(R u65 Z418 65)⟩,⟨Z1376,Z5373,Z1376,Z1376⟩,⟨Z2271,(R Z6729 u116 116),Z2271,Z2271⟩,⟨Z3422,Z7185,Z3422,Z3422⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4859 u12 12) u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5626,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2556 u117 117),Z6826,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3671,(R Z7370 u99 99),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4008 u12 12) u76 76),Z7578,(R u65 Z30 65)⟩,⟨Z983,(R Z5091 u84 84),Z983,Z983⟩,⟨Z1898,Z5793,Z1898,Z1898⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z6944 u80 80) u116 116),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z288,Z4584,(R Z7751 u99 99),Z288⟩,⟨Z1224,Z5241,Z1224,Z1224⟩,⟨Z2136,(R (R Z6342 u80 80) u116 116),Z2136,Z2136⟩,⟨(R (R Z3118 u116 116) u128 128),Z7083,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z473,(R (R Z4791 u12 12) u76 76),Z473,Z473⟩,⟨Z1395,(R (R Z5414 u117 117) u127 127),Z1395,Z1395⟩,⟨Z2332,(R Z6746 u116 116),Z2332,Z2332⟩,⟨Z3500,(R Z7220 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4878 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,Z5655,Z1729,Z1729⟩,⟨(R Z2612 u116 116),(R Z6856 u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3719,(R (R Z7437 u80 80) u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4052 u84 84),(R Z7605 u99 99),(R u65 Z62 65)⟩,⟨Z1076,(R Z5133 u84 84),Z1076,Z1076⟩,⟨Z1955,Z5855,Z1955,Z1955⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6988,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4734 u12 12) u76 76),(R (R Z7798 u99 99) u104 104),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),Z5277,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2185,(R Z6514 u104 104),Z2185,Z2185⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7122,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4811 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1433,Z5465,Z1433,Z1433⟩,⟨(R u126 Z2393 126),Z6776,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,(R Z7263 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4902 u12 12) u76 76) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z5695,Z1757,Z1757⟩,⟨Z2667,(R (R Z6876 u104 104) u116 116),Z2667,Z2667⟩,⟨Z3763,(R Z7465 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4180 u84 84),(R Z7641 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R Z5163 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z5986,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z7026,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4752 u12 12) u76 76) u84 84),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u7 Z340 7)⟩,⟨(R Z1339 u94 94),Z5325,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2225,(R Z6654 u104 104),Z2225,Z2225⟩,⟨Z3372,(R Z7154 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4841 u12 12) u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1560,Z5596,Z1560,Z1560⟩,⟨(R Z2453 u127 127),(R Z6804 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3620,Z7289,Z3620,Z3620⟩⟩,⟨⟨Z909,Z4961,Z909,Z909⟩,⟨Z1819,(R Z5716 u127 127),Z1819,Z1819⟩,⟨Z2683,Z6895,Z2683,Z2683⟩,⟨Z3806,(R (R Z7486 u80 80) u116 116),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3922,(R Z7539 u99 99),(R u1 Z18 1)⟩,⟨(R Z969 u87 87),(R Z5065 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1842,Z5766,Z1842,Z1842⟩,⟨Z2826,Z6926,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4464,(R Z7728 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1194,Z5198,Z1194,Z1194⟩,⟨(R u57 Z2095 57),Z6130,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),(R Z7066 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4778 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,Z5380,Z1381,Z1381⟩,⟨(R u112 Z2279 112),Z6734,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3428,(R Z7191 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z5630,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6832 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3690,(R (R Z7381 u99 99) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4015 u12 12) u76 76),Z7587,(R u65 Z34 65)⟩,⟨Z987,(R (R Z5101 u84 84) u127 127),Z987,Z987⟩,⟨(R Z1920 u117 117),(R Z5807 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6953,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z295,Z4688,(R Z7757 u116 116),Z295⟩,⟨(R (R Z1231 u84 84) u87 87),Z5253,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6370,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7088 u99 99),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z485,(R (R Z4796 u12 12) u76 76),Z485,Z485⟩,⟨Z1401,Z5432,Z1401,Z1401⟩,⟨(R Z2344 u125 125),Z6754,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3506,Z7240,Z3506,Z3506⟩⟩,⟨⟨(R Z782 u48 48),(R (R (R Z4882 u12 12) u76 76) u127 127),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1740,Z5663,Z1740,Z1740⟩,⟨Z2623,Z6860,Z2623,Z2623⟩,⟨Z3729,(R (R Z7442 u80 80) u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4104,(R Z7612 u99 99),(R u65 Z66 65)⟩,⟨Z1088,(R Z5138 u84 84),Z1088,Z1088⟩,⟨Z1960,(R Z5862 u127 127),Z1960,Z1960⟩,⟨(R u57 Z2941 57),Z6998,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4739 u12 12) u76 76),(R Z7802 u99 99),(R u71 Z324 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5291 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2189,(R Z6542 u99 99),Z2189,Z2189⟩,⟨Z3321,(R Z7132 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z538,(R (R Z4828 u12 12) u76 76),Z538,Z538⟩,⟨(R (R Z1445 u76 76) u84 84),Z5479,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2420,(R (R Z6786 u80 80) u99 99),Z2420,Z2420⟩,⟨Z3563,(R Z7270 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z859,(R Z4906 u84 84),Z859,Z859⟩,⟨Z1761,Z5699,Z1761,Z1761⟩,⟨Z2671,(R Z6883 u116 116),Z2671,Z2671⟩,⟨Z3780,(R (R Z7470 u80 80) u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4256,(R (R Z7680 u104 104) u116 116),(R Z162 u12 12)⟩,⟨(R Z1127 u94 94),(R Z5178 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1993 7),(R Z6010 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7032 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R (R Z7830 u99 99) u116 116),(R u7 Z344 7)⟩,⟨Z1347,Z5344,Z1347,Z1347⟩,⟨(R Z2239 u99 99),(R Z6710 u116 116),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3380,(R Z7161 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4846 u12 12) u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1585,Z5606,Z1585,Z1585⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z6808,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3637,(R Z7294 u80 80),Z3637,Z3637⟩⟩,⟨⟨(R Z913 u84 84),Z4989,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1823,(R Z5724 u127 127),Z1823,Z1823⟩,⟨Z2688,(R Z6899 u116 116),Z2688,Z2688⟩,⟨Z3830,Z7492,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R Z7547 u99 99) u104 104),(R u65 Z22 65)⟩,⟨Z974,(R (R Z5072 u84 84) u127 127),Z974,Z974⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5784 u117 117),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2832,(R Z6935 u80 80),Z2832,Z2832⟩⟩,⟨⟨Z264,Z4496,(R Z7739 u116 116),Z264⟩,⟨Z1200,Z5210,Z1200,Z1200⟩,⟨(R u121 Z2117 121),Z6194,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),(R Z7072 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z436,(R (R Z4782 u12 12) u76 76),Z436,Z436⟩,⟨Z1387,(R Z5389 u127 127),Z1387,Z1387⟩,⟨(R Z2292 u76 76),Z6738,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3445,(R (R Z7200 u80 80) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4868 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5644,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6841 u99 99),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3696,(R Z7393 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4031 u12 12) u76 76),Z7591,(R u1 Z38 1)⟩,⟨Z992,(R Z5122 u84 84),Z992,Z992⟩,⟨Z1924,(R Z5815 u127 127),Z1924,Z1924⟩,⟨Z2888,Z6961,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z305 7),(R Z4716 u117 117),(R Z7764 u116 116),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),Z5266,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6386,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7093 u116 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4801 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1409,Z5444,Z1409,Z1409⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6759 u104 104),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3517,(R Z7246 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,(R Z5671 u127 127),Z1746,Z1746⟩,⟨Z2635,(R Z6865 u99 99),Z2635,Z2635⟩,⟨Z3738,(R Z7447 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4130 u84 84),(R Z7621 u116 116),(R u65 Z70 65)⟩,⟨Z1103,(R (R Z5147 u84 84) u127 127),Z1103,Z1103⟩,⟨(R Z1972 u104 104),(R Z5867 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7012,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4743 u12 12) u76 76),(R Z7815 u116 116),(R u71 Z331 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5310,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2207,(R Z6562 u116 116),Z2207,Z2207⟩,⟨Z3328,(R Z7143 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4833 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u93 Z1490 93),Z5496,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2426 u48 48),Z6795,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3569,(R Z7275 u99 99),Z3569,Z3569⟩⟩,⟨⟨Z877,(R (R Z4920 u84 84) u127 127),Z877,Z877⟩,⟨Z1771,(R Z5703 u117 117),Z1771,Z1771⟩,⟨Z2675,Z6887,Z2675,Z2675⟩,⟨Z3787,(R (R Z7474 u80 80) u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z180,(R Z4312 u127 127),(R Z7707 u104 104),Z180⟩,⟨(R u7 Z1137 7),(R (R Z5182 u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R Z6042 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z7039,Z3018,Z3018⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z7838 u116 116),(R (R Z386 u80 80) u104 104)⟩,⟨Z1363,Z5353,Z1363,Z1363⟩,⟨Z2244,(R Z6716 u80 80),Z2244,Z2244⟩,⟨Z3386,(R Z7168 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z654,(R (R Z4850 u12 12) u76 76),Z654,Z654⟩,⟨Z1611,Z5614,Z1611,Z1611⟩,⟨(R u57 Z2509 57),Z6812,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,(R Z7301 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z926,Z5010,Z926,Z926⟩,⟨Z1827,Z5740,Z1827,Z1827⟩,⟨Z2735,Z6906,Z2735,Z2735⟩,⟨Z3841,(R Z7499 u116 116),Z3841,Z3841⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31928 ok31928)
