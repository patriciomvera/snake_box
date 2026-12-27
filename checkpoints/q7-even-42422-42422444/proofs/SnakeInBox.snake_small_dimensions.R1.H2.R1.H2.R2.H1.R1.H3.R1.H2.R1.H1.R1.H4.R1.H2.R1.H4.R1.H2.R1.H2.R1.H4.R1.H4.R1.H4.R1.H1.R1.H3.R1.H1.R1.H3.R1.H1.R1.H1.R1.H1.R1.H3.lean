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
private def s35286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 6272586620770541846548) (lf 57349)) (node (lf 57728185999397) (lf 119860995244116) (lf 57728185999397) (lf 57728185999397)) (node (lf 14564270217) (lf 837769594705231926) (lf 14564270217) (lf 14564270217)) (node (lf 69826438291503) (lf 1103483073842315286) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1400971) (lf 109960491499560) (lf 909811792090497050) (lf 1400971)) (node (lf 132503030833297) (lf 864776898818342940) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 1080966172667363386) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 137999850012710) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 119856096428122) (lf 7969822193439333613606) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 981901273039798312) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297154224275530) (lf 7896161338824648720460) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326229) (lf 7453115184498247565320) (lf 3326229) (lf 3326229))) (node (node (lf 2214846491) (lf 105565196386356) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 981879285223211052) (lf 13624713411) (lf 13624713411)) (node (lf 13134550210374361710628) (lf 1103463281693196296) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3350935) (lf 999873891047030792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597573) (lf 3219847) (lf 747678904554389524) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 131956025983066) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981897982156300426) (lf 918834387998048310) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129454063665) (lf 1130504671874973722) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980976582794) (lf 981879282806915079) (lf 909820588183601184) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 954857684640038952) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 8855392024062220468288) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056413) (lf 1103489672657010736) (lf 2056413) (lf 2056413))) (node (node (lf 954862087519248516) (lf 94568469331996) (lf 7969786166841337839658) (lf 954862087519248516)) (node (lf 34638576050203) (lf 1080989262411497512) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810651) (lf 1117004866230616140) (lf 1810651) (lf 1810651)) (node (lf 3293473) (lf 74769206870024) (lf 3293473) (lf 3293473))) (node (node (lf 999903581552459926) (lf 117659958689846) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713432342723) (lf 9150422829054728552500) (lf 112713432342723) (lf 112713432342723)) (node (lf 16577781927) (lf 1130511267736879112) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 666609717644263436) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630683653) (lf 14630469643) (lf 828743700665794580) (lf 4630683653)) (node (lf 1351104630041640972) (lf 774704900767809564) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062970472097464516) (lf 1035927976967716918) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056437) (lf 16844980256) (lf 2056437) (lf 2056437))) (node (node (lf 1302667) (lf 98965375500340) (lf 909820588183601188) (lf 1302667)) (node (lf 1499191) (lf 864791188308672552) (lf 1499191) (lf 1499191)) (node (lf 14967054551) (lf 8855464081656258527296) (lf 14967054551) (lf 14967054551)) (node (lf 3162371) (lf 134702523285560) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 11543085096) (lf 7231979461982978293816) (lf 50031738724379)) (node (lf 35738356211759) (lf 9150395803058917769260) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357382309134366) (lf 8855419057754612645974) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3260715) (lf 7453232278088559411208) (lf 3260715) (lf 3260715))) (node (node (lf 29140078370853) (lf 136351925076026) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 9150503893848021368884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738601) (lf 1130494775330652172) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359067) (lf 972854491231813644) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605864921497911300) (lf 837755301926486044) (lf 747680008495218710) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 9150359765465805717532) (lf 7449468971) (lf 7449468971)) (node (lf 1827023) (lf 8855301948771138011194) (lf 1827023) (lf 1827023)) (node (lf 2007269) (lf 16442327076) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 105560230330379) (lf 6979977252) (lf 11879456909)) (node (lf 105015642841239) (lf 1080969471201902632) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549287205854937160) (lf 8043735289215570313288) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3293449) (lf 1130525565817438282) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539944263818) (lf 98967589650476) (lf 107759119499332) (lf 8043618172539944263818)) (node (lf 35738356228145) (lf 900814491930394668) (lf 35738356228145) (lf 35738356228145)) (node (lf 6913040483) (lf 8855473108646722584676) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 8781442887394336833544) (lf 3506485) (lf 3506485))) (node (node (lf 126456052375714) (lf 119860189937736) (lf 126456052375714) (lf 126456052375714)) (node (lf 126458200178882) (lf 1026919679543509044) (lf 126458200178882) (lf 126458200178882)) (node (lf 15906676941) (lf 137998641692692) (lf 15906676941) (lf 15906676941)) (node (lf 3539301) (lf 7453277316283856453644) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548869) (lf 3424627) (lf 693635711844433940) (lf 548869)) (node (lf 57727649128457) (lf 131955623329876) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829979623499) (lf 8043645207327418089526) (lf 58829979623499) (lf 58829979623499)) (node (lf 16108085478) (lf 137998776270870) (lf 16108085478) (lf 16108085478))) (node (node (lf 80999653353768227677749252) (lf 125351036780555) (lf 6272640667264605274138) (lf 80999653353768227677749252)) (node (lf 131953275011216) (lf 981870489130188828) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698569923) (lf 1116994970625966138) (lf 14698569923) (lf 14698569923)) (node (lf 1117028512710705334) (lf 1130534359494672422) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 99516339626131) (lf 1080989262411497483) (lf 7453340380972290916390) (lf 99516339626131)) (node (lf 66524816023593) (lf 1026938369496236072) (lf 66524816023593) (lf 66524816023593)) (node (lf 12765570287405265141786) (lf 8043744298613848326220) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 666607513789169672) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 117659824472116) (lf 2080595991) (lf 2080595991)) (node (lf 1728707) (lf 9150620983040286703660) (lf 1728707) (lf 1728707)) (node (lf 134155788370116) (lf 137997836353544) (lf 134155788370116) (lf 134155788370116)) (node (lf 3227973) (lf 666609712812425228) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 10469212171) (lf 882786895388770324) (lf 1335443)) (node (lf 102266125508746) (lf 136354743648356) (lf 102266125508746) (lf 102266125508746)) (node (lf 44535388921869) (lf 9150539923744552026166) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124990128) (lf 1130525562596212762) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647185) (lf 94565113888779) (lf 107759119400992) (lf 647185)) (node (lf 1482805) (lf 94565113888808) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 963875880487796800) (lf 121510330671253) (lf 121510330671253)) (node (lf 137455329968348) (lf 1130525564072607792) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10256777044238822162438) (lf 105563585773596) (lf 855777394668585002) (lf 10256777044238822162438)) (node (lf 105015911276715) (lf 1080990361923141672) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810645) (lf 981901274113589332) (lf 1810645) (lf 1810645)) (node (lf 3162407) (lf 747672307484622856) (lf 3162407) (lf 3162407))) (node (node (lf 1297071879269629968) (lf 12214681654) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 125908377182403) (lf 8043645206227906461748) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498697) (lf 1130522262853320712) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342673) (lf 6125012663782550487052) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 15435874315) (lf 7969876226739257507860) (lf 13221568645)) (node (lf 130304007577741) (lf 864776894657396764) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1080963973644107830) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 138004682096672) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 98965375664180) (lf 828759092217905188) (lf 1187857)) (node (lf 34638307581975) (lf 100064014286888) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384919) (lf 8855473088855513284672) (lf 14564384919) (lf 14564384919)) (node (lf 3252619) (lf 1130514569895690302) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897477251082) (lf 12885426216) (lf 882806687403638840) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 8412535047308448284716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967038159) (lf 1080981565830152278) (lf 14967038159) (lf 14967038159)) (node (lf 3457325) (lf 8781397851398063046664) (lf 3457325) (lf 3457325))) (node (node (lf 88253503491431971867082756) (lf 116561118134336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167501956) (lf 8412670159695316156468) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129453998121) (lf 1130507969470382092) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490139) (lf 855760899175383052) (lf 3490139) (lf 3490139)))) (node (node (node (lf 109960827576452) (lf 981870490002604060) (lf 8781478923887937257494) (lf 109960827576452)) (node (lf 1450033) (lf 6863008536317934354460) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 8486421110491804434490) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523817079) (lf 138003608223780) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 1080973869248479243) (lf 7010528451209908797478) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 954873077803057192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 981894677043822664) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244301) (lf 16845176912) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 112161729380396) (lf 972888576092667978) (lf 18143888236565)) (node (lf 4362592289) (lf 918828890439909420) (lf 4362592289) (lf 4362592289)) (node (lf 15504023779) (lf 9150666049822886068324) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 7231979435594699227144) (lf 3522871) (lf 3522871))) (node (node (lf 22542605918217) (lf 131954818023496) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 9150666023434607001652) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 1103486372243030036) (lf 1957999) (lf 1957999)) (node (lf 3539303) (lf 7231952416195958210572) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 747678904554356756) (lf 286731)) (node (lf 89464347826477860678582280) (lf 125358687682646) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99740291179273090748661770) (lf 7822320307239519846454) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 1130534358420930582) (lf 1974385) (lf 1974385))) (node (node (lf 95118293082253) (lf 131950724382760) (lf 7969876230037792391194) (lf 95118293082253)) (node (lf 3959857203) (lf 85770363551772) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369477) (lf 900825487046672448) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775325369) (lf 1130507971483648042) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670533) (lf 136347495776267) (lf 7969876236634862157862) (lf 117108525670533)) (node (lf 136902151184567) (lf 1026940568519524392) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 981896877409255500) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 666607517010395144) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 131953475846196) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1080958477025542188) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 1130494775062216712) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457353) (lf 6493920523659648335884) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1089541) (lf 12214951990) (lf 6789149498030877360148) (lf 1089541)) (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104460) (lf 9150548930943806783542) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 16844619808) (lf 974947) (lf 974947))) (node (node (lf 253959) (lf 1116987274916986924) (lf 792724797103849508) (lf 253959)) (node (lf 11363446580124630417428) (lf 819754091852234792) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9003002017000365523092) (lf 8412697187890150195264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 1103486374658949176) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118209782210711) (lf 117658213859356) (lf 972870984980430890) (lf 118209782210711)) (node (lf 1126004372998078634) (lf 8456585256) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832803997) (lf 9150621005030519259220) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 909801896485879816) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 105565599039546) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 9150449850652492824628) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243881) (lf 1130534357481406472) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473749) (lf 7453178237092054122508) (lf 3473749) (lf 3473749)))) (node (node (node (lf 882786900221427845) (lf 16643981319) (lf 8781623037976501747732) (lf 882786900221427845)) (node (lf 129753983303820) (lf 85769020833820) (lf 129753983303820) (lf 129753983303820)) (node (lf 6376005711) (lf 1080963974583681078) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 134701985955876) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 918836587893719098) (lf 96764002959396) (lf 5435957261)) (node (lf 105015777091763) (lf 1080966172666970152) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967038103) (lf 9150666030031676768320) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 138001460822078) (lf 3350935) (lf 3350935))) (node (node (lf 120407194837147) (lf 14362001448) (lf 972878681561825336) (lf 120407194837147)) (node (lf 106115691372703) (lf 7084387488397454164012) (lf 106115691372703) (lf 106115691372703)) (node (lf 1004422578034032798) (lf 1080981566769725526) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211569) (lf 765686708812726280) (lf 3211569) (lf 3211569))) (node (node (lf 88858040197222780681601030) (lf 126456722931776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503909065) (lf 8043744285419708792884) (lf 15503909065) (lf 15503909065)) (node (lf 61030076604459) (lf 1130534357749841932) (lf 61030076604459) (lf 61030076604459)) (node (lf 3318163) (lf 76972793561100) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109960827576452) (lf 1116978477548142603) (lf 882787997316579350) (lf 109960827576452)) (node (lf 62126769446957) (lf 7084387479601361141788) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226405969936) (lf 954865384040333370) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800679) (lf 1130496976098770982) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 112157300195339) (lf 6789194543922755797030) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1080973869248479272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043081) (lf 8486529204579442917448) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211535) (lf 1130534363252768862) (lf 3211535) (lf 3211535))) (node (node (lf 1279038238836817932) (lf 125355869110316) (lf 1071975465952804952) (lf 1279038238836817932)) (node (lf 106115624272048) (lf 8855392013067104190508) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 9150666050922397696102) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 882780299124572168) (lf 3440955) (lf 3440955))) (node (node (lf 57727649128487) (lf 117661435084876) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333810761) (lf 7379535399074901999670) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856929839) (lf 137998642249748) (lf 62129856929839) (lf 62129856929839)) (node (lf 3359083) (lf 882782498147827724) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 909808493555613716) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 136353804124246) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 8486421108292781178934) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211025) (lf 1130494776270176282) (lf 7584211025) (lf 7584211025))) (node (node (lf 112711552966797) (lf 837764098019508268) (lf 93461307228192) (lf 112711552966797)) (node (lf 12148170915) (lf 810742494416699432) (lf 12148170915) (lf 12148170915)) (node (lf 12544182333624451366932) (lf 9150503900445091135552) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905573990584) (lf 138000118644778) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 954848892909928580) (lf 131949851967499) (lf 972868785957175334) (lf 954848892909928580)) (node (lf 136351858475188) (lf 1117012562409111592) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029675162) (lf 8855473095452583051340) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 675614717875765256) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 105565330604086) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 8412535051706494795828) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 1103483072902791176) (lf 16040911075) (lf 16040911075)) (node (lf 3375437) (lf 7453151215494289850380) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 13422911560) (lf 7453250299084138692628) (lf 4630585349)) (node (lf 11068262641749675245580) (lf 1032298) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793849485) (lf 9150566945342316298294) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 134702522892320) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 918833289358835764) (lf 91266444738596) (lf 81605370723245044590002182)) (node (lf 134152768102578) (lf 1080962874132037672) (lf 134152768102578) (lf 134152768102578)) (node (lf 12618104422856315822162) (lf 9150566950839874437184) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1040449) (lf 134702523088952) (lf 1040449) (lf 1040449))) (node (node (lf 117659959279767) (lf 10469851164) (lf 855780693203468336) (lf 117659959279767)) (node (lf 9224227823600260169882) (lf 6715425585324827770924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 9150666041026793046100) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522857) (lf 6272640657369000624136) (lf 3522857) (lf 3522857))) (node (node (lf 15235080355) (lf 125356808634426) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 8855337974269622157364) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642341) (lf 1130488178260787212) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211609) (lf 765688905285763084) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1122313) (lf 85771235426332) (lf 765694402843934742) (lf 1122313)) (node (lf 4228259887) (lf 7084324429206577840156) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 7896071256936496496698) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 138001460477988) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 102263910547514) (lf 104460584468516) (lf 3288604689)) (node (lf 135802505339063) (lf 981890277923356712) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106603593) (lf 8412634141893413404744) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 1103500669115629636) (lf 3178761) (lf 3178761))) (node (node (lf 102815008776339) (lf 868392) (lf 909831585313407038) (lf 102815008776339)) (node (lf 105565935583390) (lf 8412580083304722071596) (lf 105565935583390) (lf 105565935583390)) (node (lf 1818844) (lf 119855224012890) (lf 1818844) (lf 1818844)) (node (lf 3375413) (lf 7010555456314998652936) (lf 3375413) (lf 3375413))) (node (node (lf 88859811120685952352403462) (lf 12885934144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117661570236610) (lf 981883681927544884) (lf 117661570236610) (lf 117661570236610)) (node (lf 1630361895557480490) (lf 1130488178797658132) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391845) (lf 7453250294686092181516) (lf 3391845) (lf 3391845)))) (node (node (node (lf 352267) (lf 94567328481320) (lf 747682203089240090) (lf 352267)) (node (lf 91882494649641645491191824) (lf 8043645193033766928412) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107619411) (lf 1035930175990972474) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 1130504672680280102) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 112158642372619) (lf 7010591501604692099110) (lf 12013723795)) (node (lf 31339772813353) (lf 1026932871938015272) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885001) (lf 109959619362888) (lf 16711885001) (lf 16711885001)) (node (lf 3326223) (lf 5682227753418909384712) (lf 3326223) (lf 3326223))) (node (node (lf 120956816408716) (lf 136350985551916) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953518256) (lf 9150548925446248644652) (lf 12953518256) (lf 12953518256)) (node (lf 57731139264549) (lf 131949851967594) (lf 57731139264549) (lf 57731139264549)) (node (lf 3162431) (lf 909801898499457032) (lf 3162431) (lf 3162431))) (node (node (lf 31339370061861) (lf 131955086458956) (lf 31339370061861) (lf 31339370061861)) (node (lf 12101532535098593321028) (lf 8486340043499488362550) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 69826438324327) (lf 137998775910422) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506539) (lf 76972793921548) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 7010456383720266088468) (lf 90117)) (node (lf 57727112224777) (lf 125358553464916) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 7379562420672666271798) (lf 119310502109321) (lf 119310502109321)) (node (lf 110620845065368920025317422) (lf 1130504671606538262) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1663115) (lf 112155286634507) (lf 972862187813208090) (lf 1663115)) (node (lf 132504104607889) (lf 918820093004709916) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698602707) (lf 102263037968442) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 1130525563401519142) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1080983764853276683) (lf 8191183122324250886182) (lf 1220629)) (node (lf 35737953542185) (lf 1026937269984591912) (lf 35737953542185) (lf 35737953542185)) (node (lf 1558297154224275482) (lf 8043735291414593568844) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 630578719991365640) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 109963242962996) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 8855464070661142249516) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 1130484879457419272) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3547567) (lf 1071931485487693832) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3416479) (lf 765693303332306964) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 136354072559706) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982089117834) (lf 7896161326730020814902) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7583965233) (lf 1130507970409906202) (lf 7583965233) (lf 7583965233))) (node (node (lf 7527046286980775231620) (lf 981879286095626284) (lf 882809985133166624) (lf 7527046286980775231620)) (node (lf 12550824099) (lf 981879282806915112) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237829) (lf 9150539929242110165056) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007277) (lf 1130514568956166192) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 98966515908636) (lf 792726999885283370) (lf 1237015)) (node (lf 1414164371814629418) (lf 1117018059967332392) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853205) (lf 8043744303011894837332) (lf 14832853205) (lf 14832853205)) (node (lf 3326241) (lf 747672307484590088) (lf 3326241) (lf 3326241))) (node (node (lf 10625612834976808796176) (lf 119858981978166) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111478853827) (lf 837768495193604148) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846502) (lf 1130514566271811592) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244369) (lf 8781316788803793485836) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630814725) (lf 14630871130) (lf 828743702276407316) (lf 4630814725)) (node (lf 1351106279510409228) (lf 810733698323644444) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 990904631520952460) (lf 8855473083357955145782) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 138003608223776) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 1080962874132037643) (lf 972870983906312228) (lf 1695883)) (node (lf 34638441930791) (lf 1026920777309929512) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653084887) (lf 9150611986836148224064) (lf 135804653084887) (lf 135804653084887)) (node (lf 3187075) (lf 138001058168888) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 12080021544) (lf 7453340390867895566392) (lf 50031738707987)) (node (lf 69823350956087) (lf 810742499382820908) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070935) (lf 9150566962934502342742) (lf 14967070935) (lf 14967070935)) (node (lf 3309867) (lf 747672310303211528) (lf 3309867) (lf 3309867))) (node (node (lf 55528357437477) (lf 12483280954) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412634141899923931268) (lf 918833288486420532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139051561) (lf 1130496974353940492) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391835) (lf 76972793528332) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205152083120300038) (lf 864776899690758172) (lf 8781397859094644441110) (lf 9740205152083120300038)) (node (lf 4228243495) (lf 774704906270769180) (lf 4228243495) (lf 4228243495)) (node (lf 1958095) (lf 9150449853951027707962) (lf 1958095) (lf 1958095)) (node (lf 2007253) (lf 16844980260) (lf 2007253) (lf 2007253))) (node (node (lf 11879456905) (lf 105562445267008) (lf 118754235842596) (lf 11879456905)) (node (lf 105015642742935) (lf 1116998268757737512) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248486510664) (lf 9150539933640156676168) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326217) (lf 138002266128458) (lf 3326217) (lf 3326217))) (node (node (lf 8043618171440365453450) (lf 102266124582956) (lf 972885278631592004) (lf 8043618171440365453450)) (node (lf 35738356228129) (lf 8412634126500250615852) (lf 35738356228129) (lf 35738356228129)) (node (lf 7181475939) (lf 9150621013826612281444) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 7231952413996934955016) (lf 3522869) (lf 3522869))) (node (node (lf 15436529831) (lf 125357748158536) (lf 15436529831) (lf 15436529831)) (node (lf 1646665) (lf 1035926877456089140) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 1130494775867523092) (lf 15906676909) (lf 15906676909)) (node (lf 3359079) (lf 7969786150348663422988) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 155655) (lf 3473779) (lf 7969687075554907602964) (lf 155655)) (node (lf 57728185999369) (lf 136353669906516) (lf 57728185999369) (lf 57728185999369)) (node (lf 58829979639883) (lf 864791191127326774) (lf 58829979639883) (lf 58829979639883)) (node (lf 16108085454) (lf 1130525562327777302) (lf 16108085454) (lf 16108085454))) (node (node (lf 81000833945388945089052676) (lf 126453166161960) (lf 6789149501329412243482) (lf 81000833945388945089052676)) (node (lf 131954281685136) (lf 8855473069064303984668) (lf 131954281685136) (lf 131954281685136)) (node (lf 14698569875) (lf 8043681241621995257920) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 1130500274902138922) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 1117018059967332363) (lf 855775195645329446) (lf 117108525670547)) (node (lf 11511056563710617616424) (lf 1080981565829988392) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 122610379350171) (lf 9150548943038434689100) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293463) (lf 666607514057605128) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 125356405981236) (lf 4228112411) (lf 4228112411)) (node (lf 1859779) (lf 1080958476085968940) (lf 1859779) (lf 1859779)) (node (lf 1099008066820260036) (lf 134699301502984) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260741) (lf 666609713080860684) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 10470121500) (lf 909808493555646484) (lf 1597587)) (node (lf 837764100167843978) (lf 15301853284) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 954863185017077814) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124990128) (lf 137999044902938) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 253963) (lf 94567328989228) (lf 111057654333472) (lf 253963)) (node (lf 31339638464533) (lf 1080958476085461032) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 8855401031261475225664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523735135) (lf 134701986414640) (lf 8523735135) (lf 8523735135))) (node (node (lf 10256777044239291965446) (lf 109961632350236) (lf 882798992432857130) (lf 10256777044239291965446)) (node (lf 105015911276699) (lf 1117019159478976552) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810637) (lf 9150566961834990714964) (lf 1810637) (lf 1810637)) (node (lf 3211559) (lf 792708304429416456) (lf 3211559) (lf 3211559))) (node (node (lf 1297071879269613584) (lf 131953610063926) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 117111747322053) (lf 8412580087702768582708) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498665) (lf 1130525561388253192) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375445) (lf 6272586616372495335436) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 868363) (lf 882786897804951572) (lf 10000375941)) (node (lf 96768634470540) (lf 918820090991149084) (lf 96768634470540) (lf 96768634470540)) (node (lf 1062970472097415308) (lf 1116992771199942710) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023651) (lf 134701314785316) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 100064887128118) (lf 855780690384781348) (lf 1140957193)) (node (lf 65424633159703) (lf 864793387331960872) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038163) (lf 1080969471202246720) (lf 14967038163) (lf 14967038163)) (node (lf 3260675) (lf 138001460625470) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897410068490) (lf 13422362664) (lf 882806689014251576) (lf 85232590957989897410068490)) (node (lf 96114251527134608588390430) (lf 8855256905078282829868) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14967038111) (lf 1117010363385987158) (lf 14967038111) (lf 14967038111)) (node (lf 3506477) (lf 6494019600652427411464) (lf 3506477) (lf 3506477))) (node (node (lf 88255274378863047984037892) (lf 117660629778496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794371) (lf 8855392017465150701620) (lf 15503794371) (lf 15503794371)) (node (lf 66527500509225) (lf 1130514566540247052) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539291) (lf 882782497342259212) (lf 3539291) (lf 3539291)))) (node (node (node (lf 109960827576452) (lf 1026906486276390940) (lf 7231979443291280621590) (lf 109960827576452)) (node (lf 62126769446959) (lf 7084369465202851627036) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901283135817486237712) (lf 918836585679126586) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 16442523684) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 981896878281670732) (lf 7453250308979743342630) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 981894675969933352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043093) (lf 8855419050058031251528) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260685) (lf 134706147213392) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 116559775957036) (lf 999910174259544138) (lf 18143888236557)) (node (lf 35737953509409) (lf 7896161321232462676012) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789635) (lf 1080989263351119972) (lf 15369789635) (lf 15369789635)) (node (lf 3277113) (lf 855758701360300040) (lf 3277113) (lf 3277113))) (node (node (lf 57727112241189) (lf 136352864600136) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 1080962875072053300) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856929895) (lf 1130507970007253012) (lf 62129856929895) (lf 62129856929895)) (node (lf 3178857) (lf 7453313345080875483148) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 765693303332274196) (lf 286739)) (node (lf 1400875) (lf 126458199326806) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 9150485880549023481910) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584211049) (lf 137999044313114) (lf 7584211049) (lf 7584211049))) (node (node (lf 112710479126669) (lf 136347495235595) (lf 882790196339834906) (lf 112710479126669)) (node (lf 3959873587) (lf 9150666010240467468316) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 7896125303430559924288) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437720) (lf 1130514568553513002) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117110136348821) (lf 8456585227) (lf 882796793409601574) (lf 117110136348821)) (node (lf 136902151184565) (lf 1035947767908483112) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245001371) (lf 8486529206778466173004) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 666607518621007880) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 136351522422836) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 1116987274044571692) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012188368994) (lf 1130496974085505032) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3162443) (lf 6789068428839538032652) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 12483387450) (lf 7453232284685629177876) (lf 872488965)) (node (lf 26941055131661) (lf 15436071014) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495237412451287052) (lf 963870384271835190) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 137999849668640) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 94566456066059) (lf 828753594659684388) (lf 385055)) (node (lf 1387137825643986964) (lf 864790088797028392) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834291348) (lf 8486484164185122619456) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884494345342271550) (lf 1103489673193881656) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 100066162565266) (lf 119857237147676) (lf 1071950177185366058) (lf 100066162565266)) (node (lf 1126004372998078618) (lf 1117024657037197352) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832738461) (lf 1080980466318524500) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 972852292208590856) (lf 3326247) (lf 3326247))) (node (node (lf 2886000675) (lf 109963645616186) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 864790092957876276) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755017) (lf 1103463281961631756) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490133) (lf 7969687071156861091852) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 16644137080) (lf 693636808134836246) (lf 73735)) (node (lf 129754184654988) (lf 1116978477548240924) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449747535) (lf 1116992771602710582) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 138000520839204) (lf 2056403) (lf 2056403))) (node (node (lf 2214731785) (lf 981886982677020730) (lf 1071953475719790628) (lf 2214731785)) (node (lf 101717107957927) (lf 1116994970222805032) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650839) (lf 1080969472141819968) (lf 16577650839) (lf 16577650839)) (node (lf 3416479) (lf 1130534361105285182) (lf 3416479) (lf 3416479))) (node (node (lf 102814874558611) (lf 14630469672) (lf 8781623057767711047736) (lf 102814874558611)) (node (lf 105015911309471) (lf 8043618180232095678508) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967087321) (lf 8486529214475047567450) (lf 14967087321) (lf 14967087321)) (node (lf 3244337) (lf 765686710423339016) (lf 3244337) (lf 3244337))) (node (node (lf 88859811084653856798556166) (lf 12885770304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503843523) (lf 963869283418030132) (lf 15503843523) (lf 15503843523)) (node (lf 1630363545429098570) (lf 1103464382010146836) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342687) (lf 6789149493632830849036) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1138699) (lf 85771236130844) (lf 82470352060438) (lf 1138699)) (node (lf 62126769446953) (lf 7527109337371195686940) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728595) (lf 981886980462428218) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 1103478676869480486) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 112159515033676) (lf 7453277330577507614758) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1117002666804314152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 8855464086054305038408) (lf 14564368585) (lf 14564368585)) (node (lf 3244303) (lf 134706147213416) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 126455380754476) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567416) (lf 9150539918246993887276) (lf 12953567416) (lf 12953567416)) (node (lf 1035953273856082082) (lf 1080990362862747750) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473723) (lf 7969876220142187741192) (lf 3473723) (lf 3473723))) (node (node (lf 31338833174537) (lf 119860458373196) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852041) (lf 7527109351664846848054) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574823) (lf 1130534358286712852) (lf 69826572574823) (lf 69826572574823)) (node (lf 3391851) (lf 7969876222341210996748) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 81369229426708) (lf 1138821)) (node (lf 58827831861283) (lf 14362329174) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410282221763) (lf 918834386655871030) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584210993) (lf 1130496975293464602) (lf 7584210993) (lf 7584210993))) (node (node (lf 6346382602072256233604) (lf 864785690750451719) (lf 828753594659684384) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 819749693805658152) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 918839885556187200) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056411) (lf 1130534359763107882) (lf 2056411) (lf 2056411))) (node (node (lf 954862087519248530) (lf 131950724497520) (lf 1071947978162110502) (lf 954862087519248530)) (node (lf 136352328261814) (lf 119855223881768) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029609626) (lf 9150621000632472748108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 693629111553441800) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 109963377180726) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 8855256909476329340980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007335) (lf 1130504670667014152) (lf 15504007335) (lf 15504007335)) (node (lf 3457357) (lf 666609716033650700) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 13691347020) (lf 7453277320681902964756) (lf 1409392645)) (node (lf 1351106279510458404) (lf 136355548954736) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871693) (lf 981884782781349942) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 138001057775648) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 981883684142137396) (lf 1071947978161569828) (lf 1187979)) (node (lf 1098979476296319124) (lf 1116991671687872552) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12618104419557713788950) (lf 981890280339488832) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 991345) (lf 138001057972280) (lf 991345) (lf 991345))) (node (node (lf 963870386419851410) (lf 131951865233436) (lf 7969876242132420296752) (lf 963870386419851410)) (node (lf 1564735) (lf 7084360466799689891884) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 1080980467258097748) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162411) (lf 6494001586253917896712) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 126456320278586) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 9150485879449511854132) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454227529) (lf 137998104789004) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227993) (lf 855760899175350284) (lf 3227993) (lf 3227993)))) (node (node (node (lf 40134926016521) (lf 774704907143184412) (lf 6272640665065582018582) (lf 40134926016521)) (node (lf 7449485359) (lf 8043555121041219354652) (lf 7449485359) (lf 7449485359)) (node (lf 1695947) (lf 8043645209526441345082) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 134703328296996) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 918839886428602432) (lf 909834881834975268) (lf 5436088337)) (node (lf 101717107859607) (lf 1026926274868150312) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 918844282260521032) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 134703328591940) (lf 3211529) (lf 3211529))) (node (node (lf 120409073901723) (lf 16107044904) (lf 104460584615998) (lf 120409073901723)) (node (lf 105565935550622) (lf 8855301941074556616748) (lf 105565935550622) (lf 105565935550622)) (node (lf 1818840) (lf 9150666044325327929434) (lf 1818840) (lf 1818840)) (node (lf 3391797) (lf 7453277314084833198088) (lf 3391797) (lf 3391797))) (node (node (lf 127005875298467) (lf 112163608428616) (lf 127005875298467) (lf 127005875298467)) (node (lf 126457663258818) (lf 8855419039062914973748) (lf 126457663258818) (lf 126457663258818)) (node (lf 16175177957) (lf 134700106776596) (lf 16175177957) (lf 16175177957)) (node (lf 3424613) (lf 7969759128750899150860) (lf 3424613) (lf 3424613)))) (node (node (node (lf 614411) (lf 98959536488459) (lf 765696601867157530) (lf 614411)) (node (lf 91882494649641645491159056) (lf 8486367050803601473564) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430150867) (lf 8855473085556978401338) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 1130507971215212582) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1080980466318344203) (lf 7231952430489609371686) (lf 14161207443)) (node (lf 66524279136309) (lf 1117004865827602472) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117012018962530504) (lf 9150666034429723279432) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195157) (lf 630578716770140168) (lf 3195157) (lf 3195157))) (node (node (lf 990878240020267148) (lf 11543756844) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 963864886713696300) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 136347898544234) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211583) (lf 972852292208951304) (lf 3211583) (lf 3211583))) (node (node (lf 26940786647049) (lf 136353133035596) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101532535098123517960) (lf 837769593363054646) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 61030076833871) (lf 1130494776001740822) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539307) (lf 5682272796012252938260) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 7231817312605183361044) (lf 155653)) (node (lf 31339370061833) (lf 126458065109076) (lf 31339370061833) (lf 31339370061833)) (node (lf 118760746287240) (lf 7527136373262611120182) (lf 118760746287240) (lf 118760746287240)) (node (lf 110621361578709332567638062) (lf 1130507970141470742) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1155085) (lf 112159514787880) (lf 765696601867190298) (lf 1155085)) (node (lf 105564995944592) (lf 954848891365916700) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430134467) (lf 9150666026733141884986) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 134701315325990) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 1117012562409111563) (lf 828753597881057318) (lf 46732801187861)) (node (lf 66524816023605) (lf 116556688949288) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558297154224209946) (lf 9150539935839179931724) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 630578721601978376) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 112162266251316) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1026915281496997932) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 1130485978969063432) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178821) (lf 5534689831825006821388) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3383707) (lf 792714901499183124) (lf 1335435)) (node (lf 102815948431523) (lf 14630764634) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 8043735279319965663286) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 1130514567479771162) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 253969) (lf 1026915279751708683) (lf 107757508788256) (lf 253969)) (node (lf 12550824083) (lf 1026915279751708712) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237781) (lf 954868682575216704) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007261) (lf 134701986218032) (lf 2007261) (lf 2007261))) (node (node (lf 10256632915856606773254) (lf 100066027552796) (lf 828755796904312874) (lf 10256632915856606773254)) (node (lf 1414164371814629402) (lf 125352782102568) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853197) (lf 9150548947436481200212) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 765686706262507528) (lf 3195173) (lf 3195173))) (node (node (lf 1297054836638056464) (lf 125356540198966) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125907571876035) (lf 7379562419573154644020) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454243941) (lf 134699301863432) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260753) (lf 5682272791614206427148) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9463472261) (lf 15301640203) (lf 7453367392674450538516) (lf 9463472261)) (node (lf 97318390292621) (lf 819740897712603164) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 9150620988537844842550) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 16442523680) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 1116991671687872523) (lf 93465468026916) (lf 1695903)) (node (lf 34638441930775) (lf 100062672109608) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881943) (lf 1026926276613275712) (lf 122610110881943) (lf 122610110881943)) (node (lf 3219847) (lf 1130534360702631992) (lf 3219847) (lf 3219847))) (node (node (lf 85231410240267290920763402) (lf 12214255656) (lf 7969849224932702535736) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 7084369473998944649260) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070927) (lf 981902374967394390) (lf 14967070927) (lf 14967070927)) (node (lf 3375405) (lf 7969741112153366380552) (lf 3375405) (lf 3375405))) (node (node (lf 55528894308389) (lf 109964048269376) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 7896161325630509187124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 1130500272888872972) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440987) (lf 747674506507878412) (lf 3440987) (lf 3440987)))) (node (node (node (lf 110510650499205) (lf 900805696709787676) (lf 7453250300183650320406) (lf 110510650499205)) (node (lf 7449468967) (lf 8412526031313100505116) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 864793391492759610) (lf 16040845519) (lf 16040845519)) (node (lf 2007221) (lf 134704670638116) (lf 2007221) (lf 2007221))) (node (node (lf 96766755176584) (lf 105561572507659) (lf 130849266532388) (lf 96766755176584)) (node (lf 135802505322647) (lf 105561572507688) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549304248486494280) (lf 954873080621727816) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3178765) (lf 1130534361910591562) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539877081226) (lf 105564659515436) (lf 999906876395864132) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 8855355984270085161004) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806339) (lf 1117018059967381604) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 828737103596027912) (lf 3408183) (lf 3408183))) (node (node (lf 26940786663461) (lf 126457259802696) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852101) (lf 1116991671688314932) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906480301) (lf 1130496974890811412) (lf 15906480301) (lf 15906480301)) (node (lf 3408231) (lf 792710507210866700) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548871) (lf 3506547) (lf 8781343814799604269076) (lf 548871)) (node (lf 89464347826477860678582308) (lf 14228111444) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 58829979607107) (lf 9150449851752004452406) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436235982) (lf 134700241584150) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81000834017446539126980612) (lf 131948911853575) (lf 7453232287984164061210) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 9150620974244193681436) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 8855337980866691924032) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032793) (lf 1103483075184492586) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136283283) (lf 125352782102539) (lf 8781505954281794551846) (lf 117110136283283)) (node (lf 106115288719541) (lf 1117010363385823272) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510733373595) (lf 963882478899740748) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 6124985639985762959368) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 126455917625396) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 94566456573996) (lf 14161633475) (lf 14161633475)) (node (lf 134156258156740) (lf 137997836386312) (lf 134156258156740) (lf 134156258156740)) (node (lf 3342661) (lf 6124985642184786214924) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 327691) (lf 81369229459476) (lf 1597603)) (node (lf 102266058326154) (lf 15435907174) (lf 102266058326154) (lf 102266058326154)) (node (lf 44535388872717) (lf 8043744286519220420662) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175186096) (lf 1130534358689366042) (lf 16175186096) (lf 16175186096))) (node (node (lf 385035) (lf 1080958476085461003) (lf 6979977248) (lf 385035)) (node (lf 1387139475112869924) (lf 1116987273641295912) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9003002018649834406036) (lf 9150548936441364922432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523735103) (lf 138000521297968) (lf 8523735103) (lf 8523735103))) (node (node (lf 84023517546408279781031942) (lf 112160655638556) (lf 909820590197129258) (lf 84023517546408279781031942)) (node (lf 105015911211163) (lf 131948912394280) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810589) (lf 981901275455766612) (lf 1810589) (lf 1810589)) (node (lf 3227943) (lf 828737101985251336) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 136351656640566) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 8486367063997741006900) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 134699302060040) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391829) (lf 7010456379322219577356) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 1138794) (lf 909808493958610964) (lf 13221601413)) (node (lf 129754184655018) (lf 981870486713860124) (lf 129754184655018) (lf 129754184655018)) (node (lf 1695823) (lf 100064014712886) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 137999849668644) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 1116992771199516683) (lf 909823886718533668) (lf 2214731789)) (node (lf 93696104730989123407855654) (lf 1035930175722176552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134423) (lf 1116998268758081600) (lf 14430134423) (lf 14430134423)) (node (lf 3285391) (lf 1130522266477199422) (lf 3285391) (lf 3285391))) (node (node (lf 87421711769747) (lf 13690830888) (lf 909828285167910968) (lf 87421711769747)) (node (lf 106115691405495) (lf 9150404810258172526636) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245099727) (lf 117656200757334) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522861) (lf 7010528434717234380808) (lf 3522861) (lf 3522861))) (node (node (lf 1368103) (lf 119859653066816) (lf 1368103) (lf 1368103)) (node (lf 14430101705) (lf 9150539922645040398388) (lf 14430101705) (lf 14430101705)) (node (lf 108807456308923179341512744) (lf 1130525561656688652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162463) (lf 909804095509135372) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13422895236) (lf 1035913685531148316) (lf 7453340372176197894166) (lf 13422895236)) (node (lf 35737416605737) (lf 7527091322972686172188) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396716465226540220432) (lf 918836587021303866) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147479) (lf 16845176868) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 1026932871938015243) (lf 765703203097755686) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 1026930672914726952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384969) (lf 9150566955237920948296) (lf 14564384969) (lf 14564384969)) (node (lf 3326221) (lf 138004682096720) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 117659287601196) (lf 118754235842640) (lf 15944730714125)) (node (lf 4362477601) (lf 8043735273822407524396) (lf 4362477601) (lf 4362477601)) (node (lf 15369789603) (lf 1117018060370149476) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 855758702970912776) (lf 3359035) (lf 3359035))) (node (node (lf 31339370061863) (lf 13422805064) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933166948361) (lf 1116991672091082804) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574827) (lf 1130514567077117972) (lf 69826572574827) (lf 69826572574827)) (node (lf 3228009) (lf 828739302619283468) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 855765297221861396) (lf 548883)) (node (lf 32438747504683) (lf 14362165334) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 900819989488533558) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913489) (lf 134700509462554) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552868493) (lf 8456044555) (lf 84669375315994) (lf 112711552868493)) (node (lf 12282405043) (lf 1080949680932519964) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522516036) (lf 8043699256020504772672) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437688) (lf 138000118448170) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117110136283269) (lf 9329164394) (lf 972868784883367974) (lf 117110136283269)) (node (lf 105565532897460) (lf 119853881704488) (lf 105565532897460) (lf 105565532897460)) (node (lf 120410684874907) (lf 8855464088253328293964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 6272568599774962565128) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 12080627764) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 7084369478396991160372) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 1103478674856214536) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 7010429357724455305228) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 12885426183) (lf 747678908983590932) (lf 1409359877)) (node (lf 24741897609229) (lf 16107044970) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 8412697182392592056374) (lf 130305886871749) (lf 130305886871749)) (node (lf 974899) (lf 138000118136864) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 94567329153068) (lf 909818389160312868) (lf 647199)) (node (lf 1387139475112755220) (lf 954862082686615592) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1761367) (lf 981890278997311552) (lf 1761367) (lf 1761367)) (node (lf 1040505) (lf 1103492971728814136) (lf 1040505) (lf 1040505))) (node (node (lf 117658348609682) (lf 125354795368476) (lf 7010591507102250238000) (lf 117658348609682)) (node (lf 1126004372998013082) (lf 131949851967528) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 1117009263874359380) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 74773770305544) (lf 3408169) (lf 3408169))) (node (node (lf 11476983971) (lf 116560715481146) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 7822320306140008218676) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500754985) (lf 1130484879725854732) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539285) (lf 76968230125580) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 1032203) (lf 7010456384819777716246) (lf 188423)) (node (lf 3288719403) (lf 85770363011100) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 7379562422871689527354) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 134702522892324) (lf 2056371) (lf 2056371))) (node (node (lf 3288473609) (lf 102263910383674) (lf 101162049536036) (lf 3288473609)) (node (lf 105015777091751) (lf 102263037575208) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 1116998269160849472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 1130514570298343492) (lf 3514795) (lf 3514795))) (node (node (lf 120407060603027) (lf 15301640232) (lf 882809985938522174) (lf 120407060603027)) (node (lf 864796144299327646) (lf 7379562415175108132908) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14899970264) (lf 8855473103149164445786) (lf 14899970264) (lf 14899970264)) (node (lf 3260721) (lf 8781415865796572561416) (lf 3260721) (lf 3260721))) (node (node (lf 88859811120682653817520134) (lf 131954281152576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503909059) (lf 8855401024664405458996) (lf 15503909059) (lf 15503909059)) (node (lf 1630363545429098538) (lf 1130485979774369812) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3514795) (lf 7453232280287582666764) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106507) (lf 94560953106439) (lf 972859989864153110) (lf 106507)) (node (lf 91880723694654925561987088) (lf 8043618171436002656284) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839167571) (lf 981886981804605498) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 1130500274633703462) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 1080976068271767563) (lf 7969786164642314584102) (lf 14161191059)) (node (lf 1515577) (lf 954875276826345512) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 9150611991234194735176) (lf 16711885013) (lf 16711885013)) (node (lf 3260687) (lf 138004682096744) (lf 3260687) (lf 3260687))) (node (node (lf 86321998758028) (lf 11543593004) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953567408) (lf 954857687458938924) (lf 12953567408) (lf 12953567408)) (node (lf 1876069) (lf 1117019159881777254) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 882780300735184904) (lf 3506491) (lf 3506491))) (node (node (lf 57728185999399) (lf 125358016593996) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 7822257256844736544822) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574799) (lf 1130488178931875862) (lf 69826572574799) (lf 69826572574799)) (node (lf 3441003) (lf 882782499758440460) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 972858889278324756) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 125358956118106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 8855355989767643299894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856716849) (lf 1130500273828397082) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7526974222789667537028) (lf 864785695783780396) (lf 909818389160312864) (lf 7526974222789667537028)) (node (lf 12550856883) (lf 837764092583575592) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522401300) (lf 7896161332227578953792) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056379) (lf 1130504673351368752) (lf 2056379) (lf 2056379))) (node (node (lf 954862087049461892) (lf 136347898544139) (lf 7010555475006696325162) (lf 954862087049461892)) (node (lf 136352328261812) (lf 1035953265466703912) (lf 136352328261812) (lf 136352328261812)) (node (lf 9224362949183415074970) (lf 112158642618444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 693629114774667272) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 112162400469046) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 9150404814656219037748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 1130507969201946632) (lf 16577847527) (lf 16577847527)) (node (lf 3490125) (lf 7969660049559096819724) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 14227767307) (lf 7010591491709087449108) (lf 2483134469)) (node (lf 11068262641749675245580) (lf 16107159664) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 8855464076158700388406) (lf 121509793800333) (lf 121509793800333)) (node (lf 1666396739890462770) (lf 138001460477984) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302673) (lf 1026919677798285323) (lf 792726996127137828) (lf 1302673)) (node (lf 134152566751380) (lf 98964502642728) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610110882003) (lf 8486529200181396406336) (lf 122610110882003) (lf 122610110882003)) (node (lf 991297) (lf 1103503966845255736) (lf 991297) (lf 991297))) (node (node (lf 1269787) (lf 136349911810076) (lf 882802290967740464) (lf 1269787)) (node (lf 35738356244535) (lf 7822230229749414133804) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913148743045081579550) (lf 1117009264277127252) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195179) (lf 6789149491433807593480) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 12483117114) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 900818889976905780) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454227497) (lf 134699569938444) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277145) (lf 882782497342226444) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740061023700435124228) (lf 810733704162213916) (lf 6789149499130388987926) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 8412490002516081475612) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 8486367067296275890234) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 134703730999332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 981890281211904064) (lf 972885277557686308) (lf 5436219409)) (node (lf 135802102669479) (lf 1035933474257109032) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882121) (lf 9150503904843137646664) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 138002265931850) (lf 3227913) (lf 3227913))) (node (node (lf 6862900449933387776138) (lf 16643981352) (lf 1071961172301643838) (lf 6862900449933387776138)) (node (lf 105015844192414) (lf 9150449846254446313516) (lf 105015844192414) (lf 105015844192414)) (node (lf 1802456) (lf 1080983765792981082) (lf 1802456) (lf 1802456)) (node (lf 3424565) (lf 7969786148149640167432) (lf 3424565) (lf 3424565))) (node (node (lf 12215181474) (lf 116561655005256) (lf 12215181474) (lf 12215181474)) (node (lf 126458200129730) (lf 9150566944242804670516) (lf 126458200129730) (lf 126458200129730)) (node (lf 16175177933) (lf 137998641659924) (lf 16175177933) (lf 16175177933)) (node (lf 3457381) (lf 765688909446594572) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1155211) (lf 100059182333963) (lf 855768595756744730) (lf 1155211)) (node (lf 106114751766673) (lf 864776897476165660) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 9150620990736868098106) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 1130514568285077542) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1117009263874179083) (lf 7453313359374526644262) (lf 12013756563)) (node (lf 35737953558569) (lf 112158642372648) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 1080973870188331080) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 6272523563778688778248) (lf 3227925) (lf 3227925))) (node (node (lf 120956816359564) (lf 100067638165556) (lf 120956816359564) (lf 120956816359564)) (node (lf 5033730115) (lf 981879283881033772) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 1117024657439916144) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244351) (lf 74773770665992) (lf 3244351) (lf 3244351))) (node (node (lf 57727649128485) (lf 13691240524) (lf 57727649128485) (lf 57727649128485)) (node (lf 14564270277) (lf 8855274924974350483510) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324303) (lf 1130496975025029142) (lf 69826438324303) (lf 69826438324303)) (node (lf 3285391) (lf 693635708891643924) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 7453178241490100633620) (lf 286725)) (node (lf 57728186064937) (lf 14227947604) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 132507192058063) (lf 1130514567211335702) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 42334217805837) (lf 119856096297000) (lf 909811792090529818) (lf 42334217805837)) (node (lf 131954281685164) (lf 8043744272225569259548) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430134419) (lf 1080966173606936634) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 137999850209318) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046450943836164) (lf 125351439925259) (lf 8781478932684030279718) (lf 10182981046450943836164)) (node (lf 66524279119913) (lf 981902372551442472) (lf 66524279119913) (lf 66524279119913)) (node (lf 1558295504352788506) (lf 954875279644983372) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 5682263782215928414216) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 116560312827956) (lf 6375612447) (lf 6375612447)) (node (lf 1663171) (lf 8855473077860397006892) (lf 1663171) (lf 1663171)) (node (lf 134156258156770) (lf 1130488177992351752) (lf 134156258156770) (lf 134156258156770)) (node (lf 3195205) (lf 5682263784414951669772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3539327) (lf 828743699055018004) (lf 1597579)) (node (lf 94569476931722) (lf 131956697071716) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921925) (lf 8855392018564662329398) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175186156) (lf 137999044706330) (lf 16175186156) (lf 16175186156))) (node (node (lf 385041) (lf 1026915282369413164) (lf 972885277557686304) (lf 385041)) (node (lf 6863008549520194945170) (lf 1035922479140667432) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307415701) (lf 8043744292016778559552) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 1103500667773452336) (lf 1941725) (lf 1941725))) (node (node (lf 10256777031044682629126) (lf 102265050841116) (lf 7453340383171314171946) (lf 10256777031044682629126)) (node (lf 1414162721943142426) (lf 126450951569448) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853149) (lf 963886876946251860) (lf 14832853149) (lf 14832853149)) (node (lf 3309861) (lf 74773770272776) (lf 3309861) (lf 3309861))) (node (node (lf 10625612834976808796176) (lf 126456051843126) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289283) (lf 7527136372163099492404) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 137997836746760) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293521) (lf 693631310845132812) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10000343173) (lf 15301959780) (lf 882786896194338836) (lf 10000343173)) (node (lf 130304007577771) (lf 837755296490520604) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472097464460) (lf 1035927978309894198) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007219) (lf 16845176864) (lf 2007219) (lf 2007219))) (node (node (lf 113260302041226) (lf 98964502642699) (lf 1071950177184858148) (lf 113260302041226)) (node (lf 31339772698647) (lf 1116992771199516712) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577667287) (lf 1035933474525855808) (lf 16577667287) (lf 16577667287)) (node (lf 3227907) (lf 1130511271360757822) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 12482723880) (lf 7453367412465659838520) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 7822239236948668891180) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070879) (lf 9150621006130030886998) (lf 14967070879) (lf 14967070879)) (node (lf 3440941) (lf 747672311913824264) (lf 3440941) (lf 3440941))) (node (node (lf 55528894341157) (lf 112163071557696) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 8043735278220454035508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642281) (lf 1103483073171226636) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473755) (lf 765688905285795852) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9664798852) (lf 918820095219302428) (lf 7453313350578433622038) (lf 9664798852)) (node (lf 7449600047) (lf 810733703289798684) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418185) (lf 900822188511789114) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 134705073340452) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 963880277192015879) (lf 6789167522324991524902) (lf 1204243)) (node (lf 135801968320663) (lf 918844280247222312) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 963880279876485192) (lf 14564384981) (lf 14564384981)) (node (lf 3195149) (lf 16442523728) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 109962706092076) (lf 1071964470836527172) (lf 1286173)) (node (lf 4362592305) (lf 9150503889449974857772) (lf 4362592305) (lf 4362592305)) (node (lf 7181492323) (lf 125352782151780) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 828737105206640648) (lf 3424567) (lf 3424567))) (node (node (lf 31338833174565) (lf 13422641224) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 98964503085108) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994217999302828) (lf 1103483073708097556) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3457383) (lf 7010591487311040937996) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3539315) (lf 81366276636692) (lf 155659)) (node (lf 89464347826474012186542088) (lf 119861129461846) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 99739700883462732043010058) (lf 864791192469504054) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 137998776467478) (lf 16040902862) (lf 16040902862))) (node (node (lf 86321394720901) (lf 131948911853579) (lf 765696606027989018) (lf 86321394720901)) (node (lf 3691421747) (lf 1035913684658733084) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9150485886046581620800) (lf 1744981) (lf 1744981)) (node (lf 13872496543862660726840) (lf 1130504672948715562) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 99516339626117) (lf 131948912394251) (lf 882796791798988838) (lf 99516339626117)) (node (lf 136901614297269) (lf 117656200593448) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066955) (lf 9150566957436944203852) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 7231790284410349322248) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 12080463924) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 9150666019036560490540) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103473177297993736) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 6272559594774731063308) (lf 3408201) (lf 3408201)))) (node (node (node (lf 873787397950750852) (lf 12080734260) (lf 81370840072212) (lf 873787397950750852)) (node (lf 1417261) (lf 131956831289446) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104516) (lf 8486466144289054965814) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175169712) (lf 16441966624) (lf 16175169712) (lf 16175169712))) (node (node (lf 647179) (lf 1116987273641295883) (lf 765703198936973348) (lf 647179)) (node (lf 1387139475112869908) (lf 94566456066088) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9002984002601856041108) (lf 963875881829974080) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523604031) (lf 1130534360165761072) (lf 8523604031) (lf 8523604031))) (node (node (lf 118209782145171) (lf 116558702215196) (lf 93465468338218) (lf 118209782145171)) (node (lf 102816351084699) (lf 136347495776296) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 1026937271729553492) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 855758700152127496) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 12214845494) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 864790091615698996) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454243913) (lf 137997836943368) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424597) (lf 7231817308207136849932) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 16107266160) (lf 81370840432660) (lf 13221666949)) (node (lf 1062946280693907596) (lf 1026906483658653724) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465227) (lf 9150666024534118629430) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 138000118136868) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 864793392365174842) (lf 972874282441244708) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 102261695397928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577716439) (lf 105561572851776) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 134702925938750) (lf 3318163) (lf 3318163))) (node (node (lf 102815008792731) (lf 14227767336) (lf 101162049732664) (lf 102815008792731)) (node (lf 106115691405471) (lf 819749698637578284) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245099679) (lf 9150666042126304673878) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178801) (lf 7453250292487068925960) (lf 3178801) (lf 3178801))) (node (node (lf 56628540153895) (lf 125357211287616) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503843529) (lf 954862085505450036) (lf 15503843529) (lf 15503843529)) (node (lf 108807751488355205487591464) (lf 134699570495500) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277151) (lf 972854491231846412) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13422952585) (lf 85771235967004) (lf 8781505945485701529622) (lf 13422952585)) (node (lf 62125695672361) (lf 819740902544556060) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226540187664) (lf 8855392020763685584954) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147447) (lf 138004682096676) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1026932874555457612) (lf 8781415882289246978086) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1035937872303685672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885015) (lf 981894678385999944) (lf 16711885015) (lf 16711885015)) (node (lf 3162383) (lf 134704670769240) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 119858310889516) (lf 122052770775120) (lf 18143888187405)) (node (lf 106115691389105) (lf 8412670155297269645356) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 1117019159479009382) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 7453367386077380771848) (lf 3391803) (lf 3391803))) (node (node (lf 26940786663433) (lf 116561923440716) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 7084387493895012302902) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929871) (lf 134700107366420) (lf 62129856929871) (lf 62129856929871)) (node (lf 3309929) (lf 828739304229896204) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 882786895388737556) (lf 548899)) (node (lf 58827831877675) (lf 131955757547606) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 7822338321638029361206) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856913457) (lf 137999044345882) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552835717) (lf 810742494416699403) (lf 91262015537184) (lf 112711552835717)) (node (lf 12550840499) (lf 1116978477951549468) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522515988) (lf 8412634137495366893632) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521802424) (lf 1130525563669954602) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 810733704834072708) (lf 1117024657037197323) (lf 91266445082662) (lf 810733704834072708)) (node (lf 1116998273120780468) (lf 1080983764853276712) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956933029675210) (lf 9150611993433217990732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490077) (lf 675614716265152520) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 102266795671606) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 8043600170231632674868) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238713586335782) (lf 1130500272620437512) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3260747) (lf 7231790286609372577804) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 12885426187) (lf 6494019607249497178132) (lf 2483101701)) (node (lf 26941055082509) (lf 16643981418) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 8486484158687564480566) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 138000520839200) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 918833285130780683) (lf 972868784883023908) (lf 647215)) (node (lf 101716973740181) (lf 981883680853491752) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 8855419045659984740416) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040497) (lf 1130514569493037112) (lf 1040497) (lf 1040497))) (node (node (lf 117659959222418) (lf 126454307012636) (lf 828759095439196208) (lf 117659959222418)) (node (lf 1126002723126591642) (lf 136347898544168) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232909938767) (lf 116556689129556) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457321) (lf 1071931485487136776) (lf 3457321) (lf 3457321))) (node (node (lf 12013854883) (lf 117660227125306) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 8043681235024925491252) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273269289) (lf 1130485979237498892) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359063) (lf 747674506507845644) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 1138814) (lf 855766396733489174) (lf 319495)) (node (lf 3288719399) (lf 6641602571436743295004) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 7822284280641524072506) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 138001057775652) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 1116994970222805003) (lf 882809985133166628) (lf 5435957257)) (node (lf 105015777091735) (lf 900825483422728232) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 8043699260418551283784) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 134703328395332) (lf 3547567) (lf 3547567))) (node (node (lf 120409073885339) (lf 15435874344) (lf 882809987549134910) (lf 120409073885339)) (node (lf 105565935583414) (lf 8043645201829859950636) (lf 105565935583414) (lf 105565935583414)) (node (lf 14899970264) (lf 9150621008329054142554) (lf 14899970264) (lf 14899970264)) (node (lf 3309873) (lf 6789194527430081380360) (lf 3309873) (lf 3309873))) (node (node (lf 88859811120685952419553286) (lf 136352327729216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503909071) (lf 963869284760207412) (lf 15503909071) (lf 15503909071)) (node (lf 1630363545428901930) (lf 1103466581033435156) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375461) (lf 7010528436916257636364) (lf 3375461) (lf 3375461)))) (node (node (node (lf 221195) (lf 94560953106443) (lf 84664811520026) (lf 221195)) (node (lf 91882494582086001678942224) (lf 837755299711893532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 1026922978078392378) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 1103483074916057126) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 1117004865827602443) (lf 792724800862027814) (lf 10403111059)) (node (lf 35737953558581) (lf 981896874993221672) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762026697) (lf 9150620998433449492552) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293455) (lf 5460866824533992112136) (lf 3293455) (lf 3293455))) (node (node (lf 120956816408724) (lf 131952938975276) (lf 120956816408724) (lf 120956816408724)) (node (lf 106115624272048) (lf 8043744281021662281772) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731139264581) (lf 1117024657037197418) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522875) (lf 909801896888844296) (lf 3522875) (lf 3522875))) (node (node (lf 57727112241161) (lf 126457528238156) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745161) (lf 8043618185729653817398) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574767) (lf 137998775877654) (lf 69826572574767) (lf 69826572574767)) (node (lf 3457387) (lf 909804097522712588) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1071938082556870676) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 14630600794) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 9150503894947532996662) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584161873) (lf 1103483074110750746) (lf 7584161873) (lf 7584161873))) (node (node (lf 7527046280383705464964) (lf 918828887084204043) (lf 91264834125856) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 864785690750451752) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 8043735284817523802176) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056429) (lf 1130507971886301232) (lf 2056429) (lf 2056429))) (node (node (lf 7822230220957683957892) (lf 10469310492) (lf 7453277332776530870314) (lf 7822230220957683957892)) (node (lf 1531963) (lf 125351439925288) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 9150666036628746534988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277089) (lf 693629116385280008) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 116560447045686) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115943860034904068) (lf 819754096684089396) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040911015) (lf 1103489669972656136) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 8191020978444014092300) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630618117) (lf 14228217940) (lf 7231952420594004721684) (lf 4630618117)) (node (lf 1351106279510458380) (lf 16644030584) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886822541) (lf 1026920779055136822) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 138002265882656) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 98963160465419) (lf 855777391849848868) (lf 1695889)) (node (lf 134152768102548) (lf 837769590141796392) (lf 134152768102548) (lf 134152768102548)) (node (lf 14564384979) (lf 1026926275271098432) (lf 14564384979) (lf 14564384979)) (node (lf 925761) (lf 1130525564609478712) (lf 925761) (lf 925761))) (node (node (lf 50029725442067) (lf 10470015004) (lf 1071953475720249392) (lf 50029725442067)) (node (lf 69823350956091) (lf 8855247897879028072492) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382577569822) (lf 8412697199984778100822) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244331) (lf 7231871349203642138632) (lf 3244331) (lf 3244331))) (node (node (lf 1017911383730471075) (lf 131953878499386) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 8412670172896167502018) (lf 7822338320538517733428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738633) (lf 137998104821772) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342681) (lf 909804095509102604) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9740205138888510980100) (lf 819740903416971292) (lf 7453232285785140805654) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 8855211860285916020764) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 864793390150582330) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 138002265882660) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 1026926277485690944) (lf 107759119400996) (lf 9731940489)) (node (lf 105015642841255) (lf 105560230330408) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 7896161336625625464904) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 1130522267282505802) (lf 3260681) (lf 3260681))) (node (node (lf 8043492070650799079562) (lf 1032232) (lf 972885277557784644) (lf 8043492070650799079562)) (node (lf 1581121) (lf 864785694911365164) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 1117012562812010586) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 792708308187611144) (lf 3473717) (lf 3473717))) (node (node (lf 15436406946) (lf 117661166649416) (lf 15436406946) (lf 15436406946)) (node (lf 126458200178888) (lf 981883683269722164) (lf 126458200178888) (lf 126458200178888)) (node (lf 16175177901) (lf 134700106809364) (lf 16175177901) (lf 16175177901)) (node (lf 3506533) (lf 7010555458514021908492) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1269899) (lf 105562444922920) (lf 882790193923620890) (lf 1269899)) (node (lf 132504104607917) (lf 9150449837458353291292) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 1035930177333149754) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 134701315129382) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 1117010363385823243) (lf 828753596270444582) (lf 14161240211)) (node (lf 66524816023607) (lf 963886874261880872) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232909840411) (lf 1117002667207360584) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 7231754255613330292744) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 9150566939844758159404) (lf 1614019) (lf 1614019)) (node (lf 1603338648727339044) (lf 1130480481410842632) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277119) (lf 972852293282758664) (lf 3277119) (lf 3277119))) (node (node (lf 31338833158153) (lf 117661971955796) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495625) (lf 9150422830154240180278) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324271) (lf 1130500273559961622) (lf 69826438324271) (lf 69826438324271)) (node (lf 3309935) (lf 6125012668180596998164) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p35286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb440886f3018e113405c525582ca0aac1228e9b04ba01e402b869d033e066c7788e1123fe02e437986c90e5a484416082c706ae0dbc7625253855639243cb80d324a3086c6d8524f9cde3a240d782ab00fa0594117869f0d3a09a4126822d005248bc7168077249e493406c8e48a49f0aac03e8797089a47fc063819f1de1493612b80570d3a02e490686f306be1b241ab872d05820742925c35f05820d5a922c2c10249488e1ae835905aa0de2394d2230e51490e0c48124a40b207c39442ab855603049025233a4661c0a902c165234639246e8822f0d3a0d641af920502ce05ac9208e2ca40b033490a807503461c6c36286e7011200c401991b31b610aae34f8165055609426f9c8210e210aae6e881651c92033490a8075045e1a7434d822d1cde007c014802d036a00f4744922f1c5a05ac04486e50d861c3c1558359018a067c0cd84231de2384477280ed09fe051a155d22f1cde05948d186550c820dbc76282b903ce374472486a11c5a05e40b58a430556045c6f951a38d3e094a3cbc1650d3e1a7405e835904fa094c0b2869d017a0d6413e8eaf06be47e405f80bb045e1a6c04a80df08423bb472483791b623b9490a82d500a601ec744825703de481a366c79f08d1085605c871110421bc2006c1470e221c5436286cd0de21e5c05c800d081d05960b291f11d36392490a91a3017a067c0cd81971de2384471691ff2406481410a523d8e2a1ff43cb421581da015403c92350172085491cc14524661c3a8d1ce4924721a748d1924323e547d634e91f4a34747c474d9239247a468c1718e8904ba06cc02b82c11c924854762869d248a03241ac835f06f2068c07187191b621b0c0f9872903a149168f88e9b02ca493491e91a305c63a2412e80571c92485403c924524954936350869d00fa01fc0bc886f042e2182925c69d06b2031c1af844d2493068c05c9247a4121c62922d2051c91468e91c923d0582392490a869d1c2201541ac835f06f2468c09287030d861c6492192050345490e0b392411c5a480c0b580e11ba1490634e869b247f01fc0b05203a40605ac03e8dd0a47b1a741ae52398d3a48e4757836f06b248ee05e8284a47347c474d8165046239ba91bc0b9246b1bbc919c6c30e320692918c0df00cd48be0cb91eaa45b03bc099522b8e121ff43975229824a0174913c7032447207c36c521d8e361bee41086fa82cb4874911836f1d5e21d40b2869d1cde079474482d506b9488e0b28ec51cde080477a521d90ea487290fc825100947c634e91e3810208a28d1c0e701da47c254ec08323452a66367873090eb1a843f9c19f0ab1059634d8aa302ca067c0cb8ef11c5a13fc8fe4165955e059435c8a9e84370114033421990461fca0b2ca9d0436384434e887910ea485c34d86550c820d7c10c8ec506ba0b048f1816501e237cc15d8e6f05562a628f1ce4902ce38b407681250e061b0c776871901b6068a54ec8790d3a2a7434d8aa3148205848f1421986be2aa434e8a9d10f2486c74d821910ea21dc90b836f1d5e481c776421b95521a7454e887924363a6c10c821b10ea21dc34d8aa3242e1a840cd920f1c5a05045208e4902f205dc077921f24460de4912c2d70265488e0cd869d01c20d7406382c105c611347448eed03a2036c910c73101721b3c37b521f8336487634e8358a41f1a7434d920ea4371a741145219880601b290bce49242b05fc34e869b0302060c7168e11242701fc90740b1816602c4908c1b303a1483e07b8164a41b09d4905c0b90e9e482640f86eea40f1a6c06e82750e9e1b0c37780b9089e47f2902c0db1dd9480e0b3816902d637cc6e892018096026a8ffc69b08aa47f668c8ee4a3f72ab435a8aaea3f31a748fbc0bd06b947d607191f386f20d628f8d1eb1c5947be35b8b8ea3db1a843298641076212aa8f5c69d0d3647a603f8164a3cf11842a851e58d762e428f1c1411c5947862308554a3bf03141ac47698cc60eac29784aa8daf1b5c3b451d9a3b21db240dc1b70372197227bc65f09ee1a4a36ac6d510351d6e411875aa3bb199414a82baa3b71a0432f83110d2d476641287589013202431e51d786220d723d7c8170f5d475632f86948eeb1f243ea8774a3a71eac3e0c8250f8147463538626a39f197c34951cd89721eac3dbc8250f6d472e34e8333066a0a8c11351c9a38219723aec8170eb9471e1ba91c58506031a8e1c4790a054706014802b0ae546f629991bca37f06f411351bd812605e28ddc4d9237311d424a51b7803a00ac1e04ff39fe608dc89d51b589a2132c08051b381c6019a8d8c387230d3466041845b070e108a68bc0ef022d344e6898d170b4a16e468d4d179a3e169c68c4d139a2e34542d68d12a35f09dc8d6c729103e1d3a19bc69d066d1de640f8778a3571ff438451a9852e0ae28d3c0c3005d469622d83d8a347117421151a18d2619f433f83e0a33f189c8cec465018d466e07a848ca33314ac22351978c96195c26a47cd903e1f328cac0ef0231464e295844a8d3313e434c51918bca1aa28c7c65f0d31463634e8c82a317038c0355189903e1e7a8c3c08308b610728c2c6a10ab9460e6d184ff1b55460629986a8a2ff20543ecc8230fb145f632986450bca45ee29586a8a2f31024283517781fe057a8bac47f090200ba8b9c4790a0108360e782fd0419) (ReplayFast.packedGroup 6 0x49a402a869d024a0b041ab835f035149e634d845724ef346473e527580aa02e490a812ca4e703540678d9104363702934c0e701da49a2938c0dd017149be412876ca4db187430b8ee8a4d708bc11891f11d2549a69178e18a4cf03141ae52658d363462666cccd0d6a333a931ccc7244617cc6674e538306062470942778e7a394c13b4c49989a31242f98c408dcf20843735261a41609da90fc63d243e1f5a92fc8210e794826904872ca4bb015c5c54a5988c2296292dce7d1b462e2c06a91aea4b302e40458d558dde207c3724c7f80fa011404d4c798d3a31fc2f68c7895171a7434d8d5518f60504545520f8d420114023817a8da302e436886f89d7f1bcc05c4e5788ba1542714c1ad04592e2e0d981d2970f1a7432a864905de0de41ab4a598d362962596d1eb005208b252cc4d10aa11fce03f920e8d8b2e1c5c585f91721003600691a323e205943f986c514b2370a562c7070249296e07380ed245e386a52cce8b019e01d412d869d06f238d41ab835905c605fc0cf81971bfa3a5c52d8e1a8d8b059400687f323461a8434e807904c22b141bc835706b20b04171817f033e065c0bc8b2d046638a422c8e57019e08cc3628df71bea0dac52c4e299c8638a475f8a5982d62962362c05504c201e405c86f30d921c1c02a869b024a004c07686c524af34647124b2d9b7636dc6e68db901b2015422c80ed23e52b46596821715a1494602e800502493a7606e84531d391d5e3ab80b89d8b114c6d34e5390421d42562c165001a1fcc5628dc496fb011c0334ac584c201e434e83791c6e0d5c1ac80cd05c605fc0cf81971bfe3aa470e8a5b88b205ac76247f3a34647c4350869d0d360b541ab91f906ba07741af80c1018a05fc0cf8197003e00b40d6817908462b143f98e371c3a37147298e8b1d523a8c0b584ff046a296a3f9c055248a1fcc3628231046636fa3f9c0551cbe2df43f952458d4205e434d8dc31c9e386c71a8e931d2e08dc0b584ff14b52b160cd80c123e22b146fe51f3a3e602e291ec8110e0d488e6698ccb0bf2332275fce4306d63afa56fcadf15ca17b45704e5784b6380c71d8e2100aa03b406c81251cae4856383920990221bca8f9c6f52356049274ec0b90c3a1d5e37b82790d9f1b3c3ab4e698ba2381a6f0c07700f2386a3cbc0dd01aa369a006c69d001a488a369c81f0e050036006869f00fa0aac1268165017a05fc0cf819b032e1e5c03c82611bc21b4c0ee82d504363a726f0ce531bf2385c7188e6901b21164762807d02ce05a404d804b1bc11b4e0b2807d055600343cb826100f2066c0cf817f017a1b4c71b8dff1d52116475d821b1b2d3b1602a92369d77015401b80d3159b017439dc0b924121b62369c16500fa0aac00687970362065c0cd819f02fe1a7c12682310da62b341bc873a959b036406e8e408e771a6c39d8df700aa1b1444dcd191c7d1cee1308079159a1d3c36186ef0e76087c72b836b11362d7c2fe80b89caf380c75f805508b202e2566c26104ea09dc1b5861d1d751e5e0cb819b033e05fc34e8e8b1c3637f474b8e3504b601dc076805508b2036405c86f30d921c1c3698379248a0d5a369c2d503b9003634f807d055609340b2869b003e00a4016922f0da6395c05e80c502fe067c04f809b084610940b3800d03361e5a006c029245e06b400f869f0556093403c8261159a01540068b7d1c3a3aa475180ed08b213fc2e88413247a051a38ac7fd0e292df60fd82310d8a019c6d146c584c201e434d84570ba22df410f873d0d8a1bc405c80d91c2613fc721400d9ca6385c7188e691cbe03b406c800c9caf1a741ae82d5162e019c74e8e531cae08146c64e9d9d8a365c0ff8e9c9d8b07ec0fc8d9a959b1a7c155824d0d3a2b141ae82d505c6380c6ff81f91bf12b16014922f005a1a6c062819f0336108c6ff8df91bea381c70582310ba213fc5be47978f2e37f2369c01f0d3e01f4155824d02ca1a7436982d505c6076c4508ac5154e37f458b809f084a2b3406291f2962f1a7405e91f2959b01f4016869b084600a491782ab1c36062400f809b018e059c0cf8796958b1a7c5938b310be618ac5964aa78d3a085c56a85f9159922865548aaf0bf22a9a369c029245e00b400f869f00fa0aac12681cd0d3a1a6c19d835723f20d741af809f013603140bf819f033610940b3842306f20bd43698dff1bfa37dc7058df91bea381c12d807901b2116427f823111424832369c69f049a01543cb87f30ba21b4c56247f384c201e47518e5f1c7e3b8411880d908b24832369c69d0d3617445548acf162a2cc41498675059a1d94369876f064a13fc73482311d511e5e71a8e8b1c363a5c74980d904b601dc076800d88b213fc00642ab8d3a1fca0b2c69f0d3a0594155807d242e1e5c12687f3836a08b23cbd217055601f40b2869d0d361e5c3f9835706ba09fc062819f032e07747788e2d005a108c77284ff162e1adc58d47f39dda1a8434e8ec506be1fcc1ac4ec5a42e392490a82e31c220b0402a8ec5024a1c0c361871901b606a2762c0e701da48bc7164797a42e49547628e6f05561e5c0ff9250a4ab1a741b7924f85aa0d5a90bce6f05561e5c744921703d2494290bd217249d494e8d68274a49f39bc74481af00ae0aac03e879702ca1a749278eaf048a3a6c03c825d24a649541ae82c103a2)) (q (ReplayFast.packedGroup 6 0x1d9a5f1c98f140e041449c4bd3859e040c5e989590c821924710898f060e1a5634a8a3697a7190432a830d05751cde40187369353007402287c382fa058a167c7c3059e26a41a38a38975f02f45be48278d42156236ac6d50f651f0e34e89bc8edb1a741b78356859f1a744de82cf13511d9e7748a38859f49cc4ac86410caa0b3c15c82bd0ece1db4554836f1c2e38740fe8e2a8edb195432082bd12b21a6c34e8e231cb201fc078816323d6043c05e80671b3a080c768476786360c4c4e942cfa4e6256432086510d3e1a743b382cf06ae2ebc72c81c50b0e32fa3b3c95905f2263a359c8230f850b3e51c86750526256432086510d3e1ad416783250eda1dc441288170eb21d9c15682cd038a07ac0f286b30b0e3592359c6410c921a54768836f1d590b3e51c86b517ca19d414989590ca2192419287710eee205c3c18767104e0b3c1668123039a073c5e98be30d6617a42d14bd38d362f6432486530a6a14e49368bd2a4e71ae451c526d89de1352935c6f701711eb641187aca4d30a44157525b85220c92922c0e316f946361168e9098170d7c34e8c0b248a4632929c69d18be302e605833d068e333a605cc4d067e302a926c6bf1af149161a18bfaa44b1a7c315521b8d7635e2900c291055947e69328ec8a3eb3b2422b8ed2a30701fc90d4ee98d6a28da762c19706b93b0e35e8d7a8fe706543f94e5380fe1a6c34e80f102e6058a052c293068e0c92039c269014a05940068073250d377670d85d11c4901ce13480a5001a01cc0f682071d0d01ce13480a5001a01cc73c81f11d852e1e05e91f49517460c6c340a58d3a02941ac807304d20de2052c07304d203140cd860f0b3e2e1a039c269014a01cc4a08e531dd22a2c16a8ddd1d07011c3644a8b814a09a403989411ca63b1441691f11bc21a6c34e835706ba0d7c062819f0c1618445458dfb1ce249cc741805504aa1d5c22a9276951709a40ee801f0d922a2c6d781fb1cd93ba6350869d02ee3ba416a91f906ba0774060801f013602c44904ee98d4205dc7198e191bc605a44904ec58d3a49a2729c26900e61a740cb922f06ba007416a86c91bbb36446dfc1fb1c9931fe06f8c7e955303c49174a8b83fa08246c646c5817a030490040b181621b146da81691b711b160b7816b1bb102c66ee8e1302da36ea052c0a50d8a09a4364801d245e25040f280b08d931a7c03380bf0c5e182a058c69d12c61a6c4b7920f1c2e050449040a5814a1b148f88797016200749178de10d9122860cd9224816347c4058922f1bc21b143cb80a50d93228494286c89143364c0f789408d93095c02b81b3249a1134307860b0b1e18448d78b8a81631b143cb80a504ae073402b91f10d36008c01586c9017a03140cf860f0c16108c2c786110162065c04d8de1250a491434d8aa315524984205925a8163008c015869b018a108c12b81cd00ae05346f0928515462aa4930840b01611b2601580230d8a1e5c0528257039a015c8f8869b0d3a0d641af928515462aa443b920d089a102c307860b0846163c30880b1a4b63a4a052c25723e21a8434d869d02fe0294364835d06b20b0416b835f105a01fc8f58161003a03c40be9231250a494c05846c58d861b14545817f23d603c400e807f0d361a740b086a111412a2e0bf8a8b003a48944164a8b905a0b5c8fc8066914348c40be46c58d8a4a1455446c58d86059412b81cd00ae47c434d86c90ba24a14362482d9ca637d40c08df68d9305fc71a81810306386c3f98dfc8d8b2284557858f0bda346492d46c384d20594039805704b64a0406c86c91d8a20b403d80b90dde1b0c3a7879f01b201cc0b2825b001a1a7c34e86510c922a2c03380bd01be0d648d1862b0b4649b41af91f10d8a09ec94181e51b7d2a2e039800d02ca1a8400e8045008e48bc0be926b0d3e194432486290b4649b47138ee90b222a2a935c0d902ca187493583e308dd49ae010800d0ca2192403780bf0b460f6a416c6c902ca01cc02b825b0d3a1a6c68c882d251e01bc05e80df06b2372c935835f00ea3a72947c40123093b162298457105b1a6c68c8edc8d934a040b280730d923b140b2807325021b2406c882d1b2601e455381f11b5d20b634e8081045208b41178029035a4a14917924d00ee361a364c1ef105a1b244af85fd12b14a2e34d8d191d251b260f780d900ae096c05c86ef0de61b0c36486d90e5a01744af8959000e17e40e94aa780ae096c05c86f30d921cb437786c30e9e1a740d98b8b242249342c782c1154e0d5c598835f0be609ea940c07302ca1a6c94087971b1207bc44d805704b601ec22b80b90dde1bcc36186c90e9e1cb49458e35251b020434e8229045a08bc0d6924ca517015c12d869d0ba248445c58b31058217cc1ab835f04f54a26408872ca4d749ac72f52878ca219242d188a0a50b07940f78d8ca50708dc1198e4ea503015c12d869d2502019c05e80df06b2468c6dd8e4106be47c403a8e9d046638d2940c6a1003a0114023922f234636ec0bc8e311bba384c0b6823703ca290293fc71d24fb204436e527b8d3634646d140738d3a01cc934c19b05ae0d72596c6c30e32069a039c00d00e649cc6fd9269030638ca039c69d00e601dc03c8e191ce2065c5965273819249ca934c00d1bf601540b2927904b602e437786f30d861b2438c87071c66) (q (ReplayFast.packedGroup 6 0x18ba6ffd2c304b23a425c5c3f508dd2bde6f08e1b036617ea411c82304ca099c73d48239d12098c76947099a323b820eac1d5104d17ee91081d283ab07540ce8dfb0bf607dc70745fb83aa06746fd819f1c0a37dc32a864905e617ec6058e4d1c8e4abc6fa807704c6034c0bf80530e121cc43e886f70172102c9328e068e13098c34e81d1067a0d0c56a45fb83aa06746fd8e47255e37d403b819f1c0a098c6fb80d30caa1924179817f018a014c34d882303a6163c2fd860f1bfe384468c8e0708ae02e437786f1103e2084372873d0e1237f419085d1044517ee72392af1bea01dc6fb80d31c0a05fc029826906ea494c57b8e110bf62e2a723c0c10d3a06b40d9822d1bf9208e0ce81d51bee034c9578df500ee37ec0cf8e0504c605fc02987310fa21bdc05c869b1c1234642278e068e134abc0ce8df500ee37dc06980c10d3a08a494c822f1cda36da0eac1d51d0e1c244114e3b8d36115c44d4e29845e08a2553c0c50c1e182c2c78611154e075a411c82303aa38f25c5c26500a6035405c86ef0de6207c408874f0e5a09ec0e986110bd6163c9314af784ae0314307860b0b1e18440e98aa7a35a09ea411c1d51c82390c4118e87255e03147098e4715ee2a9c12b825d04ca38dc71a8e4923e209fc3054aa7a55e384c03b817f018a0304029869d25660b1c71d836f1c6e03545538e490c1e182c2c7861104f61d4c408872d03a62e2c7144aa79c6e11649468aa71c69208e0ea92af259e39044118e129c83067c71e48239d0e075472381d5259e390c1af8af71c79201e41188070c792bde74381d50d421a6c34f869d06ae0b049328e3f09fe4acc12b825d1c6e38d494c8dbb1c82111c2148af6a567014c0bf92b30e621f443859280a59f3a1c0ea8709a55e1c2470952ad8d3a2b2493cc33f157d1c26164826302fe014c94087090ffa1cbc72392b2a4a308bc10e4e4783ee391a743c1d51c65393634d869d255a0cf41a18c749bc71a6c34e8c0919760d1c62d41d590ea07526dfc703103e1c640d4477d8dba204438e81a8868b014c0f4803700b907563be834503a91df61a292af1d0e034c0bf80531c3239ec076928124f22f4c3838dc102ce05a44088de30efa1b147268e7104be1b061908348868b4abc74380d300a61a743608e191cf649e46e0834502ce05a46f186c51c9a39c41908dbf24a226c26dfd2af1c3239ec73883211cea0dd46df869d159539361178053253239d4726825903f600dc13a805d259b49f43a94345a4f237049578e191d0e034c0bf80c10d3a068c91c871f068a0c843fe8e710eaa08a494c822f1cea39340fd8274a4f34abc70c80771d0e034c0bf80c10d3a05ac0d192390e3e0c843fe8e710dd608a411780330111494603b817f018a4a647388e4d04be0c840d8923902d2378c362822f04fe0874305873d1d12208493c9296a47303b403b92389d0f1a741af8e8705820d5c92886c185923b348c686c1006e3962360d2af1c4603b403b80d302fe031406080530d421a6c02f86d9103e1b043818019024e0dec25a84231d9215741be8ec725970ff41ec518d81821a740d681b323193b3609192af03423b2c1f992cb09823b32965c3e3018a0fa476392c786fe0f62928c35f0d3a3a1c16083571cf60cf41a189c29d0f034c957817f00a6075470c92810e06207c36c8e4d006e01741018e869cdb00cc96341d5a55e39b470b80d3255e05fc062805303d206bc914925104ca1f44716873103a94b2606981ef04ae48a2736c05302fe4a0438487fd0e5e1c0c40f86d901a60314736922900ba099400380371cde07560ea858f0c1d4b1e0b580889cdb07a40fb8e6ca58b1ff438f81a4a587097c12a8e9e9de3031422b92bd1de14b062e88ee0a57f014c01c83ef00bd4af62cf860ea577099c74d52b981a6035c72052b786ca09ea95ac2ab1c9d3a667278ebb04063a62959c0c10d3a48440e88e299c5238d2914c05324a21f4439881d10026001c914525180a61b843859250a56348ac09251ff88b247fa904d20903ad4abe0cc8826a55b1a6c34e8c3b067e2fda923c0b9248e06a2955ce9f059237fa954c69d1d894a9e91e8712a54b302c62f47438fa21d0a951c2d70ed94a7694e8e2ca543108c72f529f833a131409a529d86423a6a3c4c8110f114a6e07788a0a53301f434e8245045135566aa80b8a52f1bc405c5189817211bc8c486eea52b3a2c1908e9ea49f1a7492742ab81020aaa949d27f03454a4616a8374a51f1ad46b5528780a6032c044805f250749f4374528181da0492936c32104393ba634e8e83832e0d626b2c079043932fe30387678d3e189a0b0c07f0d421a6c34e8285017a03840b091eb01e205f234ac2cf1aca1d9c34a476f90461dba5e9c05301a6060c0d18125247a1c7234ac6490c8228e435a8694937b0b3c4ac8cbf1c3a2f4c6c3820503de388470c82d51c460dd44de4bd3997e38745e98dd90d3e3a0c7138e2d0c56187451a4cbf97a6376492289591b0e3ba465f836f24d932fe77482cf0caa192465f876705d932fe4ac8cbf059e256416d926ca4ef1ea43c086eca4e714e451c4ee9859e2564774926d05aa32fa936ce21041638aa774ce23137b1a744de4ead8d6e333a5e9cbd31acb28e435c89d28da31b443d44cbf9c3207dc71549bd947226f419f89d297a70b3c5e987678622) (ReplayFast.packedGroup 6 0x7566e5824f029308cc743413f846201ca00bc0e10c5d0036379927d00c1002695c81d5018a1a6c0048d19257a333a004c13f255e07541558de102fe0314029869b0d3a00340cf819d158a4a740048d19002e052438888210de202e46f691f5064231d463992390bfa39220a4c147029203b41908e04802f03140ea819f158a4abc1558de102fe014c60582210171002694e800d033e04fc34d869d0826002468c91f5064231d463985fd1ba90026209929d018a0754006819f158a067409f92af055637840bf80bd00a61a6c05c86ef0de2207c41086d90e221cf43ca821d1a32005c076814b06423b2476684150012017a00bce051c0e005c20a4413a53a03140ea800d033e2b140ce82ab18163a62006c13f255e07541558de102fe0314029869d253a1cfc562819b02ca098471a8dfd14b600340a387130e22204441087070e36492a006c1d505561cfc94e80c5158a05941308e35033637f400692551d1e4a2c778813f255e37840bf80bd0182014c34d869d02ce37940b58dc300961b14727809d006e07fc212805d0db2207c38187932502104c16085f10bfe0d5c13f8d5c8e7f4a740ea800d1de204fc95782ab1bc205fc02980b90e7e49540cd8165255e07541558de102fe014c05c86f110421e5409f869b15be34646f5801501da10547034deb8d36346456f92af03aa0aac6f0817f00a602e437988110e0e1bc441087950dde207c36c813f1c0637dc71f8415024e12d46f54e038d36346495781d5055637840bf805301721bcc40887070de220843ca86ef103e1b6409f8e031bba12d46f584151d6e498c72f4deb818a014c1bd800907b20f8c02f4adfa55e07541558de102fe38d46fe8e8f24c6393a39fc6f50ffa1f3c37888210f2a1cf43888de102fe1a6c56f8149028e005439f83211da6346420a8ec88e7f1bd43fe87cf0e7d2b7e0bf80bd01821a6c0b3873f043a2b7c71e8d1902d205ac7648deb1b9217440258413084a027256fc69b0d3a0c8463a8c731a321ac4960421d9c923b4c9018321045e052c009821c8e7f3a4474b92511d351be637c80b8881b0c8434e840c8d8f382c27f8e06827f07540bf80c50d36209c0cf819d027e2b1439f8adf1a324af48fa83211bda48e43634ded9c22115c7034adf85564af46054ac5958a097c13092bd1da52b161558e91257a2b1239fc13f104e067495781d5055637840bf80c500a61a6c05c86f110421c4439e8d19257a088439f8145002603b41118e691c211cfe413813f04421bbc40f8719033e05fc19081a51c79088637988110e0e1bbc40f8719033e07541558e9115be38d209fc827033a088494e813f0d8f38ec724413f83aa0aac60580b7027e05040b392af1bc205fc062805302d205ac6ea845724ca381c6f68dcb0d8a397c11780370362087439f88110d8e1b74383801900be37741bd83e3096a0f626ead1fd089e3bb2605d28b08ae3a6a110c827033e0754155929d04422b149464221904e067494e814102ce4abc0ea82ab1bc205fc05e80c100a61a6c05c86ef0de21bcc40f882110221b6438c87110e7a1e543838e991a32302c7248e411c7e005c2e8841104421094043822f014236ea605c14102ce06740cf92af03aa0aac6f0817f00a605a40b58dd525020b040d491f9181617441b48ec898174abc0ea82ab1bc2014c1118c0b000e3b3402f51f986d23b4a6ead1f91ba93a6695781d5055637840bf8e351d3237f2778c0c50d364af48ff8ef10e1147f634d91fca53b075406292bca51b3a441308ed2a497068c9259280a4c707fc75d4e0380a6380c6fc803703fe0172928c6b10a7d379671a81691bc947e66fe8db71bf21b140d892509bbb014c0934d5986be0a12667c1d505564abc34ac6951bba38b220ac5d108292b7e95781d50556386c0bf8053033a37f4940923915a30cf40d14ac584be4aea44dc119016117d616081dc828749f43d1400d83aa03140a185f51d3e4af400645f583aa0aac0a18e8b255e387419080c50d361a7468c8ea3257a3abc206c5d10d5a320a00bc25f0642005400b814b081a088a0a1c0c502860d9e736860a8287050c0ea800d1c7a0d9c0ea82ab001a050c957869d1c92384c71a83750642317c2e885f486cf07540a1800d06ce38f22fac69b11350d2635c8d58828707540628e6d0c1600340a1834906ca3b4c30b8ed0869339b40ea80c50c1600341ba814315a20aac6ff92af0d3e1a742fa83491c5a3a6c1268e868bdf20445624349a55e07541558de102fe031406080530d3617bc90681fb0692077495a9253005a17449504349a55e07541558de102fe014c2f780b90dea1ff43bf86ef103e1c6434d82c106960d242f689bd196a05040d145f5a55e07541558de102fe014c76985ef24c648322f7c5ef0bea333a568c0c50c1609c41378ad115be3b4a568c26f04e21a74565826f04e2031430592af03aa0aac56f929c828707540628e6d0c1600341ba82ab255e1a6c34e91f915a2334c65b8c611996085c74d8e1b1d221ac40a18141068e3a5c0ce8bd31bf92b46155869d06ca09b45688e90a3f3075415580c51cda182c0068dff06ea4abc0bf805323f2378434e875719a6318466585fd253a3b4a8fcc3651da64a3422b91f8a51b0d9495781d5055637840bf805324c2498e0fd8e58a35b1bbc05c4e8786ca0c845a84e6d8d3e)))) (q (q (ReplayFast.packedGroup 6 0x36243cb928500ae0d9490646418c820314305821d1cd9190610e86411d260c840048da31d461a8434d83751c7e0d940ea80df008a1cc4034c69b0d3a316c63280091b461a84770853918b201a42ab41d59d263a8c34f869d03a929260048ed31b2d226e37a80b8829308741ba88231da61a8434f869d049e05e444d8321149229a427f8e4302923732534c69b0d3a316c5a98365046636ea524c69b0d3a38dc6e28ea902d613fc53a489b8d363a2c6e18e351d2e05ac1b284ff14f1208e004869b0d3a364c6cb8d8915160c8472646f7889e49c2320c21d0c821a8434d86f701be0114413873188ca1c462a8855d00d313b403446f78d421a6c32a8649104e1194262c5510aba13141798a6c8c831b140c58077001236446d38d931b2e015c06e844f01721bd43fe877f03160024350869b1b12209c1b284650aa21b042ae82c9098a361210ec69d1bda03040bf821d1c46389470c807b00ae098c32086951c5a4a6411484571c2e36e4117803d0dee35540668e128def10a471346419c32098c02b8e2500f605fc06280c10d3a183c7158e270b1e113c3209299045a385c6dc81ad03d61cc2320ce251c4e113c062860f0b1e38ac70c80091b0e05fc32080d10dee36e2320c26300ae2bdc0f58e16843b37b40bf8077043a39ec02b918d0c82208c0b291f50e2231ec72c8ed10b2207ac765873181a217ea388cded043a39ec764864102ca17446208649034239048fa8823231a015c0048d9d00ee05fc06280bd01821a84328869f23f202e437888210e7a087c1178709008a027c22085a306fe0ffc1ed47099d963b24350869f1b92111c0bc842902d62a0a320c21d1cf63b240048d9d1bda02f406086a10c82194434f869d1d963b443848213253208b463d8e590b0e111c00f842903d601ac57c83ff0af63b1a384c21d1d923b2c2278ded018a183c2c78ed11cf6463402b807702fe39a48fc85fb03d6396237bc045236508766f680c10caa194432486f7043a39f47728c4905e6381c16487090b463b8c2c8871118863b72384cee50ca2192434e832118022fec2fc85a317f1087634e8ded01821c24116802d0052007c114822f0d424a640bc82130caa192462482f30dee01dc0bf80c50c82194434f8653186e111c31385a30b0e0f6c20083ff0d2612ac3988c19043a48541648e811816320210ec6a102f20d1c44d821c8e631a7c3138eed1ba23bd42148d128e1337b432a864918920bcc37b8adf0ca2192434f869d14da189c2d18dc1064231ac32886490b461a7c31386a10d3a3a247088ef505922fe45f98bfd088216bc1ff8bf08def01dc6f6817f018a030432a86490c1e182c2c786110dee39f4771805704c61c241798e0701da0b2438881b325620762388c69d1d26397c11481eb04fe4ab456047099dba05fc062819d23fa1c2405c86ef103e1e7c23783e307ce0fc476a8edf06fe13241ec46f79bda031430580bd0182002435086550c921a7c34e8c4905e61bdc94c8229045a111c13f801f02f21c4439880671b211cc61648df71c1e36dc6fc921502d607ac19e8a488e23378c5f9814114d11bde32a864918920bcc6f6807702fe02f406080090d421a7c7348a6d1b820c8437b8dfb1b223a04719805501da011422780db01721bc44108711028a059c901809c8def02f400486f70592086c6c246f78366015c062860f0b1e05fc350869b0d3e1a745f98bfb17ee0764220840b0e6201343e886f701723bc41ff918a9b8302f4004821b1b2529b6350869f0d3a111c0bc8a6d06422fcc90a82c91d0238cc9048dc0a42b1a746fb8e09241236da536ce951c6a39c46e18dfd085205ac1648a6ca41305ac2148a7297e71a6c34e8bfb17ee10245f94c499bda31060ce8826958b0c845624adf8012364c1908ade9833306462485f90bd6314261bc0091b62115c6c880572411306634d8c371882102460c4a6b8d763572534c69d14de29a419f8a6aa423007c0335209801236446d38d8d1afe098c01e842901a235566aa808c95bf002434e8d911b0a2b7c6d8520388820ffc0354c6b8ba231aa8fecedd01b638fa8fccecb01b638f2778c0091b12036c6d34c438c2a310a038c04900e13b4e02292309cd339a412f825d1cf539a67348e908dff1ff437f4ecd9dd24aa41b782ee8bdf014c2f780b89d6f187423545ef80a617ba74cc36503453a1e7438e109d1f3a8c74585d11d5d37fe9618dff1d1517be0ee86f3058217ba743c5d11bf939a61318e709c9b0d9462d4de39c9a378a727c3651bc538ee22683669c0b118c3054e0388c60d9a634c82318d2485a6f6c73f104d37ae90480b89bcb0974908479590421e526f0c081018d108604184208e131a6c228844f0e11375602980b90dde207c36c8061000e17ea667c281018d320673892991b8131ee6e492991d2131e642b86b510a531d605c9215024d31ce276855c98db1a6c211c083084531ae6358c830be63202635c69d18f231ea634c25b04ca39d2605c6a10d3e021421484470d3a31ac63685f918d12b7e1648ac58ba22fea54ac3e908d12a3e1b28c5e8efb1df40314a5b88ca3bb2004c82700121cfe350869b08c217c62f885508e070b2491446c584b2098c73a45ff88ca0d9a2f8c4c10ab9105605f828a82cb059476944138c4e0a2a110c0330119087654a8a910bd62a3a006c00d0171) (ReplayFast.packedGroup 6 0x68a0a4c0b900d21a741b78359033e02f406092a3105a01ec0a4821da53247c4262822f003e019c0048d871b122a2c6c68d7f01da00f40b580cd0112051c37281d5903e1c3a0a4c69d00d20dbc1ac80bd254620b40608149050a086c0b0c69f04a105260048d911b2609742e881491b6102e6034869d06de0d640cf80c5254620b40ea869b1bf637d46fb8e471c161b1c22a81610172068e1a48cb482c301a4951869d06de0d640cf8df50d8e37dc350869b253205e46db816b14f21ae454440b980f637f4743825d0c1e38242c780db24420762034c06900120da40348009059e058410e82ab1bfe0dd4034822900f61fcc0048d970f2e36146c48055031e0d942068d8301d202e40cc8dab08aa491a05cc0090fe6361402a807b0d3649040b381a30e3a1c7c40887fd0e0e1bd409380b9096a113422a85511b5510360048d931b2e1a7c72980f11afe093c8f5823303322d7c3578daa843b01a4004821d06d308a46ce436781b201ec91a86f6859f08a46d1421d80d21fcc32a864905e605841ba821d045308a41b486a100ce48c405e8366845303c45d791ea843b1fcc0048d911b2e36146c482c906ca4a14560416581d204920b0c069001210340b28069027a058416781dd003e00a48f580bd00ce059415580091b46364c11485d11b610586034821d02c117f601583c682c3059403480091b4608a46d880090556364c2e8845704be1fcc6c280551b12061403d8ef101721bc4410873d0bfa0584117821f036236322fec6f50ffa1dfc12f80091b120614160835f06961ac46d581990e7d131634e822c82cb01a40b28009081b08746ce440b8d7e06a21b4c04700fe1a8434d869d13510d9e0be924082cb01a43f986550c920bcc0b2821d81c601fc350869b0d3a019c10d801d008e1f0a0eac05500ae37ea0b2c13d059e1fcc03f80090d361a746c88da31b12361402b826300f6061416481491b62115c2e88d9323064a64116822f1b1a35fc01480cd007a35548f58409033230ec3588daa829301ec02b80090d3a369c778844f01721bcc408872d029207640d681b3045a364a0a4c58f0163118c307406980d2052415582290d2901a60348ec902920aac748821d1c0605942e88e3d00123674769870880d308741ba81490556002434f869d0162368c7518e3f1d2607541b28321008a037c6328c5f00d217fc5248ee48163052410e837506ce0aac1b4840b064202c441380670d421a6c05e80bf0aa21574276806c88171a7c3158e8b1d3638d474a83650c3a1ab466940b18d421a6c34f869d008e011490780490162112453a8a77081229ca1b4c21d1c050d9e15580091b2e208c2ff8730843b0da40a48367001208746ce436986d200246d1814906ce08721b4c14906ce0da410ec69f0c4e08721b4c2ab001236c42068d9286cf0524114c4632579087607182ab0d3e0a2410d82508293052470c80571c4a01ec10e8e230d8a38744de869d06ea384c0c2836501b2209c1b386951c5a020422b80b90dde207c3a78229241a4adc11785eb045606b42fd436781b2388c1b28e1900ae26f432a864906ce102c727822905820bcc5538a5886cf01ec1b483671c4d0da606c818500ae02e4377881f0e9e08a495b43678c4238aa114c1f11c5505260a4821d06ea38f470181651d3e1944324869f0c52168c768861706da488a0a4c367043a1b140c580770caa192434e8375098a03040a48e7d1d463b9471f805706ca03645368ee1033a0bcc703925305922fbc60783210bfa17b47498e290ead052626280c1043a0dd41b386550c921a740a4819d05e6190411483691c6638dc7248df71c620b240f292ad15bd0da611786550c920bcc6f186c5031601dc1b4836501b2494c20586c10e2237ec02a861b0ead1c4692980570eae48342f681e5181e0b246fc46c19d1239bc02b81e524190da632a864905e639d475792ab06d22b7a320c6550c920bcc1ba86c50d3a19043608e331c6a39246fb82c915891b066f1818b00ee0d9406c925308163a1c02a80b90dea1ff43bf86c10ba22bdc73846c183163a2474d82c90d81190634e8e8f252a4a920a4c21d06ce05245418eaf0c823aa2262c21d06ea0d9c362818b00ee0024350869b098a368c73e8ea31dca38fc02b836501b2296c5368ee1165a011406f8711089a2a3a596cea31c7e036403b86a11b9605e40b58a8114fa17f49244a6d9c7e3b940c580770d361a748ff86b1017232ec63286ef02822cb252dcea31c7e0d9477283750d3e1a74749832118be3194524c5ed0c563182262c21d06ce13145248a8314da296c0048ed31b112bde1648adf8d5a303a52dc6c500121a8434d8a5b1b22011406f84610e21296e06c8365031601dc52d8457151f015c040869d045208bc74e920d03ca398a52dc365031601dc00486a10d3636c402280df0e22015c040869d14b608a4117920703ca39ba541c21d06ea0d9c5368ed300121a6c6d88d89151636ac1b286b1197529265248a6d81021a7c34e82530451190634d84ff0d622892262c21d06ea0d9c32081490e62131403e80df14d3118406344c58d42052434d86550c921184262473180121a746d88d931b1217441908a8e8c833a2c2068eae86cf08743208731018a0d9a398c69f01021a741148253045e1b140c58077001238ec4138465018e037c6cb80091b22)) (q (ReplayFast.packedGroup 6 0x148c23e84ac9c870a5c19b4e418f5a1f642be8637092938fe23e84b09c7b1a1c17644af88f612ba71dc3b1096538de23d84ac9c6b1fc43a24e33876e162a718d1d924d138b62f685d69c57149c714c1570a31389e2b6802e9c4701dc03d8e0308ee38763e287af092d38662b6856b005d385e23e85169c27044c15e4171820a05c2708c74d0481383e13f83749c171e6c3e34e0984fe18aa6eec291064d374603d80791c0d05266ee81491ba24422703c5630bb1380e23b85069bff0cb47624dfd80f6115c3c94dfb86fe4b2a6fcc04d013937de21084230702464a6fac03b00aa03346fa81650da61b926fac16f011137b601c80d504120fbc0304deb8a5a05f26f2c5210a56057c00e809c9bc7011404e4ddd829241b26e8c2c9058e450a6e6c54d0906145a6e4c19501ee05726e2c5e508911df6288877c9b8302fc3054dbb81fa0a5c0ae45ff86ca06142ff4db9831e0b240924db7890614842a185169b63034401f842d011909de11881b104ed36be01580f301ea0f846d5c5990b3a19726d4c4fd0aa1369e29886a89b470e2c1c4865c9b4314ac2204d9d8e52074a10dc2c9043648ac0e84d9b87060f026cbc11d1b2714c40bc4d918f8a14026c6c1af068a1ca40e84d89852a0ae26c3c40100d5361623083e09b0711443c94d7f804604ca6aac19b018d344e01983e9085a017c65ad2830115320637187a908dd31ee0ce813298d719041a24c6186de0d5262fc01b00cd31266248358950709740d9807900ae3afc93592890e862a0a62dc5610b05316627e814a98930d6c14e83369887177c1284c41833e467261bc119024203cc15c4c1989d211ec3b44c0f8c820172605c38307892ff6019816b0bfd2fee16387c297f31bf43744bf7a456075a5f9c16b0349208e23083d886170c2c4114bef85220c8a5a9c42d01152cb605e835895ef0dfc1e04adf805a0f0a562c65f0d512a9e12b85910c2e46bc0e94a958926041a547c127254e051a545c16903492a261bf83e09507074411182c1063e0d5253cc31f06b929de2c783e094eb14bc3544a738e52208a536d27d00c1296e231837f07b51dae365875886171cbc3b5830a94b3118c063427784aa09dc10f4a4981124b1437549a986fe0f0a1c2c37f07890db61b685fe87070e141c1865c90eb06343c9482d80ba489c3e142f1826a1a1c17542e985d2193c178440d80a61032412c0751aa917ee02b85fa9043015c6f5481f83063aea40bc07924d9204606b8a94901f1144237480d84b24ada404c075250d200e32f91a082cb060c0b24801830637723ffc1832591088603a82208ffb002454546998cbe1a62030c05300c10176029805c80bf014c02f406380a6018a0a2c0770289074602b81d0811b01d4046421f80f2087a0a3c077028d052e03b814a811301d4044441180f610420ecc05703b1074e02b81d283af015c0eb412d80aa04b2093c055024d04a602a812882570154095412580aa0492207c07b081d022e03a808a844701e411142ab8cbe0aaa3f6c81710111f6e40b87da8fab20443f647bb90221eea37ec8110df91e4e40f91ac8f07207c3c947778f061dda3b1c7830ec51d363c1874c8e731e0c39c47c98faa1f223d9c7d50f651e763ea879c8e2f1f5438b47f790061fda3f3c8030fcd1e6e401879a8f23200c3c847dd90061f72365c8250d951fc641287f08fc720943f147818f0220023e9c7810fa51efe3c087be8f531e043d4478d8f021e323e8c7d10ffd1fbe3e887ee8e4f1f4439347cf8ffa1f3a3dec7fd0f791dae3fe876a8e3f1ff438f478790421e1a392c8210e4918f6407863c9017203431e4805901618f2365c8050c79006636580188bff034c02985fe904f014c0c080d503de00d40b485fe9047015c6f247c381da0154921477f810246fa20ec0830839028e03e80a2813f01f404f45878cc2161a15ec6650579107e041841e845b020411642278102089a115c08104550cce34e8332895b198c25645198d36146228dc69b0a35147634d851c8a2f1a6c28b409d80fa027204dc07d0135028603e80a08b1b19842c645898cc216222c5c6610b1512ce33184b2895f198c25744ab8cc612aa258c66309610aee33282ba857f199415f42b98cca0ae234bc65f0d2d0ce634e8338866b1a7419a43318d3a0cc23bec07f22ed057e03f815e82bb01fc0ae416380fe058a28fc69b0a3d02e620380b8898b02042624757801249ea3a4c67d239d1cfe33291a88e7b0e1c8d24731801236c2396c0091b551c460048da88e1f00246d347098012368a383c0091b411bde0048d9a8deb00246cb46f38012364a378c0091b211bbe0048d8c8dbb00246c446c780123612362c0091b051b060048d7e8d5f00246c3469580123672349c0091b5d190636e88110e3a06922ffd29300b910361f9877c86d31d7c1a4c8030e910b3e2f2824c855713c433f8692845308a40b581691f3108a67df816d203108762f284408437062c02b82c92501058616392288293052482f82c521f9052616482c320cd02e603486550c9202e43f98ecc817302e4034869d10ea0d7205cc0690c92195405c82ef033637b205cc2c100d201ec34e836f25460d6441680c1017a067c05c821d0d3a01a41b78359017a052410d869d00d20dbc1ac80bd02c20a120a4c2c1029201a434e836f06b2067c004869b1516) (q (ReplayFast.packedGroup 6 0x5ac7834ef99df23bec0b68f1a9df305bc0b48ef8a5cf071c2c24bf981162fe408352e58bb6162a971c5610af94b8613f8378a5bf149490a52dd8d020c448ea52db8bc61aa23b5c76b05593d760f281e91eb904b60ec922b02593d7e0f28f5ea15b149c0ab8176a14b42941f790ac9e5707c479552d983de07a486452d78bc6163296ac067003e0772969c2570bf54b4632b865b037d4b3e0ca84c902694b2e293817ca59306bc13281d2a58b047408b853109554b0e2348a6d94da1e8a951c045254548660249218a583118c1ed52bd817e183a95dc43725730e0420e45118a2247a295bc81b03b94ad627f814aa5670624076812ca56301540c8926aa55f0e3c32e52ad81760e04027802ea557144c8d852a784ba0762952c1730241373629284191b992a3e0c480ed02d22a3a951c0df00d54a6694c865ca54313b42aa529d82f237ac07891e8a533117c1c7841ea52b1fdc3e352938fe21d62946c13505e54a2e20385d28aef1d643b186cb103a15dc3475287931624d4942c10514054a0e0ef8025018d4a0634e86a8a4f711ec938c6870cb949b6023806ca4c70e5c24e87b10f6a1f743b185830c720ac2925c3972463158c2be46338c6618d4925520d8a5a1562893c3950b7e15f2876c6a7217b05e40bb804b013d42be2b4858aa1331e743ef508f8536043415e50898bd6159c2e95085874a0ed401745fd803a17f2837c04d014541a687390fd0ba2441a831c5630afe394e72987e0a02b01f404090038bc609426cecd9d00c13fee83790690586418a7e3c1c30b0913c6278920c97fb06045fe4fad8cfa47527a6c4ef24193d2e41880c106ba0dca78ac52b1e293ce61cc8f259016246e3d98494916b1ecc405485f8bb61aa2418c83110a6217c48d86b511693c562ee909892371aec46c86b512353bf627984aa9aff15fc62fc7dd0ebd236603e808104fe48c2465c28f055d217e418885310be1ad446c48878a52139c71b4873a01e05ac7c5485f9afe01f4040807f21d621cc465885f10b23ee489388330a5e221c4428141010e3eaa42fc85f004a077404090af18be42f40f890c498bf01fc0409085004a07741b78fc690bf00940ee80811f5a317c42f8f39040643b242fc07d010207a47a58f151dfa0dbc7a68f25059205ac42f4c5f8176317a7d6c08100fe42240f5908e919721cc6bf90eb004a077410b926306de232a7d2cfa51f520b247d648cb919621bc80a8ffb0a52449a7fdc07d00fe3fec80152638182400280ac52120293d2e0f481e51e953f7e11a82311fbd4166134833b06e93f1e82c8fc710bd494e7e4823321954266041807d088d404e0e189158ac615fa439c83110a643ac92988731f72085c48a500186ba0dd248ac0c106ba24548014fb9810240047dc816b02da404a7dcd00100fa02047c781691f713f1e03e80811f8e05ac84c52558182020c1ae8068a4a7449c41980c3018215742ac84e70aa1224635d8890a02b405443748318626365c4185059a17e416416490aea4a316f42bf52418ac6085c2ea485789d620fe33f91ce9067020c03f8523248120c64198830905f20ac4178105107d20ce41588330046006c189811701820d7442b83472005449e011801b0231419610b840920ca449a875c52d24a1419683282c921d5494603e807f02f1492e24b9249855e490e3b187b49b2f01f4011801b00fe365c0ba524188fa147291ac6a702f13fee91a82c91ff6414c0b78fa49aff03046bf52398a6a140a91ac07d00fe41e47ff816f1f5148c62ef824ea447085c19385d50fee1dca910c7dd0af941ee0e18e8ea00301f4040807f1f5641ec0b79000922b232c1a38914a41302ec144501582822402801c07d00fe3eee8019209202a05b47dd52178ede1d92439c6b510e5400e801907ca42b199435442218066017c9418220a41f1b5424b520d8cfe1a5a801d00302de3eb2904c16902d63e527e0c16d1f81481e0da81dea407489c09251ff809a027a57acb0315ea0e5457451fd837606f432e51f98cba06f419b51f580f2095493551bf81da31d28d7c07b08aa1e4a8d6c1e9035e07228d4c2e10265469602591a181c2091404f518d832e0cb40ae518b88c60f7a102c2051ebe07cc87b4205840e07b41028f46a2ef1ad435d8d72a2871aec35a8cfca0db334c83686b70d723342836cd7d0d7e3352669c6bb0d6a1af46695067890a133c1c5865c9c53120c714505f8ac6160a80ccde1018e01fc19b4fbf8852109c7cb4ef58f5e1fd2776c67f1dcb13bc8e742778ba209da771c0330852022a770c59f03c13b7e06b844f18e92a560208a949dbb0cac1ab4ed581d203b47c34ed181fa47a263ac05518e93b362b78ecb8d0a1972764c0bf1d8f077c00f806a9d77187413d4eaf832a03dc09d4ea989823a8e23083de9cdb116c7364355832e0cb41aa4e9f865a08aa74ec681061e1a5a74dc4e709da0f0274bc24901c2027a74ac34d053a0cc2748c533013205f2747c5610afd3a2e3f187d69d1314a43544e878a5212aa740c68123a939f62418518824303c40ae411b8242007408d4e7b88fa1da273ac545083d39c623e84aa9cdf13d47234e6d870e0f6a734c7db0fe9398e34d86a89cbf176c31743c98ada161a1dfc3bf00420f2272cc04d086e0e041e04e538ec60ab2727c6590b1539362a185569c931f1c3cd84329c8f) (ReplayFast.packedGroup 6 0x433435b86b51aed433690d8d7aa1831ad435d8beaa10f421c35b86bb17d942d617d83071289428697f849ca13b16ec9254ca38d6a328a846c1b50459421e5f586b517d140ce05e822d005205727fbc0f1023d3f864c98fdf8d6a26527eac6b51765303e0698c0e9eb7035c9614f4f8a5a4a72524c0cd1491103606b840c9e83035c9984f318d4609420b0c1f302c13c267ef92529d77037475d4efd81a60692714c4510a81086e131821a9b5f118c6d74aa783e22a9a6f2c07d2665344e01e930296a707cc96c4b17831a4ad252ec66324f5243e01b91ac921303445a949078a5a3792481c5dd0c5d23ee0688d12902f097c40b480f81b6203a406c0d910192026019880891f314a477e48778a4e21da2ebc5230bad23d60db933e91e3113c52e48ed83324c4a474c03b260d23862998f08918703dc96748b7833e0d6a459c5271c51059602a8164915b038458b48a980ee1a6c03d9256913f1a6c34e8163005648fc0628423032e01a2444c297066103fe0cc80fe8efb06643be48838d3a4952218c431111121f6210841f08fa21ee1c084b090ef055c28d436d86da212e35385588e9701dc03c8ddc8bff1a9c30c4431817e089c016841e86db212c43d84311106227c2ff807b00f201d47ec85db10fa14d43a5842521820db474b912d008a3d3c10188ac86db01e403d90c100ea3f642ed887d0a6a1d2c212911f06da037c7a781fb11590db603a807900f63f6400180ab0142027c0b3804521423d3c0fd836c8bff227c43d84311106176c43e85350e9601ec03a8a4f1152089c8f1801f0bfe03847fb8fd51f9a07ac45645ff8bb601ec03a85ff1faa22cc7e645ff8bb621f4212807700f6037c051887702e60cb42ff48a990f621f421885350e96227c454807700ea01ec7d8819908c23782459cfe103ca22b2454c87d084a222604f801f044d21de8469087115222b22ffc16700f601d403c85ff1152222443b88c3115b22240e38876915322a479881ef219922a60f281e91eb517fe85a9109206643cc84e8f4103f617fa44fc87b10fa109422e8387083d220e43e85350e96109435385e700f601e44418917113e1e643f885d90abe159c424867d239e1624452c461098237ea44fc883122e01ec03a84330aba13d447d839309f223a2441c6b512311d2e353807700f601d42f185df121237443fc879d0f9210cc282839107320e5448188fb11d211f477e443190f610c435b89128c37071c120461989e615522ebc157265510c643e843100f601e42eb8dd11c5a22cc2f1890c8baf21f421887f50fb61adc45985e3121a158c45e8894886301ec03a80790862175c3fd87f90e9a1e7445b823e886301d403c84310c3608fa218c07b00ea1d2c3ce8619086121f603d807910fa178c2ed85e111e223d444f88831c5a23e2441c07500f21fec3a6823f04de220a43ec87d00ea01e447685e50bba22944848907115208fc1378888915301ec03c87450fe238b4486487d80ea01e443e88a911c2177448788ad1c2337440e38e110ff52386454807500f2227c0e388f11187090471a8dd09153177c2f288f490fb21f445485e511e237442b187f50fb622f4441487d80ea01e40e382410e8e1d143ae87f11ba221f431c8561055a212435d82f51f5a244243ec07900ea071c12087450fe237443a387db0eba22f42bf85a50b722124488867d23aa0bd4156828f0d7e238496e887c915322a46e885630fea1f6c45e8876917f0a7417548bd838a494243dc87b2682230a45bc6230861225e27484aa90f722fc2ed88bd1ba21fe43ce807b00ea177445b84330bbe225c03c87fb0e9a21ec2bd824090f7177c44b85db117a22fc6e887f50fb6158c2bf81c310f54d0635b88c6a0f71fec3a6823e8e6b16ac83d420f8b56070c1078e8f0fb21cd299fc2d303c14a9e913805e8bff00d42ff508383664a9a7e0c39920bd3ece7d98fc121054cf629484ac8b8b16ec2e2533b8d0e1a141ee533981c60a2a99bc68709a20bba99ac5c519ea171c57645c58b9217145914ae787320e5c5734d319a620e6468d45118996479a07fc0ff0a214cce06f919ca6630fcc237532fa45604aa6f1c0df1bc546560239194a65b1484995c47d0a314ca60cc8120a64f19741c18a658ae200ba52ec37d084e103a52bc33706b9293e0da8226873b010c1f3857b0739290e5218a4f14ae071452e4a4f8382070c5324a439482293c0e38a42a64b0a142ef828aa64714b497a53218c42462298fc04d01354c76037806d017e4c6e01083d8a63314cc0be53178a5e12c298ac47709294c4e289815e9acb35943a191f4a6230b041aa4fd580ea01ec7ea4a8f89fe2a3a7d9c16f02d23eca987ce4707814c360c792eaa61714b435453098a4a111a21fc43d087e1aa2983c16f019a022a5fcc03b019a2fe2982c65709614c0e11b808ca603176c85746d18da211b297fc7b50ec60ad297ec0d503de095c3c98c750db2001402e52fb836617ea97cc2b525ef317c2c2525d84ba49726c6c1e91b191d463928750a5eb177c35452f3830606a209fc13f0de53dde05c87089e073ddc2158f02a5e319842f091808dab1b5434752ef8ad2161a7afcf5f1e8d4bb63329180a5d7098c38152e98eb60ad28dfc52f1c6d2fe60b78bf89e371b4c0924f098bca02642254f07831246fa77dc1c524013be677c8f091dee))))) (q (q (q (ReplayFast.packedGroup 6 0x51469e8815728a24eba9fec54f27f9516e82f84090fae1f04282545989d238daa2bca4f05e5515657e94491669514e2e08ae48fdb0a3c33a87eca8a3055c0168333069e149c45984830a9a147406391bd083d513e17c8b36a89b177422553b1852e4f749d853e587324d7c7e053b19d2a0d341868a4f27621a1c9f2544ba4ee11a29bdc3991f824c0c98a5319892e1254081857b26f64c6277ac297066e0af410981031de94d269a4942e9acb09546b24577851e0bec3658f250aee204c156857b0d1d1dae14782fb0ed551262ee9394a88f0c6c39f5419a832417aa21c28f16d2510c6865387838e4e1aa0dcc5f20bd364629c8d90994f4c0c82f491b992a329ca0d839908ea246c7e048b5916a126aa22c89b0f9e14f29d8c29d276222fa6c8d43d1b214f7601493dca88711e433d81c70ed5510636587d7122950fe1cb8f2495470714551543d851e19ec3f6543b827a05da9c3d387168550e62999430a86f071c1ca905ea86b0e5c68354338d020c3c8ea4ef59dea50ba9ebc3910b050bde9eb82f706062512a18c5dd158950be2b185d4a3f31a748fc93aea85b0904a15c74d0fc14f1e2938157052e4f449fe93c70a3650a621d8178a84f070c4a1542598be2452a11c1c720c5083e0e7820e95d316ec2de8ae8a843159c33c85eb283f073c2ca5295a52a174a217c409085d50760e3937ea4a713ac3a44e0788120e6498a92530f6204f43fb8e07066d506e5ab81c315b1123634e93af066e00a424654198f821f5a246c02d091a47f2a0bd3030b0950561cc939ca80b007c0149404a8270a5ca08c3130571503e0bb8179281b012c08e477f8d3a1dfa242c4850cb9502e29c87c10a05502608782bca80f107c0109405823a05da583cc2d16ee2c1c9cbc28f272d500e35b8b74a72f07049cb540185aa0cc29ffd3fd017a43b29fec35b06654fee1da8588a7f3117420f53f7872646ea9fac5690b114fce2ed92eea7e3176c2c653ef8f361ec29f6c47722f14fae00f802d07813b2e33085691d954fa6181895c952f2a5c4be898105fe264a9f3c0c1278d4f4e4f686b513d54f4603f8025275d2a5e9e893d3152d311e334866f0cd6311a9f2d369069a053c09a82e8a7c7159c2f585d4a7c30dd4070828897672ecc1848abca7bf0ccc19a808127b54f760a993aea7b70a8c152802ea7b301fc03e817a9dbf01ec76f41bf8ada06fa969c1ef25a54f5e4cc82f912914f5605f8288a7a70c1417b89ac952f2a5c60653d185f60c144cc53cf862a1a5a3bfc3310efe19729e6c107243a069242fc66110bd4cce239863b266612c2946c34d053a4a329e5c5a32793118c1ec53c7833e472a9e2c6610bc24e529e1c681053a0cc41998a4f029e054c94653c18d3a00bc1519326a6f33a541a69378a77f0e048c353bd8096026a9ddc5df25014ee662f8e8ea7531a749d453b78a5215629dac02b0042045a9d9c6850ae219729d8ca4f06614ebe1138336a75b0bec1838ac2a757198c2ee852f25012a8e0e38aa2a7530a7452e517fa2fe1a3a9d3c6830cb94e962ed8626a6c7176c9b19186a74707045814e098bbe38229d0c5e904d218aa9cfc7dd0e694e7648d9230a7370e5c925891b92361f7a9c4c52d02be0cda9b6c39927112a7e0e381c5153d212e425936ca733193c8ea4cdb87320e5c66d539785f20ab29cac69d23014e4e6b686b9198539061cc8e40a72302fc142536da60e4db49b58420a71f14ac2aa538d86921fdc12185d304d24e2e2f4862c9c0f084c7035249a49212729c4c10526c2417a9afd35f0fbd4e1e0e28aaea70b0a7474a834d0d020c4452782eaa707170c86f53818b56073c85c4e278ace17e42c943bb8b1a161c1dd8e26a6ff0a3c156537d8d0a0bba9bdc08504854d9e0499366a6f3293c45f537786062cda9bac28f05ee071c1565099886642642c1537389f2473a9b8c75d055a4dbe17a91d49ca70bec7298fc0a55f0e34957536d8a4215629b5c45f0c4d4da614e834d06654d9e08e817aa6cb11cc24b5363871e0e042c54a8198be0aca53fca7f0d7a2a029b0c7df0fc21d8c3d982b30c76126a9afc7b309392a5e17c8ae294ff2a5c35c8a7ea6bb326480fc6b91a414036806901f02d63e8a9adc1c51d1d4d661cc91b8a6af1a7414e8ecca6ab0e1c22d841ea1e7055c879535388be183a9a8c13d0a094d3e14e83530661388e0828e22a59f02fc967534d8b9616cc58e487b810600bc08b887aa69703141ad53498fea1f6c918534781e2045a65cd3470d721ad465c534799761af46af4ec38eea0c9a69ccec30d6e1ad469c4ec39a761aec69e4ca39d861ae46514ec3994a1af469e4ccd999a1ae47615345a68a3f5635e8fd4a68b2fb435c8bb0a68700a41165341818a4b3a99fc02b00420472999c103055d4cc6242802ea65714ac56253078a561562981c7b30fbd4b660a08e02a59f08b40168422a587065407b815ea56b20543ad87ad055e18ec24b527b88be182a77acef5092d495e082893ea337466c32e5255890e1972929c4771c0649468e9849495031ad4540524d820a24a290dc63f0d51476613f862ea35b09f4129512d9bba47649004ca1a25a329435b8ca0a25b1ae435f8d3a97972f3c35b8bca9cc71494731511f872e46ea756c6450d51332e66586b92499332e7568ccaa2131dc414987eca1e714643228e62a19b) (ReplayFast.packedGroup 6 0x2f145cd8bc7167a51dc35c8b90978f11dc0e38b5b072e51dc67e86b919192f1627c93ce97732ee4a3a8bc519762cf25e2c1c7178a0e5c82f87e10ec6268c9ba89cc978b33bc35c8c8a977351d45cb4bb78a5a1a74562865b174b055ca14851c973711dc2b18ba517aa2ee45cd867b287d2e9635f947317492e5e2b18bd117b62e5c5db84750cf6487c84e4b7788f21b2a459c5eb0b25130e32394491941068e0d18eed146e22cc0d184c31dda2f145e38e0716ce33741cb8b7716b52f1e0d18eed0a9a288a5e2cb5503452efe2f386a896ef070c57d48b383463bb4505454d8a8622ca261c1a31dda28dc5df854d0ac6130c5e347ed96ee11dc5da839728e62d6c5c781c717d1130ea2893dd0a5a48342ae8535098613b494f940f178a04f451184770a061f143d79315072e33fc60987ed17752f1ea2893d1241a15249f38d390bba4714879862b06ea024c6204bc59d2a0d34a2b4bbf8a9a1994a2494511a722ddc332944908ee14b4906855d0a6a12f426184ed23f204f428187c50f5e4c541cb8bb599fe1adc67d4b77a4a2357a2a6cccd0a9a2d745b6c6b9172515362a68ca320da177434e92ed19724d140e38b5516b60e5c5b5ccff0d72323a5adcca726292d562968c72967b2d5c5ad8b5508ee51ca57fcff321b91236a018b70834712340d18b3d15fe28dc4fd8e0707322dfc6a18475092a1ec43ee8c111f812bfe59e848d034614b434e8157275e0cdc0bc801f0862147423986450d5250142f38aff146d2d1e0e193e4967b12340d18a0a960314b40ab9405275d2bfe29681571dea17a40bc91a10c59246e0e18b36834714b434e8ac50bce068c9c2891b027a055c64e946f077e2adc55a847715fe336c51c93150f561f04281853914292bfe296946f0ac6381c57f89f108ee14e4a364aff8c22197c5e18c2128aa0be4a214ab5940e2ad457f8d0116d62f146118c9f19bd2ad623c8b6d0a7211e458085030f8a1f6c5a3905f167a070c55a4b6d96ea33945e78c2b160a170c33d8cc8960311e458085390a061f145a38bbf072a2ed2580cce5072a341a55bcb0119ae2adc58a8bd919d22c1e0e29382956f2adc5bb8d0917a2071c7e08c5f160d2ade66b8475092a4e743d887dd20be2a8c5db85c3156d2c066818d2916da2f1c6128b0119c2327e0e3828f05f2519a64ed4110345324e1ca945a923714b49d794132809068e48d8d7902ae04f4a3a81a3140e336c98a87ab0f82324c6a686b91951324e23c92730a052c6e3409372923735e40ab813d1636246ca3a8c9f193a381c35c8c92993b1ae464e4c9f8a7211e464f8e0728d9327e35c89c89237327c35c891a993f1ae464f4b1b9af2055c58d8d111a4e381c6864d119af2055c09e852d0d3a2b142f384791a2245a670389fc9a23158c5ba8d07286e10248bc87c50f8e1f6c82f839519ca4e3427c842d1a3245a258dcd111a8a2e04696839908ea12543d887dd1f82070c58d4d798a5a1a7456293af27fe501418782b8891b4f44296848d1af221dca1585dd0ab24f9c2a8845d088e50c62ee919f8a5a15649f38093233d4f9e0a793e6a85728fca05c6b71475494635b8d5a9af34f44296869d147e41b42ee944925da35e4879809319724d1435c8b5d195a14e492881c727a20ccc733819f233d090ea1582429af317746bc53c38ce619d46185251829e467c2ac50f38bba4664425845d1bed35e6296815721e60cdc8de85450a8e3782655c67d26e5123634e852d28624f749e18cab28de2c2c09e848d1ae6281c23b8d4993ce0e5c24a87ab0f82140c29c86b71a9135ce296946f1a6e2e346bc8cf908ee0e5c2dd84950f621f747e38b30891b4f0c296946f0d3a50c46b986b7141211dc246867d13d20e5c9ce8a2f8b5228ba585c52d2826503a246ca0908ee13f432f848d027a27a41cb939d092a170c3d5940b161535ce296946f0d3a50c4506847728f251cc4f64cc98ac6071c147944099571a74296943119964f0c34e852d286251c423b8cab0cfa51d4a3b8d730d723234a328cc89ae733f4a328d72995751c423b84fd0d3a14b4a18865f091a04f49b9947728f21ae46558c8d0a720e5c9288502a8f333f41cb939d0b862cd2a3bc6bf0d6e51cc64854758a5a51baa39c3970b764e72a38c69d0a5a50c4650543783862c129e1c69d0a5a50c49e18877286d51be27c855ca87b02fc2a8543794424f1e35b8a2490ef055c199834f10ed4f0e34e852d28624f1c9e1835310ee32da9e3c52d0d3a2b149e39431196f32dc65dc6b90d7e357265bccbb0d6e32da43bd3d102ae46f406384190a8a21da9e3d3dd0a5a055c9e3940e982f0e5c66e4c1183862c625a3c5630fb650f45a38c17286e3042a36c5030f8a1ebc98a946b872e276aa34c28f28cf0e54a0d4cd78732335aa32c3970b524e7266bc39719ad518e23b84791a494f5e29884aca75b4eb44c5454d8d3a055c24193d70a9a4ebc19b86870cca47f2a30c08502f9506ea0d82ac9503071c540905ea8bf2ef48938bc2a6a347141bc47f58f8a1fd42ec85d304261aac9a88336a8bb1a0c32e8a658ade29929fec5dd075611022bbc66f0aed4d9e0ab8332a0330e9c258454f8f521c8a2a6d3dd02ae120c4598527275e14742a7854d003e00b420f936720314f5e0ab93fd11654dde9bb8cd48ebb1f6c3ae82b5055a040c31c93d70961)) (q (ReplayFast.packedGroup 6 0x4ab4081808526a223e417a8fdf0d6a25ec15787f50ebe347467c87dd0b7e2e6a3fac563038e0abc9c6875e8aef1a7429681a30cc61fb4354944916be139c3fa887726d20d340a783750aee0a2243bc52d03461a7433186a90fea2d7c27394490f5e2a8c43b868b219a158c35a8a6b23ca2dfc35d8c5096ff071c337876b0d7611e46a84877a89243023fac47d17491ebe29681a30fda2e9c43b87f5053a3a549b4834d270a2d14109814f06ea0dcc13482f5044e157400f84e70f5e127c4bc875d838e1d743a3823a8feb1fb429681a3174e21dc2ae84f309ea2d343fa828d146e27ac5d489788feb2d143fa4b4d935a0be44ae47f5946e158c5bf8b4d13d625e40e38ba9051e307c20483950b061f6c3fa4ba9838e506c1ca89fa969b2e4c6298cff169a34825bfcd0f16fe30e46768b4d838e51a243bc6630a5a51245af8ba9053a4da41a68877029e4f845a6817c97532d7c27a8a3709ea198ca248ba92816513c6294ba989ea13cc3319449176a502c5c98d7d18a616ec4054ba796be068c55184f513251fb63f68b9f8d6a1af44ec4b9d8cda16fc8bf912697370e549734b698ac6449a5b0cb69224e2d825cac21317292db60ab851c96bf14b42ae4b4588fa055c9d7802d17352bae30e86d08fdb14b42ae8aa30346198c27984e709ea2d7ca248b6d268a2bac3f68b4502ae333409e8ba68fdb2d7c0d1866328922db45a284f309ea2a8c2738157199a4d14575813d0a5a2e742588391283618ec3f64b9d999a4d1457584730fdb32e43f68cff1a420e54a0c917896db2a8c0d184e709ea198c5af944916da2e740ab8ccd268a2bac09e849f09e614b45cf8ba7a6ee1fb665c86b90fd92e7e2ac8535268a2bac3ae87c5197214143f68409203d2e7624f829d0d3a14b433186a92892139c19993af06a600b45cd852d0aee43b25cdc52d0bae2e5e73a851c96db2db455181a309ce14b45cb8d972396053c8f38558972f055c41991ca96db2db40d1869d0a5a198c5af86a928922dcc19590ec96db068c2738b970666053c0ab91e724192bae57581c716d92e5e0d1869d0a5a198c5af86a928924ffc0a7835a972b101c2ec4b73817a0d6a5afc1a309ea41b25a6c4e70a5a129c0b9920d1cae110a5a2c52d02ed2c2e296855696030dfc1ee45d38ac6174a575ca9f17612a8e0d182971c251fb66568c9919aa323c29c8c928f5f14b40be809f0aef50f42ac42fb8b7e17042dc8af083470bec0d1854d8d6a28e2218c68b21990bee0d1852d0d6a2bac218828d0c8e0a9414b829d28921ebc5a282fb169e30ec5cf8b0b18410bee17d84770aee2a8a218caeb03461ad42a6843127621fb2218c52d08622c045a28b5f169e30ec5cf8e07038e30845ad85dd07220e5c9068441182a4f9c5a64b5fa1d614b417d8e0708ee15dc5e185dd233e43ca5a6c45d18e6154217dcb8117be15dc0e382fb051e506c23a83971a8a31cc6774b458ac62f3c6158b751a5a071c17d828f284619bc3b585bf08f233946398d2688631994a248a0d086245a45124b3d902a1a3a218c665289214b40ab8333066e05e415c836f08621474239938b1de92bae0d18ae18d762ade35a8a3c954711dc2b18b9f15462f0a3f6d3dd21d614b474a834d06ea0a0c113801f023a05f4a18809e8a9b068c3458ccd0a9a0a7414b8647051a068c2b18ab70d7a334ca2487ed15c22bac23b8577168a3014585c1c726f52bae5ab8c09192a071c7294ae197522e545d38477154719bc79c47ed8c8e5124551454d83461a2c66681a30d7a068c2a686b516bd15363f681a3156e1534580868b0a5a1ad465c934515c2071c2ee8b5b07220e5c2208c9110962d549f38e568a9b1af433294490a9a2b8634586b51972381c64d454d8a9a1ad46578c9b08ea514ca0a4ab783461a2c6514ab58a6a48322bbc5630aed202e14794228fdb334c0d144c38d0a168a246c5c115c1068e0d1828d0c8e0a9414b829d091a130ca2487ed0f5e202c51b852d0ac62ad423b8ab718e62bac5ad8f25038e2e4c33a8b4c95d70e6460b4ab788ee158c55b8b5b1e4a071c9e18b92956f0e644fd4ab596fe343c61c81c70732506c17c8b1890172f045f28b9d17ba2fb41cc856308ee19d479247ed8a5a2dcc69a8d05179a30a469e81c70ac61ebc69584090fda31cc67183951502426408194608fdb3494a318d908f5f14b40ab940e8987068c24686470a5a1a745df8297098634e4866854d0a5a31cc3f644c3853a191c146865b0a5a1a743548d39174a43342968563147e4f0c92894630d96202c3d587c9092e040c0bb813d24724832246c4c3091a193c2969373077e0a7414b82a5281e04f40ab8ab7156a483423b85350a061f143d79315073251aa550c1c515412ba632791ce95470a5c152865b0a5a055c715851d0a8a501a246c48d0987193c772448d8c8e512429682a5091a130c585946f027a055c5038a1f08ee35246b944c3891a191ca248cca891b191ca24852d053a0a5c152828d09862c2ca37832b02ae0dcc1ba82f504d212345748aa308ee2bac4bb847728e61adc5b04aeb8c9e0a340e39371055a1d1c3af87610fba1ecc98c891495472a8c2b182ad28361d7c1cb87dd19d622f45754ae9972e11dc4c894730d6e2ef2246cbcb091a071c50482ad15d25092261c64728920a7414b864f051a130c5db8bb908ee) (q (ReplayFast.packedGroup 6 0x1624783c38127f13bd62ef824c9dcb03bc09b4ebb8a8a155275bc105119539f6227846a9ceb4e6415c46198a521862738c11323b90e3e32b85190a3a0e3c9fc47ed8fda25e272cc30d23b9395e1868d889a871fdc6a147758d364b7a281c7750a05394e1998647066a02049ca85e5239538ce06e8eb680330df402180189c5705cc0af400d80a60032703c08100fa092c43c4cdf806a03ac0b480d3028e337c02f439d884e0e726fbc191096e2ee26f2c1871df93716249839a8f1f1eb43c74d9181aa01820b2c0d302ca00d49534d798dbe017a25cc475097135ce93f805e9abf196432582ee9a9b0a443654d499d16165a6a2c293067a0b326a1d42f0426093269ec6630cba127c15e4d35884217746fb4d2d8b3e077a695c25b1d752d8604c8b609a5314aca374b6d8a4e2db2693c52f27f934962f08e329a43067c6f24d13819e344a654c521195134462f183c89a1f148c7384d099a3201a2635c05523e511160698c6a8887111435384429a0f060c5dc4d0587d200e402f4d038e5e1b7c02e800703a5340603b8f0699ff09f40634cfd809e46dc08c456f8ade0f6267cc04700d533be02783c099db183c3134ceb812246b2674c0c50c15112603e80830891339e0978c0d09a9338e09782ee97d32efc5f44ce181be027a66fcdf30db5337623b849a99b70cfc4cb4cd7833e0d625e7c3bd179d335623e848123d1332e8c380689993013c08e4c07980e335265dc56d1899121634384849973438c7bf81e9223132be1168250995b25241808998993b05f40bc8109193908ee10b823a9953150c73e4ca7842e3014360d2930ba901ce37a80730d81328e18e90c8903b1d8c40e868e99430ea423f84b0993f1a0c92a4c9d80fe00ba64dc07f01020cda64ad2bd0c59324e784911d1fae08dc85f4c8fa3d205e2646c19f0665322e64591211fc608d48674c8b991608c411b8fda99173f3c11990c299131bd4034813f0ddd31a605d828498c7085c1914c57809201b2629c195026931362ed858684f309e42ed852d189901ce8f8807304661bca484c03f1211313633086a90ca24a04611858a98731ad43cb4c25832e47a2611c17902fa01fc61180f11552013c0348381005d1e5e3cb899497e3049c0078792977303a409348ad84fe094a413c65505791ff685391111ee644ec8248827212109e65f88bb92546176c33082790a621aa4328869b0b1638cc026936300d21ff4377853106de1bd409f871b184605dc253855c8ffb4b84456809e8e4301a4203875684f32ee42ed827905ea1c8429992e106f203848ff858c8f2f0c1c4af47218bb6198435486510b0d09e65dc85db04f214cc9f8804d078215ac2c3471b84fe08b412642798bb64bbc1af92a300fa18440b386610d52194437b86ef0b163964034836f0dea1b743cb8c2502ee1abc94d81810d8e03b40d3871b0e4237cc36781470ffa04fc1178091049a09e4620920718d104fe8f1813e984b3964034922f184646dc04c822b027d087e2e8821e984700b4014869b23d248bc0628c1798da01a25dccbb9260214b42ae8c139d524832608c0bd2879303623083da97db2fb45c94c0799120cf46294b45852a49c2184c30912bd0bc617882e882ab149c2458155172e149c5a28519083e05548d3415182a214625f8c5db0cc22f2e34e930a97631a145df865c973b2e745e54acb867e2fc2564cac915aa0cf45724ac1959649e45604b5397623cb45a990b2980b07049004bff81f619725f2cba1042e2f925f6cd7b042e32225dccbb91cbe03841424be98d0e49525f3c5870cb20ae25eec5870cb215ac2b682bd17b704240174bd986360ae25eac299053600ba5e7c3a9179d2efe14f8bd4975303141ed4305860a1ad45d44bb1977e2ec25eac2a1005d2b2e1a1834715952f4602b92fc979f044c5e14bcb98c60d1c6064bb9809a02645dc4bc7857e0af414a831a978b05340bb4bc3a11e0af414c802e977f07ec0f28f3c977b044c15f4bb98bb619842c386510ad6369c1e04bb38d0e121c150865c860b2764182937717d90c161828bb2976f0cf44e14bb1a1e22d4c7ab4ba993264fa44eb4ba793ae26b417e895c85ff0bfc1848944974b315c1a38c06973b0d0c19f8bfe840b0814105820703ea3cea5cdc52d15892e0607980f50cb92dfe33493c296ef0a841754b618a6637125a2c5270a2d2a8e06380911e9d29ae50686b71411275635b8a3e90ef21dc35f86b9147921de4ea86b713b115de2bb8a0a882f46646fb841715391fd626f89fe8fdb25ac26d896c8f5f053c2a8475d93d21adc4f6457793d6136450c42af83460a8e26b8b5e834714b434e81a30cc62a8c3f686a90f5e15dc2f385d705460a7474a9369069a4f741098a4f029e0dd41b9928d04d20bd432682af0eba1ad44bd42af8aee1fb40d18aa30cc614b43d7869d0d52179c2eb82a31d2a0d3414e8b5f09e60dcc9ee9369029e293c946866705ea0aba2ebc52d09ce1572151c2a31fbe2d7c27990b50d6a175c68e8c4d171a33e41ca828f038e16fc3b5d2f70559175e2b185d7184230cc5ce8c148baf158c337828f0bae2e045b08b7b16ee1f5a2ebc28f0cde158c0e394230ed616fc673847919dd0abe35a8be7177a158c2df917f28bd0a8e34e852d0cc61aa4875847d02ae175c5a2854516da05dc876817927ce0a3415182a5080e) (ReplayFast.packedGroup 6 0x6c41542299e2a16cc011801b045220ae08b8832845308a42ed8f15202a20bc41d886710de10240408083202a216c4378e4310c2085c74985db105520ee721808300fe20ec4b488ab113210240a08e25105520ee721808300fa20ec4218087109a23542048dcb1055213603f8141042e26f4415484391a2085c479483b9c86020403f883911a2050470d882a9073020c03e808100fe021c7ec8fab0812050446a482f9c8601f4040886911d6228c04388d31b8620ae294921484533c5400d8023023220ac4178228906722ec42e88b911821024114468d9f6635822d9c84f055241dc0418023003616cc419868d02ce045c114882f0bba112469388470b7e20e2417c843107610244264229810601f403f8229200e42040b78fb08d1b16cc83b807d00fe1a34417817511de21942e58858905f16cc154807d0046006c03f8d93022d1a362d9807d00fe364c34647eb89e61572346c7eb20ed16ce154907700fa008c00d807f023a05d42d9868d0fd721ac2e088588d1b41dc346807f055201f400d8023023a05d44178d610b66213c154801b0046047403e807f02ea20bc80380271e2a49e43f58fbf11091fae03e807f203640240b58f9a8b670aa403e807f0036008c08e8175105e213c83b868b004e22043f583e30b9616cc4368d6109f63c5474d93011115220634690768fd741dc3f585b50b1e0aa403e807f0036008c08e8175105e030c01388591ac2220427683e0a00f020c03e807f0452401a3f5c2a900fa01fc00d8023023a05d4417884f01761fac033886d00fa01fca208b4903d607dc78547eb8aea213c30885cd0fd64814154807d00fe006c011811d02ea20bc4368fb924ba2d24a20c02527e6077a436d3f310d9112629783b7089138ee1d8889691df14a42798e3a910b41dc47785c11109310e03e808118852246279933c909f41dc44890770b8e213aa1ece431e9550de419807d004e008c00d8025023204742938c9ca52b102494a8500a3030fd41f7904691070c3c44180bb264a2b12812c2350466409283bc0c3004e214c77683d919560f82807c5e523013ff62ed8cec90e721cc7fe4fb59f6a41dc0b6900ea86314b49ec50b183ee082410190b0a8530c8c19d8372920330141b4823a91a7234c10b89009f6f05b47db54259f1615ec7cb541f8a421472795cf2b1e51506625383c49c87020403f8e42877717841dd54138c9e0ae2a08ce6d088d0a9e016802b054d501e2f0858aa80b177c56253058a5e0edc9828d24a807091419b8197018d4ffe128912781c202720d5d12703552f3635c8a3e97832f045e64e4d89da39329fec6630cca4fa64be93e7933e041449253e5860e25529f0c0e90322049a5e0c39917814f7606b80d51d494f4635a8b048fd318e415646d78dae1fa29e7c15726d14f3618e8ec0a7871ad450653b18d72275a9cec9910d6e26529ccc1af04ae074a9c6c6e711d14e2e21b83c6a70b035c68253838cc2198c1c2537b88c6189a950c54925414dde4c981c714514dd608186a50cc619949ec882ea6c71a942ae4d2b81ba34aa9a2c68505e54c6614892fd842e0c9a97bc679283d1dfe197877d0efd369e3318da6a5bf071417c828f20c5143e260873c871b0e342878422a59b0cec1914adf803e2b7a95ec04b01454ab616a92b6a54f00b40ee52938bc64bba87bc5e30b0d2fa65f4802e991b066464642cd839e0a4c16648b38b5e22ca7afd0f71ebe3cd287bd0f703de07a486850f7a17207ec87b528d978e0c7293cc3c709e60f0a939c6a9158a49c6332831c8ea31a7c1268c888393035412a81b1006e08c40fd82750ea207228b4c05301aa095444d510da21a07ec8b452558cc61a6c29186a8a47303a40c193cc99c30114670522f982e0e0403451cd910e14a427391b9809e12aa89bd1b908ea4732864c34705260c8a83fc4650c1540762f0858ca02f03c407a8518a02314c4258489788f6225a805c6a502ed3ea60b781691f51075e13181d69a8b08d4215896896a7032c03041f98cf2073c6a241ed83f22d4c0f6913703ca44125a9cb5303fa07ac8784b53a19207c485941f983f2081c10081f5216107e60f681e703f243da102c20516a507b686890b903da4352802c52f09653ffe1ca857c9f5f13d48e74d699ad205b40b48fbc9ad33ebc0b7907e96932d247c64d619f3a402c0b5901c973340140b5901696933ffc0b590108b5b16b46b48b231666169459545ad9ac248bc59085ad16392ce659c8b9903822d2259cc1c503862ce2917c5a70b722ca26b0c5b50b82171c6b04d69a45e35a42d88d62a45f16ac2de8d70a417170c6b4510d806e44328f9c20900c547c601b805e8eab1c7c3aa42dd83c6077c16e881a94bf1aec52f51e78d6a28aa8f2c0ed024d472e0768146a35b117428992b8a33f14a42ae517fa3fa08aa8b4d2cd04e9449e93f805ca24309649235055830a415288ec3c30056045a886c1fb00b943ce44f86aea1db1ad44f650e98626463a871c03300bd35ce6b981a8a18714a485fc55d114a1562853c08712f142760ae9049803a4122192c29306494246367880c9a57096c9058d2aa09300ac1e1501f927a1aec49d4dbf830636fc0924ff3a1d217448864fe38f1a1bb27edc0db03493f5e0da81dc98a703dc6294f57808e0472786c45b070e0f82784c2031e190e3e1c7851d0a32)))) (q (q (ReplayFast.packedGroup 6 0x2a9a56dc2291f411e0606c8f888c53177431442e585ca3e3c92e87330f02180c2e88f990a17144c68c42e588c2067c6da8db31bc20cb407f8f8903063e1426892131b923abc28582e511c645fa568c4531f352a9e30b859103e217ec03c807700223e3c7c38aa7065a08bc8f145fb84ae015c2fd9261035a06cc11782271f1d2b2e00180111b391c0e3818f8495673f5c7c74a9783023e22536cfa1137b07ac7c548f38c2a3e6a477ce3124b5238e048817c91bb131c25f865c919f132c267881a918321b45db89d890db21b44d748a7973a301a435c86b14192266098868709a9222e4b58921020a25820a8c52702a1221623c929490ff3efc8234809901241342158f9a901310b42138f988c0f035c53688d08363036c02a83f108de1e8c3cf87a5247a1e4c38f87c306824bca00cc65f0cca09fc18e801910fe38e200cc1b10032198c332827f0c0e0b044458f5704fe199432f860705822a5c18b8de7045e20246e38019110a2374700488582de00ec0c18a48901309fc30382c103622302303c1b104fe226440493630bbe181c7eb825108024a8a303c80904fe233c47181b10c7e191c14085df05da221400f804503be09443138607045a0d4c45348eb88c634b42cf802d07c1202640488e38032237646e936291bf34c46b148dd8d4a4a7c2ac48cf8cbe49c2404c8090cbe199413f831d0362006431f86470cbe198c332827f045e0bbc54b888b1b8e38046fa8f571bcd20260d8863f0c8e09fc40482ef11833b4c44548098cca197c13f831c8363197c332827f063a1a942ae86650cc60064404940d04fe197c1828e39118206c446786a505023ae42ac8199253e38040c188dd07c613ec2a488a691bb034c33086630cca18448f886df0dc61c7c3d481a508e2059c21292871bf23acc2bd8ec090ff197c332827f0609202613f88db10fe09fc117880902ce197c3318665063a0c1408d88c102de38e246cc65f0cca2362110c0cb0441236e32f8665063a0c146e348d9863a0c1475948d58cbe199418e83051d69234e32f8665063a0c1472a411f8096047a10dc7a10f2a10420d8c1b101a638ba0d8c87f1cc2086c00c822f0362198c3328e2f1cb636f4404816702de377c464c04f023d06c610d86610cc6396c02681b107024e2a0d8c21b1cb638bc00c86630cca184472e88c900be00d40d848c9889e1b8c3d4880f1e82399c4528e64843709fc30880391192086c73083e900be49f437187a311a6234472e48d39cc2006430887a9101e399c22e88d30842109423848d389fa144c70a81810cc6199466f940d1bbd086e10d8dbc91a3109c73e421b845e21fc01c8e61043636c2464c65f0cca0c741828e38914f0a042ef8ccf1bc2091603e825084371ba493e805e836333246ef40198cbe199413f831d0cca197c13f83050032232407780f11c3e229c3328e5500521a94331827f0436046c0bc82451891006606288c901de38040788e1f0312199472a88a700a6039c015801d00521a9433186450436067c75e85190236387c03b86a50cc2198c0b38179048a026474683c7083a06c47598eb5003213fc38a81468437380431f864705da3ac40ee8e7703d206bc10d48c9804600a4352863f0c8e197c3328645050209fc18e8305118223440808e011192031c5e2819705da3ac40ee93fd059239da468c6650cbe09fc18e83051caa230407b88cf9c3e198433186651c72402c0b492871246071448f48c98bbe4dea460c65f0cca0c741828de69177250c4a78105123d22e606b83f308de22ae0a1805e914f0074140827f1109228e26d8b089117197c3328317152e3662442c067113121fe4518229111621fc1f186a50cc2198c14085df0c4e3b5c1df888104a2221422348a390fe3b9a445c65f0cca09fc18e888b07de09fc32f8665060a3b0244ec459103d222e13f888b1133197c332831d060a3662445c3e3050201ba43fc3e310fe0f9c1f4883b1b5921fe1f1887f2546220476d83f51b3d2206026938290ff177c31383e30d4a19843238663050221fc1df844704a20e0422f8de111020f12442c64708c64e0c0638881803e08b4646884a90ff0f8c76d83f500de367a43cc87921aa44140f48f6690f321e40fb81eb1e5921e685982031e79082e43c90b904163ca243cc1ff04023d1a437c337032e0cc2436ccdb133121ae92b899490d307ac0fb8f3690cf219c84b81f71e41219e10181eb1e45140623b8e1d0a01219607e815c909f3d7c42790b11e55218e0ef82f290c31ae449f485d86862b2a42dcc2b18e20cf4652485995662a7c56d484f9ebe07f410181eb1e7521364f688438d7227120a2c2f91295022607680d3006605ac0a28089045e35645e9414581da1ba437286eb247a075438f87c315a2051241dc0e300dd20e600f802d078920ce4a486b912bd20be23d93a69057044c29893d88b6711d426d8496845308a442744498bc21122114c229003601f401280270b6614b464e45b39b2e08a611485b320ee1ad44644229a0ee08a4a1b86bd105e218c4158fb8905f3964a1e482b9c86233c415901511c6085c44e482b9c86233c41c8833042e238a114d0771e2a08a44158e430d7a20e4419883b105e218a41dce57287920be47188dd11b620bc4674839a0ee236443f85c111bd20ce83b88a70b8221e2417c217107120ae78a85b30046) (q (ReplayFast.packedGroup 6 0x13447c2818303ae3e546528bb71a023e3c16f8f868bdf3e6c7c4846107b213447c281830996130425a8c0d0b1e029c6da8db3016e114c7d18dab1f4226f40eb8f9517ee0b04163835d1f260a5c401831883af0b2499781d6814f364c77b80a707c617ba6c9c0a71f3602b61fa8fa0814f029c7c68f9b015a11447cf819f1f2a06747c282c91f12066476a844f1f3232946dc8dbf0e1a3af43d4861118b311c40d8c42526a902b67cd817f1f1202b47ca819b032e067c7c28ed51f3e06c47ce84b7024e1c343d487bf101e1aec27141b183623bdc20085ee815b3e6c6528c5903623bdc0568f89014e3e3402b817f04c6226c38f8d931f0a06747cf8dc70c2206a475ec0bd06be0d941458f909b27029c7c680571f363294056817f04c63afc94482c903b2004c63540ad9f3632940538f8d018a01ec03b80ad1f323e1c1c38195032e06647c28f951f3e38bc25a84b707b210047ce41b19f123e6c65280a71f1a05fc7d081f703623e7c03186df0dc61c7c3d48d929d271afc4074ca581b63e2262cc58f014e3e340628fa10b22183c7d1477983ee3e822f7c0bd00dd17360698f88873b489c0314363a3fa08b20d8c0a71f1a05fc0ce819f1f0a4bac7ca412388460c7c62c40a7824602f4053819b033a3e547cf81b11dee019c00f8d2d1f461ac44af41b19d72029c7c480d300a606747cf819b1f2a048c0bf805d0dbe49f438f81b11fae3e3c6ac82d388a23e6a0d8c0a71f12066c7ca817f05b63e4c1b181a8814f029c7d08ca505823e241ce8fa31f0a0154091817f154a077c0d886850b363e4406c825b0c2e0b4c7c985cd06d604ac13d86cf0e150b4e7d1825b1f120364160812302fe03146da8db305aa0b4c7ca865d06ca20343a787791bfa0d2c7cc86b10bdd0e7669680bd003e019c053cf891f0a3bdc09180d3073a3e8c6968f8b006e017436c86d3014e05fc0cb8e931daa049a1cecef715a20e7475cc0371f150e76091839d01a605fc75c805d001e480a75cc053024605fc069839d105a2b347c38267032e3e522e6c4b5024602f475c8f9d00ce01244758f8b1f3617347d14eb9896a031405e8e5b88024c6c0354ca5817a4b52091c0bd1d6a4b540918f8505b63e4c72d8f8a824732940918eb4994b02f40ee801f00ce3ad2091cca503b6048c7d081b11b7b36f47c84ca5817a329275acfa11d673ad477b489d8a5212c21cec2c1017a07747eb8f8f1f1601e4130839d113a484477b439d8582077400f80bd00ce029e7d08ef71d6a029c7d1839d0582167c0f145ef871a3e7a1cec0a71f463bdc069817f018a3e2c01b882d00ba3e1c36c86db03321b4c3c38f9f0256049425a84b7002a3e742cf8dfb1e1a3e5c7cc839d1f35029e77b80d30bde3e1c0cc80a71d663ad61018f8a903f207c7eb80791f1d3ace7ca8f9f0d62116444a881f1f1517be091813d034201dc05380c51dee36d46d985ef005a233c7c583e10406168440f881b08ae0e347cc45ef814e3bdc56880ed00ee05fc2f740a79dee029c13082671f1e3e540da819b032e3e147c38f8b006e080c2fa882c9d5f11347cd83f501ae11ba74dc0d7001922760cf8f89113a3e7a749c59f096a00b473ec46307c121161308fa304aa3e442cf8e008277066c09d41b181c6077c0338f851f12387c7d08049284a4fd473e82d51f2a038c03784011f363e247d082291f3a167c1e788451f46031c2ad84530c2a06640d88f869cfb0124a128f8b1f2608044aa4e678c2a11ba3eac37d082117367cb83e508a6036c2e687230f521f5423745cd81b63e5c02183e508a64bcc2e68ef711721f5630a8fa08b9b0d7c06d84530faa3e4430e85cc8fab4ce430885cd88de1e8c3ea85cc9cbb0e747d045cd954a077c7d0858f284a173272dc2011f412fde5fb812a9c730f8c1f783db06fe3e5a718c021279138be0c78055059204b475f92752512004c0ec412d801e00440964e2583b248ac9594e1f8306061470ecf8505c63e525ffc0f917fd1ca639480609c03038c77b8f891f3603247008f8d1c3a38540ef4e1d8192038c77b8f9b1f1238047c681df0192038c77b8f89005a060c02980bf07b60f841f184b523e21b6436f927d0da61c7c6ac812b25e63e5470dc2c106be2dca70acdb51b66113c2288f991f3e233c7864e0180f2060c12e81e91b1a207c0b092eb058211447c98f951f3e379e1b788b6826704cc7c24dcb84d2370c0724dc788a24622630d1f31f410d9ea0f855085bf0cb407f819f08c237840648db51b660d9c7c880e31dee3e2c16f8f8d1b1a05841608c611f250b7e7eb92070d0a0b7c2cd865c9b87038c7c88d9f1f4236f60fe8f8a9b3f3e6c0718f9108023e84310895b0c5e3676353855c86cf0cb4230819f1bc20d9c7cc8513259d0d9e230819f1bc20154196836702ce40ca6ccc5911f412fc63d1879f247a2fc26cbc0e3018d1f0e16082e30f863e126c9c40b101d35860c282590f25356603c825f1d7d34c61718f8c9a4f067409a4cdb88a63e8a552cf8b242206de6d98db5003e00b40dc81b719b606d47c780bf01c63e4412582311a4e0ffc7d08589284a07f45524d27805a36d46d983d9119e156a66dc40111ba0f6405f806a994b48440ef4c9d81ae0182624c0dd0c4211ba603c3e30e792f4e22e838c978b0ffc0384bb780f24bea1aacf8f06aa3e1a5cec0d9030e) (ReplayFast.packedGroup 6 0x17d6200855a8a1700ac0ec83db07c60f8425a81231f0a0b8c073812718ea46ac0018d7883b3048c7c282e301ce1134230845b1f3e3e647cd819100f6329463a8f9b194a048c7c28055089a11847cf819105c6116c7cc807b0f261b6401584b5096e0f747ce83fd08023e5c6828ef68253048c7c2805505c6039c0158129089a118422d84631f3e3e647cd8fa3032201ec65286f924ea1ea425a84b71f3a07641ee83e307fa3e5c7d0861511a1076609484611f3e048c7c2844d03223e6c65282e308b63e6403d80550df21ea42318fa3017e00741e7806b1dee3e841fa8e6682533e6c015871307b6163c1ec82e3194a1c547cf84c11f3a075c77b850b02520fcc7c8870b235617d454c86df1f1a017c00381d88a1700ac38983d90e2a3e7c2608f9d025246ac1f986df0a151c56652802b0e260f6c2c783d9090e12d40918f8505c6039c6da8db30322114493a8077025a3e1c7c680fd0b411c4e1f1871523561b7c3e78ef70e823e342fa8f910a171e04630438d824600a422984511f463e7c77082a10a160e3408045f5805217d438947418f9e3bdc38a91ab0dbe1c2c54c83e305c61f0c3a08f9101521c4a3e7c7150e1a1ea41f183ff1f363e5c6df8c591f221c4c56d8cda8e830f8c17187790e8201823e1c1ef1b221d0600381d08e2b048c7c28ed50e2904a60918f8501ce12d4094471582463e1407381248e27048c7c282e301ce008c05380c71b2e03247cd8ef71f12060c0928c6b2356000c36f8ed68beb2b446968fa2864300a42fa42e79f421d04914421588c2116c7cf84ff1f3106362cf8ad11f4504e65538fa082473e243e78fa315a203dc7c3818105ce3e343e78fa31b320b9c7c6805701ee3e1c03b82e30046029c19080c70192226c38a818d1f321c4c09c8f9501ce00ac41082c102460d720c6c7cf1f46115c01180a70642031c06481391f2a0b9c7c6805701ee3e1c03b80f905c6039c3e1812f236a0d747cf831f031a085458b47c38f9e3e8c22b84070e26008c0538321018e032409c8f9505ce3e3407b8f8701f60b8c073802b07c2163c3e183671f3d1f3e19080fb01f236d46d98dab0c1d1f0e02b8077031a208444d82c10e2a29e2389c02306420b9c7c683398e823e82190c2e71f1a29b428883211f1e03dc7c380fb08c2116c2318f9f0a3e3e647d184ff0ba22c52190c0f71f0e2a5c22d80f71f0e01dc171844d05ce3e3402b889b0e2a039c0148f99045a0c7c58b84611f3d04e607b8f8701f2039c014833b02721c4c38a833908ca117c1908f9e867304e407d80f91b6a36cc6d583388e83029c0f881f71f22365c77b43398c1e04e2190cf99162e0c8419c44238846107c29285188e2704e428880f71f0e062c1738f8d00ae01dc07d80f905c636d46d9889b05a63e7c7cd844f1f3213446d58f0c8273144409c43398e263e3a09ccfa301ee3e1c0c582e71f1a015c03b82e306721d0444d87cf027212d407b8f87031613447cf86b11c523e6a09cc0f71f0e01dc171818b05ce3e3402b874124d62a646cc833b05ce3e3407c80f70052029c3898f8f21060b0409c474181f203dc22c84571f3e3e648da8f0c8673029c19c86830d0a04e219cc58f1f4603dc7c3818b06760b9c7c6805700ee03ec07c82e301ce00ac0148db51b6619742b487131f1e0ce40d983210e82205c11185d11f322b4444d8bb70e2a052c27e8f8b153a070c7cf86b118ed1d0603b82e301ce1d0492f8715252e052c22b84fd1a323e62389c333045914466528f9a85cf144407c80fb1b6a36cc173865d0052166c0ef45a18b36168432e451180520772171cc07005207746038eaf1f4609847c7908d04ce3e541968f870056008c00e93db063e039c05382e30202122c2888d191f3e3e6458b8713247a1f0a757cc07005234b2603c0230052029c7c6826504ae09747d18f911f1e301c1138ccf0c15301e7c6826508c63e8a53cca79162d1cce05381348437114c7cc88091b7e17441be821a8c07061c6e344838b2209940fb81d30e661ea475741338052029c0998453194a163c0168db51b66015476a8f211f1a06d42d092b71f1e3e8403c82610c2a49ac3c987d10f3e180c2e88f9908b6346420f8483084a301c2354f219daa32940d68025014e0994790807b1f32116c7c58d971dee07a40e992050db20d12790c26500aa114c65281ad014e3afc94481d9058e0b247c98d931f293b560c18f889a63015402b8d311f09003e0c7927d00aa32946ac8f8f0db2003c3c982631f1a167c90348eb831e01546528eb91e421b6493e86d30256049425a800f1daa23ac7d14f21994a3b5e056805e9dab114c1338ebe9b2307bc6c84ebd86ca448272ecc491f4131661f18ca51f42188462c4dbf994a3e644048db9889e11a256dc4630f0f029c56d8d968e5f095c06c8183035e074c395872f15321e1c3e78db91f3e1144958807b1f321cf468c84b509fa14f26dcc4630982143c45283d91f323e5c1bd8e5c9b270dbc1ad4bf781a6017a10fc261043d075e7d081d7070e0dfc7cb8f9b088620241f389da83af11847c48c0d07b212d426084d11f3a3e140eb8f8d0b3e3e8c7d0822910063e6c2f7c4530bdd200e053825b05bd17be0c18055194a18541f88bf108dd075e7d085ef1f3611847c480a7045226f40eb825705bf365c7c841d7981a163c23083d9096a))) (q (ReplayFast.packedGroup 6 0x7643d18e5c801b3e6c09c806102663e3412b80111dee07bc3c080a703963e3c0a58f9700720fa4006807b1f32116c6f0414b83963e3c040813900c204cc7c6825700223bdc3c08053014e0dfc0a58ebf00f6075c7cc414b83963e3c04080a7018e06dc9448f9b0272004477b806102663e340f7878108c6116c7d18f990c3a01ec0a583dd0b1e17ea0a5c0111dee014c0308781027204cc7c6825708b63e6403d92971be607bc2308f9f235e1d3c7cd84631f46187413d835f03963e3c05384b503fe3e541ad835905820c7c19681d11f0e004c10a814a83ff01840998f8d04ae1e040088ef700a604e422d8f9900f61be43e984611f3e118c7d186b10a81072e7cd813900c204cc7c6825700223bdc0f7878100a6029c03c81b3176e47d475f858f0e861f4493e818d1f2e0dfc0db8e6d25823e647d185d10c3a34ac111860506be0cfc5418f94836f004477b806102663e341f181d8831b00e41f48c9c82733e6c1698f9f00c204cc7c682570f02004477b81ef031a04e47ca8453089e3e8c7cc80831881063605480a7026a13440c641339f36018413480a71f4208a4063827700223bdc7d083f500c2188410482690b3e0f3c3168af080c33e440308fa0825b00e41f48606825307a40d78037193a072c39386e080c3004477b80610b1e07fc0308229014e164452c8fa2815f00dc3944061815e04b47d18229014e01847c681b7018d0186094812d1f4608a405380c7089a02a41e98f9b00c200c48d381db026501860088ef71f360fd430a8ca500c104a60088ef7025207fe7c681ff1f3507c640d81de825304b47d18011014e06dc6f08f8f0252497490286d900223bdc71c801100c63bda0dbc0111dee3e6c30a82e5090504b611480a714b102be759801185c600447c580af036e3e32057cfa1025a3e8c56d8f9105c63e6c3108f8b03fa3e2405787a70d9e20347ca87a325121e0412b81af04f6386c0e840af80223e840968fa315b63e441718f9b0c421e0423180af1b3e0f6a008cfa1025a3e8c56d8f910b1e167c7c6825703e200443a9928903a60b960d78f8a815f0dfc1c38f971f320f9c4684011825a3e8c56d8f911f42167c7c681f104ae163c1718f9b0c423e240578f851b963e2c39780111f390b8e0968fa308c6086e7d08229014e031a096cf8b1f4204b42c88f8d0b1e086c0dbc1b703bd086e7d0812d0b1e3e6c2c88f8d240e3e3c11480a71d8e0f8c1ff8f970436075e22d80c6825b3e8409680bf08b63e6c7cc81d7079e01c47cb84431f7e4fd4a1283e719b1075e2f4812d1f423e6c30a81d708c2156c20089bd1d923e320ebc46103ae2ca416fd1d10ab1075e22d8f991f3602fc7d083cf00e250942218fbf27ea2be2096cfa1025a1e1c6de412d9f4208a405382df025a3e345528f8903ae3e540c283651f36114c7d0861704d217a47cd862d111e223469541d79f42185c13485e91f1207747cd862d1c3e0b5469884531f26223c1b58d2a825b3e847c482e31f3e0b947ca812d1f22185c0eb880c825b0b8c7cf8f89030e11647d082291006029c0718de1025a3e3a172c4591f4208a47c480a7173a0b7a171cfa10452200c7c482e3016a06140c08f951f0e23cc17242e39f423e243c38f910f02185c0eb880d1f2a2b4455341d78ea64a249648f8a825b14445db40af8f023e24054827b101a0dac1718f94802300447c4818304ae015c7d086210f0208a41f88dc71f3e075c6cf80af08a6113c7d18f99188231647ca90910f4d02be12b8057264100467c4818304ae015c3c08fa100f602bc0088f99070e116c0968f9d07e231243d18bf1251212d453b81d2825b01ec7cc80771f0e01e47c780af1f12060c12b878108021cf473684b50b1e04b471782c11bfe3e521c6c0a90e6509de7c886210f02118c22d8fa31f32077c0da8f8b1f1e07f413b41ff86423e7c2288ca51f1600dc0ff84631f463e841fa82030c2a0186640806083ff07fc0539282864311846da8db306420f8446781de864300b40ef41ff83c63e2c01b8f891f36014c0648e1f06423e4c0ff805d24fa077c9038e151f1e35647008e1c86430b0416d82d51f0a23ac7ca42e391423e4a0ecc1ef0f0249f403141399f0a063c38141298b9a3bda091c4fd182102a60918f851daa0c847c681231f0a04a41648f950582029c1638f930152364c7c840a982463e141c68ef7015207642c782e301ce00ac3c081ef0272118c68191ab024e12d41ec83e31596375209cc7810152048c7c2812905923e5409c8fa286430c84094438d871a076401180a7079e370c063438d803a01b2054c0a91dee113401180a7018e370c0eb818d9f3611447cf40a9815204a4160802903ba1c2a054c38d015202d422681d90b1e048c7c282e301ce00ac03183e307b212d409391ab1a0606347c6438d80b2113409482c102463e1436c92051f36113c2288f991f3e0e347c68fa105920b1c0fb850b1f2a3e4c6f380e48a1707642c780a724ba37847c741d99f36048c7c28ed5005607641f081230bde3bdc65283db07c612d47c282e301ce049c2858edf23563e6436f838d00c61c2e3bc8f8c8bdf00ac0ec83e10e163e7c2608f9d07b60f8c25a81231f0a0b8c07383ff1f123e847cb81830bde049c7d1870d15b61ea47c88c591b7d1c2e652802b03b20f6c0918f850a6a0644228850b1dee) (q (ReplayFast.packedGroup 6 0x23ae2898a9c91c7192c32c86510905236e088810b14c91e1e275878691b3177c6d348d58bca4e52166c6790599233e1e481de91830a0c72f48978a62225a45bca89080921a6434911e913717946d3488f820650ea10ec73d043922362f2928090f30e64434935890db198c7444869a4421ec2422c673226d20b62b085a90b252086295855c903f207c6b885f91aed207e2f685f31add205e6ba8d7d0bd635ea406c57104591fd640684dd0fe920364ee84db13bd201e29784aa9007013ca0c47e98ad24e9a2d8c5b128411f460f882ee8f9f0c4c73a47c389ea463a3d3c56105cd1e1e23d8e370956013c4d447818526201a3bcc03f07363f8c0454625838e1f643ad87e90afd082e0f482032225079e10581e682a70bf44c040ff88ca067c296817900fe054c0be80f10e6603fc332866320fe47147ab80e481ff1ccc0cf852d02f205f40788aa900fe119407f835d02ae0cac2a8860f25021a0c31284bd0cb903fe399819f0a5a05e40a9817d01e22aa403f8465069a03fc30786a90d0a189432e82d126a241fa3b5c6b516691d4e35b8b368e8315440ab835c8c1f1194307415388ca183c39988b708ca067c296817906b2055c2a8868702fa054c34e829d00fe1d0435186250ea61972312ca651b82011c31280e48ea714b40cf817906b2055c2328551097b12f42ae474f8d7e27a23a1c18303491d060cf852d02f20d640ab869d173611942a8832d0c164c2c6398d350cca198c3308447077e0944469830524e6236c46a88d91a8a3a32399d0eb18811cbe31286a88e5342149724727a76a15cc8e0801f022d1c96148876a8e2b0eb480e471382ba058c0cc85168c0b3dc42148f6e8bf717ec3028af88e17013c99f83c48e07266c17e89c48daf368c1ec46d5803e00a408c46cf8306303a303c029005a0eee9f583bb0789181657a85fb07262bb22fdcae715e917be49b8a05020a26322e6c105214116ce19e8347192116967ed921d1529164607a93308b0315242ad457d859a1b5c97b45418bbe4952288c0f102bd14367e1842b2151142e025809c8a030c3c8ee44839b460f720ecc6a703b2393c15e43b98cca2f5460b865c871b0e342d285af15d9082e43c81f504150e3657785bb163907ce2d485b71641079e43c820b03e6079c79a41518a8e05421b5c63f0c924642169c1c505a60ad2121c2430afd0da62ee917a86ab0d5488d90e503d23e0a1aac8691e92080c85d43458bbe476219cc67b0b82136c2d983010da90c862c4865905790b9e1cc857c85cb0ee498b42e38ad24fea169cc5f0b0109ee0e2906284ef395c39f8b2c846b177c317401180223f947e882311fb9088e08285008437193432d82ec842b198496d41ff84fe0dc20ecc3a9077a12a45e141d18536042415e41cb84720da415641b7875640120dac5e30b15052e10b90c8826704f46ee40ad822a0af2054c69d1b4d029e0788e2a80c321b44608343068e26c202ec0471b0d00460089123046a4342008c23704664312007c0db1b05003600782c1015a3e340a58f8500c200347c588451565003e0568f8d00c2052c7c2800d001e3e3c4228f8a801f003c7ca80ad1f1a07440a58f8500223bdc00680c90152029c0da81331f0e3ae4416400f801a3e6c0e8814b1f0a004477b8061016e02cc06482671d723e8c02e86d9001e3c6a099c32d231a3a7c8f4852711c502b60088ef71f12018405980a904c609747ca8f8f015a3e1c8c68167088a3e2a056c14b1f0a04cc7c9800d1f3607440088ef701922fec8d586df015a018a099c13302963e140088ef7001a03247c583450db61c9401b806104c63e5412b8f9106de09747c781d10152029c143822f121e0aa418a82c1105a3e1c196918d259647a2099c0111dee00340648f8b068a1b8c3d480611f3602dc3088b8b1f410186008806101ca0032030c1b700c202d40a58f85001a032405f80bb00223bdc7cd845102663e7c7c681611f26379c7ca833925d506de03080b502963e1400680c9017e02ec0088ef7058206dc1738f8c836f3e6c099c45108a63e7c7d1859f064101860e8806081570a5c15e406182963e1476a81b700c23e34055800d0192004477b80531d722b32055c00d0152029c03c807b00ee3e3c7cc8f87036a0cb48c68e9f23d21434471406182963e1400680c901560d7c03086df0e3e4bcc7c4406194da003406480111dee0174099800300c102ae53681b702963e140558ed500c104ce0a5813280c301847c88a6d02963e1400680c9017e004477b80530f263afc5668bd10db24a2400384b500c6074c1f1858f07bd02ae0a58f85001a03240088ef700f201dc0558f8f1f0e4c44914406194da06dc0a58f85001a03240088ef71f12060c0b092291f260b041b7806100f201dc1aa406182963e140068f8903063e6c06480bf00223bdc0298793159a1b64002803900c231d47cb8f9d096a37ea0dbc14b1f0a003406480111dee3e540c781cb036e3e320e5c14b1f0a004477b8f8903963e2c40f81d180223ad20e5cf9503963e347cd80111dee052c7c282c111d5072e0a58f851f2a063c00680c900223bdc0dbc77925d5052e1c684d1027313242ad406187e6018a006c0a9014e003410d84611f3e06447c28135001a086c2308f9f032201847c241339daa3e12030cf9b027204cc7c6806100223bdc2648f9d07e6) (ReplayFast.packedGroup 6 0x11ec78d4f8d98ae163266cc56b19b13e2e18e82ee9f0b04d417644479daa17747c284469c2b1a7470a4f89a0de338420244db89b6281270bc69d1c2d136e26d8a129f0f3b542ee9353088d3e162f4928a9edf47045d94f5f8a421aa22dfc01d013d16d6996845d1e75169e2df85a70b7e16d27a4cda7213a4cb279dc47d0a463cb65a280f10a393c8635a8f209e5714842ae4f29988218b2791d3e513153c864af85c114553c6e331865d0d4212b2039cf7700e53c0e331917517613c061a980c69aab0bac6aa82ee9df73b4c1284ef78d4618ba572c6b50d7a2b942e08cc49deb13744a84eb9822a3ae2770c37f279115be2d184610add3b7e31380bf26493b5e00c923a9dab17743134c07954e301a764d1b90959301e1e18c069d8f15449064ec39436136c506448d9d6616e435e848c9d7703c40b14eb9821a00ba75ac34d06e5330635d86bd19813ace35d928e9d5f15149064e9f98a60bca5dbc475020a2edc24b4e8d81e2046272ed0ed16d531562948c549c9f139c6034c5589ce155a60ac5dd0ee9303e1b9835d1807067c9064bb5813214cc0bc485d8a5637fa2d9d14317690cf619e85b318051b3e01b86ce8b670cf42d98c54867b303c19e885d18291e3e3c793f89c830a4c10b8e409bab0ab43af87f71baa3822678c5630ee21dcc3ed83490fee160c30d842b0bb116d62da8cf09c83102423c81411d86141a71fc7d70fe250ba71cc47b28b9219e14894228a1b219c2864e339c6638e421484271fd138e68a3842d1fd518163028f03084e10b47804e339fda453421591489c570a2c1254ba9975248b2714c0e105150a9e15386d69c3f1b5415e4e1d8a2202aa39cc0e1014108360e1873504da1f8439c820c9c3708643f24e178cca0da270ad323034538061cc89da9bff179490a4df3911a0aba6f3c293243d1e062b187809bab17a42e94b3d9c822cf2562c5e515892bbe26b855c8b97172c48a4aed8bca026412845cb8b961f822d3c5c10b4e2bba2dac5b515d90a961528297022d201e2ee919289a70e9c40343e189a61a141f04bdb821e2f6a261c1db0985372e077813497ff2ffc09a46058c0a3bfa459c5671165371e2f0852b242912c625882bc9b87044c709865b2021363e0898e130cb612b20f2c1e51b1d36fe2ee92149b7b13e48ed4869872e15844344db586261a626d9c5ab25c5369e2918e3e828f3ebc27a864d267903b607684fd028d12c632d84b09b43178c6d34d9f813217941294d99830e06926cbc1132022196c15d4d938bbe48526c3c5290aa9358e0fd8f4499ef14a43f54cf58cba0cbc8bf4b2b965633d46b185c319ed33d62db85ab19e92cae5798b230b522caa6c1c34505f50eb61d69406841b16ac1064d7da39e192c2c44cf3a2ba45642e8912890e733cc4394cfba152424c0b4904a99e73ed40b781691f4d172e3a6823a85f733ec17d933519e6172c5904cfb9afa33ec9058b329afb171499a85bd15e535ee043800c88b3114c22c845722d535e66ba8e37237e1a9c97783c29aeb0f141e085e125dd35c60608e4306b1143628690aa9a8b09b41398b8e8cd319b4334408d889e10a42349277011912ce2798529096534d6857869f1d952fa62428be88917059c47644898d3619742458489005d34c62f2919284e32ccc556827115c51236660848d19a134b6253811a873b0e740934d2b9a5606240c1818f20f934ae69581810316415a695d05520a52a2654485589a0b136c5044d0388be107a66fc081233921d603b8874832f065c195886494eb198c53a4cdb90962aa266ccc0d232d015e02a805720c1329654b8abd193b070c0e28b42992324ec08289909913267c4d684db13413206812800c98eb05d40be85271849207e03c82551d7d205e40f8816888f14ac317844701c231aa121c26d0386090a173c39926be0b9a636c19908ba47ac0158c6c98e7193c32c85a298d7111c98f844097e307145f885ab2771319e0828475073222d23c7d3b510f90fe626c91bb0f1e0fe2630cc330ac2487a62cc45f257130ce2d485611ffd1206240811697e30c0c77d41f997e2485c0fc4c2382c648fc0158ba8981f217463347558a962262080c12f0201140e0a08477064b140c192427581b209d43aa81a891df10a44774c0788f63a1a477c44f10490cee19d88ee97f7282c49e810513252fce069930c97e30cf4192427b852209ea5c5cb8b139d2f46131825f21cd0b461688356976f490c1594b9d8a8615625c5c9550606262a5a9c64f0c8e195432d8362827703e409d4b458e261472536c0fd02c519a63378669186516be0c08a6c83e716bc0f94b378302337a59ac1830255220e1898882905f198c41741f985fa07e23a8c69d0ea12c5e03c9168962b148475d4af988a638ca0aac02902a92bd634e8c22855f15d415741a38aea068a578c4f316bd243e1fa890e91c7190c471436b8a560daa573c5e50ee92b6e297901880e7468c0394ad18bba3682566c0cb21c52b2e13f8ef4956700cc5a948ad8bbe22b2554c5231c2d2a9e23d91cc954b0654909471b8bbe1c6a54cc5df195d055600e8154952f0aa49c34a898a424e22541c69d19111fd63328b44827f1a7409f45778fea15da53cc29f276516fe2df934c94ef1cf42234a6d819a2fca4e2c1170236013c68749bd83124792487c03704063272479c1971bc1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1c75485589cf70ae414c8ffb1cae196432781dd22ba4f2a65cc6b712bd322e77a895c96671aec73d475397aa451a346c68d1e860fb4887468d87e60f9479f45558ea62cca198c55506624a8c4568e1f229249b40378313057a02ac05e828309f615dc6dd822b0d1a322c49043318f9e13ec2bb8e1f1cae15540ee8cb9052e1cfc0558345275e0cc40788375109e0464196804b1916250265cc5551cae387c0ee87cf0aee13ec38d90b727a632e4849862f0bba0efc2fd8f5ca1271f3c2aa8283212542de3e784fb0aee1c442aa85db0b1a313432c856b057a371c67750938aee13ec9e98cb921260efc1bf85dd2792189a849c73d1eba17ec2ee84430c4e38c404d4f5da2c6457c1fa8f72997332e42e185c714513cce2e3895c86630dbc11383309ac7358c7ae8f3303de433a6b1d0f51ac642da83ccfa312b9416e02783c49ff72b2c0ff907905713fce8f083d8924b24e44928927124224b4832893297fb42a48498ff517fa3dd27a2cf4522220fa488a4d9b819a491a2e8c25d04ca3d52162cff3058a3fec2e8905a94bf112c21045558aaa4a8c894868b0aee13ec936806d00de02ac70f801d017a038c116815d0d1a092c6458a5e8aab1554894868b0aee13ec3888d9b1b8e33f415e865920eb36742c34d9b8b124fd44714555a2521a2c27d8d9b077e14ac2aa4d9ba2521a2c27d85c70aee458c7bf914307d245b2185c02b004204620dac1b50bc60c2c3544d3b8d761ad45c84b3b852e02ac9d7804f1d1910f63328103056e34ea185ccaf009a10f48938b3b1b350b1e8a8907522320b1c185515d98e60f4c30551599b46469c36b515381a606a27fcc04f057d3fc67f883e907ea3fd27f8cff907de3fc2852cf791ea617447c145558aaa11849634831861a390c418444587d242947fc90e1222e42540b584449b0f0c3475188e31b0e1a2469e514d87b2452e23085589ecb49b462b84b09ec73d948a583f507ce3d8a8a5cf6707d2452a855c4a7074e42aa5e1c30d178602ac4185149a4da0afa8a3ceb9057544a63e789d5225144c635b8beca2531f3c51d51238d6e28aa890c6b71435446e35b8a0ca21b19cc71350ed8ac650fa6a8c4751aa128b651690cc946b0ec49fa4a2d862628b426b918e945b0c4c7d684f9146a18248a98a2d0be628e2868c397282e447a862c1df05dd3d968a78f6507de45221aec37906e63e641ae50bf88ce0e4c1fc50bb86263eb285cce19177e297254eca9d260d42d620b938ea16311f45cb83810a393b367668a6517612d4e5a9809d15310d861b0823a8c6f18dc24d4245810209126a9c5670bf24bda588cb11039e354a650cca109620ef45e150ab9be60aea5cbc47d172e4cb284ec5291c7512462489230a12f07149bf5091855a18d4347508d929e2cf44a65081a54649b40be507f87522f5283ed24d1391405634d85211b252d4e2ef828116772d4c1264a9f953e21640e18b3a992332445044fbf89ce3efa5eed0150bc6161c32c8bdc9ffb036c91c4bdda8122f727cdc6652615349611292d0889334942248f9b260937ce32d8ffc82b3008c0ac4cd98ad23362595c5331be5169e2d38b2a8c0f00943034b9581b62e525e7cbcf1b85130e2b884c29b1f14c46c741558056055257ac6a115e941e61948b5282770b8409d44c58d3e131412850778d420114023817c8113062c044477f865a1dfa2bec6790af906ae06981aaa0c301f4a014607803e181a6b0c0d91ac1003e0c3800e9c5f098c71744db89b628c282bc0d522192e560c381a6916719dc4594b6195da2e545b04c37809e30da772cee5026e0a6c15d4bcf90562f3a82ac5e10b0d414e04b804f08952b6e32d82b715b516d679d841f018a04842da504d809e0f1a823c397072a27ba7a4c0c51e91128632e8383094233ba448c89111f140ce26f8a0ca04b1ad476144dd89ba286a637c66508f6221c553810d28b9309e6378c26a037199472193c095b72b6c7fec2991d720b945ea430ba2624544185911891230ecc1d18eb922ea22427cec52d1bd603c40bc4d3ba6ca1972699c5311ff931be6998d3b16e2052c6374e7b93560c044ad4e4787623e7258ac4f31a1e39ec58a8e470746107a80cc3cb17a935766a884791ab934166828a16938b03c44e2500b851e3f5a257c4e9095d40261d893f0a00f0eac225451b8cb6193c95b8c7282b7056c803851b0cb63232803c15b0a390566015801d27be05640634fb78ace488a7d4c3fd09a92d265a48fa91f6e41e2617d1c50c5919ae3358c2e9fff196414c829b0e513ff608994589fdb42d44a14feb85720afc0878bd49fd32f6c15e4fe5860226ba7f1c2271fb9387e14c8e1e9fbb0d3c4444c2f8cda19bc6174fdba7de10ca7ecc54318a93f5e08292489f871a744364e479e76391a53ac5e514e938e63318e389f7f0f5460347758bc21dd27dcc04f02313ed6674835c9f67046c0064f9f851e2eda5a2c52116892e065c081189e4315a41bf93ca890b00bc70c8484956f42142c445c79e423e7c2e38ab69f63257c7d5c6b712b53e9e29c91369f471ad44af4fa1a5de1a9c85f93f49f3f3c843b5c6bb0ed53e76114858906423e6e2b5856d1d713e6605e82889f2f0c1c4c84f958d160c12790cf211f27176c31393f308c63ff27c8c5210a8e1562039c07300d139f673e862699cf1a1c6734f8f8d0e) (ReplayFast.packedGroup 6 0xadc0788dab28ba00c41aa826708b216cc7f8805b00ea20946cd850c8b673d1c7938f7d01b638ba1e9c5fb1eea455c8548bf3222502c6087811306de1c6c189830d0cca02c417d85b3098e12fc26492b70e720f4c73685e71c3e36dc9ea860d07b6368c14b82271846181483c45e7861a0c4c089810f0e3602c41e98e6d0e72199426384bf256e130455485e70156308c3bad0790892407a2f3c4a50bce48521e9c1130e72043c41883d507a6014615e805117a90f4e18683130226043c1b7871b016216cc4188665098e12fc95b83d70e720ee426085590a4246c470f84c905f60d7c15b8dab07a6089c75d86050bf62ff2058c10f02261c6c14180a1097e132426087750ab202c48e8477582260dbc418810f07ae47140d083b91c3e3f8c7c88ebb14da0af21dcd08f07720454028471b8e360c340878d9d0b0e4bbc3fe471b8626043c3ba871b110e0efa3bac8310eea0efc56f837f1d711dd6189871b87d64f4a258c54b0a924712224c8731df10b267b68f191e263c1479382c91be906d67c08f13036a3c9a1f5c71b09620fdc1f583f11ee111165b48f188663202443f9044836b3c7c7bc8a8f1e31044e3328113036a14ac6e385e108921dd49408e1f1a3207261168750836b044c189830d021e19940e48887057a02ac1908e1f0caa193c32c81b520de08ac0ee884f12823ccc00841c98226043c0e484e719fa163435382bf021d0726087811306ea4a6c66c90748227043c08981c9059714ac15fc4c10ab1072641081138626072417d830d021e044c2738e1f057e0af414d83bf06ea07744508197109e17ec7ba90df20e242a467d86ce857f043c08984e71c3e135c18981c905f60c341df82f506ea077494d884f0bf63dd489e9071222642a43ff895512ba0b2c84641138626072417d810f0cca044c15e93d3110e0efc1ba82bf0889044e18981c9061a0cc470f81128e3712c415fc2bf07da0f947be42bf9eea0fcc8b04113877e0d7c0ee884f0bf6044c15f895d09be253a198c10f058b2a9c4d48e4e8393240c1628e1f06260c34154833101560722198c2c51c3e0c4c186810f05520cc40e4c71b04560efc1af81dd109e17ec79981c886630adc1a28fe3163e4ebc113854301e22a220e4cf7521be44f40e4912a857f0cc415f804b045e028a162c10f09ce20840878e4f110e0c347ec83131f7e2b7c2d381e1068a213c8378b1f04560b123fec6590ad633645d482bc893f00ac1e241d983b23282222c3bf0c9e195432d835f032e4ab43fe8d630bf50ee634183d514ca0ee215fcf7322220afc89d43319ee6444489d8aff057f437412b90568227450c579410f821e0524936806d00de4a8c055801d01c631d41ba410f82920cc4089810f06260dcc1bc90eb1cae3fac39f802d045a2bb476291bd0511043e0898313057e044c96e8149021e044c189837306f21cfc15c865517363a5c76292348227127c0a48665088a43ac296837906e613ec0898d971ce205f40bb8ff925524c2c8558e96888b052424f84fb1062111456d8e12888b052424f84fb022614c44188ca10292127c27d81131bd60c34198866505f61a4c9858dc3009a2b7c74b81dd09f60e4417d82f509ae384c9e9884f088a257433488b30d1d12c67ae84b107ce0fa47bf44b19ef60fbc8b64331829212c4198882b06262c742ed91d50c922e6a58ec4b102920cc441583131ff23eb458e83bf078a0de4a1c802d07023ddc72b81e0963b0c4c5de482b829213ec0898deb04f201344d4811310560e9c5e190aa866343a40a483311b1e052413c84b10aee0efc3888dbe8963052424f84b106262c267d687539d464832258c1491b8613ea24fcb5f02910cc62968149866205242948f64829305248618330888b0dfc58442c5802247ea0a4c3310292135c2948e8708fe135c7f9414982920c4c16293d287a72c7c34e866523fa47e47ee8510858b11141e9834505890f4e34d8331164e12c45a4849f02920adc22288310cca33cc8a68f911b560f4c61742c5964e45340a48445164e0cc45a4873d16422c74679908f0cca12c40168b1f02c608ac59081150146127c15b830d026e20c4162831305ea299469e86671b561684316836f0ea6171c51485c312b91d4e302875312b918166958b3104160b2430290a518352d261988b27095611fc7f94b278a520cc258fc297275e3f8c28842c5963e0b12590ca8306de01a258fc5db0ada162a58ec73d15a11d4e34788150fb21d4a162c5db0b1619642b582c49613196432781dd279521ce43981e9169122ce40c87e7102a1f6445992e324622c9a459cb1d16422c244598b1e99e70524198852909620adc1898d86888b2b84894420b888a082c86f4b69a0e60fa48384b31a1b2442c0f48f6c85933c641648f468ea71ad45928b3116d22bf2163c65b08fe0b1675c82bc829345240a442c398a60ba20a4ce57057e0cc4a1e82b90292045414c837f0ea505261bc8f3f06620ae432d8e8709ea14a432a82c705321cfc1158e571dca19947fd885f0e5e4f4c28d81e71ec6169c39e83df12b225149338cf302920b0c1624ffb858e395c39f835c9e7f0ae432d86550c9e395c33292b69deb4f243164e7b81721d5a645ca19144614e451f42c786620d7c33282a91cae0ae47728655053239ec0f085291d1208543e781e70b4e4f4c6458379048e)) (q (ReplayFast.packedGroup 6 0x1ffa087ca3f01ea03c408792ef0d4e0e3c35b8824821f00ac2c9810e86732e9c18d8357114e28fc00e80a308463f9a090c14900e600ac15e810301e203d415c82f502420ce2164cbaf248a4002090c2f5020619a42e3812127e64bbc353838f0b2a1ad435d8d5c824304842ed8e7c82430bd409084308293423c039c073057a159c33581030232011c0278149138228fc16480430973257436a8a0b145212e46858b79168e352a25ccb7f08ea125c3d887ab0fee1edc25c86ab146e50bc10b89788dab135c20242c986ae0c6c4538ba72726450416489fa82934fcc171814909b519ae2b382bd00e6040c08c8bd900860ae417182f506731ad43348ec312be283419c8c210cd630fa19cca2b0b820ce459e8d0c8cd7170459e44db86ae0c6c1438271114e2e9c89a41bf837e1ae45718a7f16b906fe6b6891b172501ce332868900e61a6c15e8103037e1b5415c8e1f06160bd42b9865d08e61e044ae866b145222cc26d87ed191215844e08de710551e0635a85c70cd23b0c34788150f5a125c6388d2f1a6e1e0461546d58d1201cc15e81bf17b2010c15c8e1f02320bd4842804727e2387c11581e10086048451688170c1215544e086d517da085c8f746d5a1de431c0f48f5482430c2c08186690b8e148409084730b2b1ad469c8ec3241e1a3a0dfc69b0cca217a039c2bd257a1a2433281bf0ace387c08c830b03c2011c36a918700e5159e5ec83b999ee010a0dfcbd900860ae417a81bf1c3e42149f8810f808620c4516810f104906fe5ec82b905ea010c8f182bd2012391c1dc81bf039a010c5708a2d1166209440b88730ace16543f2821922624f8a138c8ef04e12aa606080810176030c9418aac952702045494a9980fa2a645544aad80ce2a4e114807d15252aa6040807d017638aa549c011109e381a547c025004e15ca546c01112812a26511840913f50bfe17f8cac848f091c1ba4a5394a62bec0438aac91df35146688d4511dd29fe0e18cc294cb38fc48a486f852e0cdc4378e1c94bf2bc40214a2f8cf2073c2d58d490e6926a682682bc8ecb1d943ec8db291df09bc5ae48df85c6406245bce1f045516c68448e1b0b6122ce4598c310cee3112459c6790cf6351a218c2f5086120c659984309057070c418873511bd1a363468aac8e533864394468d96322cbc5298b0d158e2b4c7208afa8cd720ac514410f927a28c44e089ad1446043c4bc443188621aec34644318b8e19ac34788150d661aec4598431144210244fc47ff93f624f44e089ad14461ffc4bc48b3941228844df92d912751dd65328d3c8dab0c2c36a8774821f0a4c0a0810e90ff118445b41219e5a107c9fc80c502421462286c50d20922d1243ed35d072a2daa439cc7d151a351c6ab8c451a3639045c4485f8b6a4abc79d485b9ad22e64006482b935a2704149882a9063160c82f85611add20ae4d689fb1462286450586790ac211d479c48259aee347c6278d4f171e2a4c6ad8e411909202656f83830ae51ffe04387fe8b2300bc2c880ef09a91ffe0a08fa48ffb320481147f3809604622c9c0f50a42164a3bac57323350b0e16183328e3739b45548c0d20ce3a8a389c5291d0e3b244d446c381320e84698468d9a0a28ea305cf6d22ae0fa48ad4605a316189a2f3c9dd1c02278a2d9c30b20b5164e80b93f91e590ee608a83b88a3f0ef483f450da77e3c1c7a4887c8a070fbc1fa9154898f16ec51744a38ac2164c745857e88b34ffc126442394fe1ae45ae808719310f5642d8ba5067e0d0c5fa43d38a32147c353936b08450ee68ba889086c71a6c7af42cb927a322c51189ad1416140c4e042c98732282a021c043229249b4037830d015602f40719000849749b415e420b86c6092a087c5eb1f6d010e72b810f00863d341059078857f393c1bf8c0684cb139c8cf425d8d421a6c34f8069245e297a105c2b903ce0a640ee41d9933a073c4fb41b584ca097489941758d1a3d120b1c6dd02261a741ba86f51f6a1b0a089c18103061abc3f986c680b70bec34940438086016c087852d057d016e5af804280af3b440ba404382260dbc021926500d1010e02b80430596043a02bc8210085014651383971411010e38d804300a2016c02b82bd0163196487b405780a241bc38d805b008620c4189830d021e015c0ec82bd0156387c8db865903ba161c3538b9d02c61dd202dc4a719f9015e626885f0cb215ac2518cef0579014602192d70086044c2c493f127ea15ac9ea83da8087043c38d804309ce0efa021c10f02260dbc38d8313061a12d433280b104fe09f46c193d3098e12fc26484c1256e11140288e6d0086449c2858021057a0f6c9609079203e03142268355166236ec13381b519f6016c1f48d012129010e186831302260dbc058827f1b064f4c0288e6d0e36043c2648665097e131c95b822f00860af405582c905360a6483c901f10e61c4c3538cae808739b42648057088a1304263822f0cca0adc6d183db2582031427383d30ab2148459883550a22063c133820b1e6a3c9c7be8f051eea3de402180db11dd0146186811301621994087871b062609fc13e93d3097e131c95b83d700a2142c15e81a18c1631ca028c10f099213041b7883107ae33fc0d0817f07aa0c4c6c1830d0cca12fc26392b700ae1114117835f07723e448d883d3166201442c784b50cca) (q (ReplayFast.packedGroup 6 0x71c0438fca80e701cc180885f9cae30e2418c9f514060e4c4f145e7a08e179a039c30100e62cca415c1c70fc901ce0398301104b0bd4970407386020bd413a868b287a1cfc03944ad895a3b2488e84aa903b148c85847ff8a462e5a3f6c2f9212d134e23f84d28be31a6c68c806908c21a840cf85f08f1f11743c74781a30633d2301c0db0c0519a60e38cf08c6b16ec434459381c241822c2c6b510d514361478291157d0486294847d162a0484286859286030c04123c34515c102a6054834d048e3a5226fce090bd2350a21ed1f706e90c0635a86690b0a2a5c1808e57087a171c26f897b0c4a20543c087e10ec60ab431a82a30d1d186667b84dc89bf0c0472b86690d6a10f42948585152e171c4bd8625102a1fb43f08763055a0ad431a81030d1e135c25687ff0c321df49b484de8fff221c26e47ed8b8e1e062bf86310d1e135c8cf45858d6a0c0472b8994887b27f42c28995152e171c4bd8625102a10f43f08763055a18d434782e316aa3b0a2c2c99513fa171c54b87810fda1d7c3ee843d8b0a10f41cc8b048fdb21ac15a443d9f8e404c21e478196ea298c1cc810525f10c062e383008dab071459f430186023e8a344cc5f25cd0c063c083008cd31ad41d88a2a86030ec435a8689060228ac4bd81c300862d543348ec30d1e20543ec89151f8e347421ec3991a6d0c0634483b10d6a1a2c1808c9d08790c065f08c3f06022e12344c3b10d6a1a2c36a943d00e61a2405592bd145625ec0e189fd21be0e6454287e5810e3f4236ac6b507621a2c18c811b1456327436a47d187320e54672478187720ec435a868b063228ac64e90d48e53096c57546d590d6409a355c739192a0282346c6bb19211a261d8868b00e60a5c055830b135119ae2908e4c8b8304bc3e84333853a3a7c199408d81a20232087c04b021d16fe23c8d4c877b031c2e0920d0a8a16fa1d4c3bd075242e226ec4dd13d918ce99e8ec9268d17f6298811102f916fe61285bf1e9d170629690bc85870a741a68e95149e0b0a2dad0c30b15165629485590aba139c60845938242369a25ec4bd0ab1159e23d8e371d92159a2c0c887154e11ec2738567a76a339c08b451f869a08b226fc95f132a30144e144db9f2e256a180c2a3060110f618c90d48847041431992b50d1d0ec67c98ae0874b038c12943018cde20749cb42759fda0c04183897c82434ed42da410984b20d9413a40b182122f7409080b10211048608482bd15c22e7c02188ad11821c54285410f845a1162084c1210212390c16485891f42043a1c7c04320d9043e09081091c860b24626810f09ae2d7c090410f8d160e3c0908109072202ac081873f05ea2f3c2e38c470d1e20543d6849d27850426087810927e6136a087c10927ea043c08493f302422f3c2e38b9f00860e9446f8feb057a0bd408183b107a240921d8c39107a21a2c334868f102a1eb424e8d3882130ec49f8868b02120e3e72b906c8213048408782c920aa0a8c08442c98cb215ac2b68fe882130ec409085c70b161a9c084828d173e1a2c623835d05ea0adc3478177102a04f43b786bb0d6a34ec86692fd190d04261d8858b02422e7c021868b188e2f3c2e386610572502415e82f505921a3c40a876f0f5a1dac1c78109087a108c344443d82420ec45e7858b05720af462385c705ea1a3c40a87ad0ede0e3c34f843c82130424353869f173e010c345843d0c9a1a2427684df16163a5c2a58c8e89bf13b416e8d6288471a9c72643b182420ec414a8e5728120af408484df04f2313465d872918d2108a26fc3b109b7395c6694423955238621d8c121021e2e7c02183b5074a2f5415e81091c32313409082a30242043c5cf8043076a0e945ea82bd02063fac17a8c4707222f3c2e3868f102a1dbc3d6849d071f1aec6134339a40e5002184d3910c5504860908e57173d0b8e81989ec85970c244ec41218d6a1a2c08782cb06720e3c1d8804327e20a5c0558e1f275e3a341718c4702061cfc17a85c70d7634e40908d510b290ec670f8b3a871f1cfc345831a86730b2c05582970d3a043c3459447211e04540218e19076228d42c586a71c761a2469e855c8597043c3458073173e1c5402141bf89be4c52087d43d173d01ce039810f173e3e8c8f380430d6a26bc35a83d1146625ec0a4c561145d043e5cf8073021e0486090804315c2176c67684ed0b01048602186650d0615a497788df05c61a7c5c082bc821f4274021407380e60a340a48339021e04844e081bf16fe28a45058a1908ea0e3c3d582ca871f1b2c2b18a36859727ec16593590a422bba0dfcb7f068e28a46188c1f1852322423a83991e4a158c625412180e60a6432d81211122010a090c10f0672052403982990cb606fc21186b9071e330c448887c821f0524090807305360a6432c810f06ae0c6c5d384db114e3ffc27d8577228904860a480730cb2147c2c585db0242136a1c7c357114e3f2483790d6867328fc0a4c149067212e435a91e70cd23b0c2b385c1071e28322b3cec30cd22c1457e85c7167912e635a84319fca257a1c7cb3d13f90ce60398b9f0086196c14c8890829301cc5cf81218cb20a6c14c810f956e010a039c0730292048415e81030672010c15c810f0bfa270451f82c90971043e17a80ef01e20074051802b0052043c9f982c903c2164c346884f06de) (ReplayFast.packedGroup 6 0x10c18d87490137010c04d865504961a741ab8720860f25bc4b4840912e9026e1c6809b00860c1c7518558860f1a9c183438d8136177c30242818bbe3b4c037828104a5026e3a9809a8613213c1de4057a4da3b4c03786dd01560af405e852700ad026e580809a83e7007424f409ba63a20141848847071a010c18d86910cca1d740f9809b11ea120a0f9c0ab0086199442e82bd0cb60f7c1ee80bf00420a2c04e820a8137010c1c68287109e07cc05583df07ba02fc01088b701362a321c6c04306361a4433282b7090507ce0f9838d1651211e021831b09ea0c26184884692373b4c1d2806e908f010c423831a86130c24021831b1d0e23063268fae88930d5c2248924900b2c04402484795d20af2402c321056e010c18d8665100a1a442414805808635f418d47978bc245ea36eced302f91a165288a47149a2904525906514890ef64a486bf12b50ebe00e82a1181509e615091c884374ddc4bc420184f2080411480bb0036019c349420184f20ef406082010dba1e5c14a82f50d0a0ebc7658e43099a086a3cbc29504f2030c06080bb00460bd49418d7105e10ef61de86dd84f24b7463c420184f2080442345f38b5a1a4a2d3c5a70021136e332836286130c2c1ee430787be462c1844279900a0ef413c83071b7a0bd49708c3928550c1e183827904020bd4740929311810c1e13c82f509b6178c1838f4d060a34440ef86dd0b021704017837f0b150c1e13c84db0bc6198417a8f8d1d020c1497085f309f62d7c17a8e810aee13ec18386091462171c8b845f39d120c1c304873089b708045c592dd11810c1e40b84db060e17cc3cb45c18cc2195c328856b0b8116162c28bfa8dbb34442f1858d0b0e077c026864b0dba32ba2e0c687177e170401748c19e4628a22dac69b0a4a2b122c0c687146909e661c8279077b0bd4740830484f30bd42c0891b06e63ad496e8a8504f22a5c38a88c1077909e651f8279281516062c08a8527e62a5a2c0c2f50b6a160454b8a9f25ba238c05e80bf26a12a7e983854b0a924d4254bd2dd285523e695080c682030a8408045b5a5ba0bd454285b5285623e41bc828311c523e638a88f88b6b2a143308529152e176c35486510b692a5e67b8a9727aa0f7a54bc2f506f12a16542820117152a1610092dd1451299e7518f0d07ba0e2428b4a3189f62fec2bb811b1461238e47189789463205c304905091c727ec08d8bfb014235ec49e485f91c62c042c5413f827e1bba3a3c2f5057108064028200859706742ac4207868a50aa100ca6705960bd41828a8514622aec42f92e10b8608041038b4117760b0c4c78be51742158c11d87470e8a1f6c3f8905f0bb20e442038cf715a22f0242fca67060a2a1417a92e114ce28c418282f51d6a0b2c5338abb1682070c18282f51742217c4c74a31950a299c18282cb05ea2a5c970895d038a16ac103897914621a149bc8a371382085c11d82910e8a49bca144a97950a299c18282f525c2299c18282cb05ea2a5c0e28979058628dc4e0885f90be0de254bc2cb14ce2572542c2cb14ce50aa53fc6b913011806300898e94df2f8c3624a658bda299236aca6f0daa2aaa537c1c3038e2ae2533c68126dd298e0068c81046e40da52ac94d0732253a46fc8df128207144b042c3a6f21a1c1614a358542338a517c11107664042516c4f523b5246e1a883728b03139c5af8cf70b01128e0e384a291df19dc2d4924b1d16389a251c5a90945180623a84d92735058606b860102c11f463e8943488b347f422c485f84d2172a165c85f0595237e0e39426917f15d454f4669842e19a498c480585ea36223b4c86b0d6e3242080c48702010c1e4ab830713190ebe14a8023018235c47c24097812e0ebc698421b86b2086a36ec34d117d12063b48481036d153e0d38b9e882f02642998e91100a05e20d3c4b90922091c0b38ae1241a0c04089c0430c220f8c332835f084a177460a8369082e3b4c38786dd1de2044c0d3854f08e1229e04c85e510ba2bd48c9449184ea1242433c3d910171184906413f827e1bd2402c0f11991112e664844a8fd7192490d4491848e0c04248866f8132179490684170a6602640bc85e50a264662248c2470602208426b868b03460c6460744318cae2272211c1992419091e35a8431173e171c123842287570eac46f4423884601cc2488ae08a9b14ac3f54491808619942ee8c1506d2124440390b508061a4a248cc7f0d25108e03984230a5e198c2a686b50d1612442f28e89111a0d8c433880b051e229c33786630bca3a24297856304fe22cc9128acb0ebe20142f4821326660e449a4480b8cc61794744889f06c614bc4468c0114de202c61d4867913e1a2c5338ba317be202e0a083191c41124624884230a9a1ad403986bb10ce4eac628880b1721219e4778b4f10ce3002248c0730846153435a868b1686421c2ee93ab1746085c55e8c9d0b964e84532442388463f7c2a686b518564b7c58244239fbe153435a8423123629ba211c6b5135e0a3c33785631d6e108c3af87590fba1244365491ba5be295247cc4fb104123be14792df28462aba46fd17d11f122ce2f284df84fe137a366c7830d9906fe1cb81be914f1aec345876b18a24b7c866410f821e32ba442c53911090b2e35a82ca89370e6424d4891828243ca43ec1c3048101ce0398b9e90e7)))) (q (q (ReplayFast.packedGroup 6 0x188436b46e18a22422a36bc62d13d1173e845846ba35a43f2096c51521fd039605983f121fe229426090fb220a03947e980df01c23cf410290f11bda1884370812d0fde43f4786858f0b8e173a072c0bf0166441445290fb09820fc487f80c9085a039487880e31e7a22dc23591070dae3c3487e88d10c221832235c45308d51b5e87d90ff085a02cc1f880c91cee39e46d58bd30b3b36e487e40e5816643fc0428e791cee02fc88284c107e209a4310859d080203922cecea30dae27a42ce862c916f1e8c3cfc3f124fa2b322fbc615220914563109104827312d462940b3a1fe440c22881390f3e43f41c380b31fa6037c0708f3d21e2096c37c91070f46340c93e843721f608140c640b3a20643fc22883f101661ba4376927d0f521be487880e3116d02ce88181390f3e43f41c380b31e7a038c878825b220e340c212888281671e7c87e80b321fe11441f880c91cee39e484d88bf0db21b7c37187cd0e3e1ea4234846f084a46c427e853d0a7e12d42fb8f0d220e36ac28a8de502d6422a45fc3f115991e7e87f845107e216643d187a124fa1b9c3cf90f101c2038c7e988b7959a3cf23cfd0ff0f3e3f4c21488839a2642ca3cfd0ff01be3cf4882890f216516661f890ff019211a42148fd301c216648784139a1fe440c22883f102723f4c06f80e121e2166479e909b21fe0fc406480530f461e7c93e800f0006017a37cc3f10b3243fa09cd0ff220611441f880c9017e01d409c905d00aa06443c986f90f3e1f4c2348425085a10a487d90fd236213f429e85f5896a12dc6fd9100827304e484d45999892441209cc07521fe440c22883f1027212d42cc800f00a6000479e80e321e217d487e808d046f08dc85945f580a63cf42fa873c8b330fc487f80c90db21e7c234842d085243ec87e873d07fe438c79e4139a206061c03a90ff08a20fc406481390f2651143cf84fd08d21094214888282730fc40298f3d0bea04e447343f1a1fe166488083f12209223e818885d90b243f22ccc3e321fe02fc05d8e771cf244141fa83e71e7a43ec07180df00920dfc6fd88a521e23f4c84d83db096a132425f91030c42061c82e8055111e096412d825521f2441c87385991b560ca45d8885c911f43fc228807501921b44a228425085213f4441d1b121f9217612c91f721f1216e0b792331a0d0fde1fb910490b3059c0b5908b01e24c4a06ac79f0e3203540d482731e81124645384908b9737c46f786a8892302642f2852b200e105c6984371840212449d642138522071c48a82170b96418c3eb826905ea49bc966837082f70c4c3f591d4826705ec10981328d0719f434184fa908f40bc78981e9206920161f98f5a8ffb194487b47978bc6198404c900f0ca22bd42c547758d3a4d048f547538b0618de3d986368e9f0c34970472f8d6e2642390ca630ff903fe69080fe88d7185423541c99eee072236ed2a700421b3c73d80210d9e1a74016926503911b3e34e92a300d602fc8fb825c8d831b040218983028b0514100899a8d831d3c100870315ad121633084848d0b158c08282b30eb21b2c23a8eed13bd182e187809a86730a4419c888f24450ce610b86c124d109b6136860a86670a7419c83328c170704480460792fa054e0a9894289bb137472782e2862b0c54340831c8bfb28fc1a389c08bf7034c031452783d6294a17fc20105fe2e9a281c17d02f203c47ab44a5917e21645d581c116b1120e5b793a31791112634e8a7903b634920cdc19b1b9510560e38c5a854f0a9c1ec43618cc21e5a195c1c70522085c82f941b0fae1f84937874d06c20c8a184c4f3036d0ade4bc821713810a2e2d585610b2d092e2278427102106861958ed0826f00e402f938501a6427a08aca1b0d6e285a050c0bd0515026e021809b0d3a0d5c39e80688137010c18d809b022a028409b8bcf090504de08a80a1286204dc7098dc3211e0a641bf802f009a17f209bc11500860c6c04d867d0cca0af432d8659026e0dfc95b93ca826f092c05080430636026c08a80ab00ae0af414d813705320b4415b81a1061211241dec60b0a063dac1f38f688613018418441a1882a07740d042b780860af405582d10a5a0a6432d867d0cca50e415b92b702ce213c2fd83bd08932b0456443bda1ae3da483586cf21450ade0ee872f18e5092e05080430636026c08a824b057a196c33e8665256e0ada184c30921b244e40fd8f6c86130c247ac820321950ade7028c7284970af432d867d0cca4adc29682bd00ae1994639872f109e252a050c0a100860c6c08a814681434c74021831b013604541258483077a045415b809b00860c6c24180a1008621da1c6d127109d0286055829b0cb61cf45a28a6d026e0a64116838d0cca0da439e80ab008611242ac83570e7a11842a88c11247602840ee884f0949112602180ab06ae19941b486a723a218bc2cf87390892129634285fb10b5127e8a586d6890719f41908f210c0e07721dec3bf114a4c1a1c6c66506d20a646c98b531c62474215bc2bd022b010c18d809b056e0454332867d10161b5a184c1fd04123cba08ad26d0136010c18d8115004a006c011811903ba1d2425288831525045615b80430636026c33e824b0612423c08a877486130c2c1c683bd1c3e49b402181dd06110ef6021841507b10e361858ef500860f649e48ede8497) (ReplayFast.packedGroup 6 0x43e403b8ebc800b000488190ff08a20fc4064800508d21e843738007007a022a003c0072062426c00180bd02ce05ac3704005a1fe10b400290fa800f43fc0009103213611441f880c9007605bc06a90fb000a512c0454005800643fc05f842508524ae487e400389fa000c002908b000e3f4c072c16b2135001e00080b30cb613f400285190a4a1a9c996908b0006059c84d8169206203cc95e811f052e0a6408740058006059c87f80012206114405980bd01fa065c0ae90f9065e064c87380051fa6037c0708f3d21e2426c58b83650e3e454a002c0b30006059c0cb90f901fa02f40ae832f21ce0004881819321fe1144064800521e2038c79e80530f3e3562002c0b30006059c07e80bd02ba0cbc8738079032e43e45e880012206064c13480051e7a426c0b780ed2061001687f8001220611441f880590066081474d4003a136000c7e990ff0002440c22880b307e2032405e8187000e43e4002905d01aa43ec072853d0fa61c8c0d240e58002440c05f85f481ab10b4a258908800f00048818187019206940009103030e43fc22883f10e321c8c3e687a90a7e203c35886111b82441a001d0ff0002440c22880b3019202f406f80e11e7a43c484d8053030e000c00290f906ca09645ca87190f9a21d429e81392115001607c91a88007426c06f80c920ba1d0c38e927d01c9000605983f10192000c84d833d000243ec0028f3d026e1b7c38f81a50006304407f8fd32136035484581692062012c05980f3000243ec00283f11e7a04dc36c8783000e43fc05d84fd11e243f41c38bd5022d035600090fb07e2001479e81370db21e0c00380b321fe02f407e815f11da035207fc00121f60fc40028f3d026e1b643c18007213602cc87f80bd02d60ba484590fd01fa057c27e88f0800b001c84d80b3017a037c7e9800502d605bc845903110ca03b602382a4800b000487d90ff01be3f4c00380b30006426c19e89090dca0754002813b032e304482e80ed2115001687f80df1fa6000487d89090dd61c7c07190f10166000c84d833d01920012003c00121f602cc001909b067a0fc487f80c902ce001c0b3800121f602cc001909b067a0fc40648f3d0c8204da003c0e301be43c47e9842d12121bac376871f0f522be488380ff000b3a6487c4001831e3cf406f8fd301c643c4059800321360cf41f890ff019202f411b816702d60ba484590fd000a2194227808d063e0cbc00080071aca439a11bc18f1e7a0b8484d80b300060cf40c78f3d01be3f4c07190f1046e292219ec185030643e409d905c85c3037c7e9803d807a42ca0c7d09b0166193c05e8059031e41740c188a50d2e039436f86e30e3e1ea477e816705c243f41748fd301c210dc102807312b90ba60b786cc85c343fc227859884672cdc845418f800602cc07c8d2681ab13f4174400581661964327865b1cee08bc119839c800702cc87f84b5000643ec06a8f3d270a1b6436f86e30da61c7c3d484d120ba00144de90f92116063c07e82e121350ba647890fc85c33bf4125816711da43f206ac00321f612d405983f1019202f407180df21e23f4c84d84c109a2440482e818310b640c402380d50dd21bac91e87bb0e3e26f427087432116123c0b38dbb1fed0356059864f21fe39dc4848db102ce05ac11782332116439c3bf9328800712d487f8003016a113c87e84d120ba035417482e121f20dfc05983f10176038c02483ff06ee4f6c19e42e185c2426a1cec78121cd0b8679e80e50db21b7c369871f100226f477e80e70916422a072cf3d07e22b342fd8fd301c2081206ac4d120ba22948809105096a0fc40728f3d000a1c343df85c709c5000e00184c12201000e00180d501cb02cc05d804906fe4f6c5df91f681ab000c0598f3d01ca035482e40e5a1fe426c0648183000a1c3491e87a90e3a102c7a04005a136060c25a80b307e2032459a8801137a0b04002908b1dba0d7c6b940d585c203e463d4003a13643e406a8f3d01c60ddc06a8f3d01c643c41b28259030a000c7e98075106a366a06ac18500063f4c03a84b501660fc40648053006635cc5fb86d90dbe1b4c3c9871f17a20d042d78efd0256422c0b3905d065e3722001c3f121fe032406f80e11e7a43c484d8365030a1304880840d1ae6000c06a40b3a1fe02cc2358fd30dae43ec37c80e51cee39e4229844f220e43f426584cf086e4a62072c46b1fa6039488085111e7a43fc07090f1073a145445c439d800a1be425a846b1fa6426c07085111e7a02cc1f880c909a2417410281830739035602981851ac2035237cc0e501663cac60846d781ca144479e846b1fa6426c87f80e121e202cc1f88391026e1b7c371871f0f52092c87e86f9016a454c1af836521f22dcc99b84050e7911ae84d85111e7a00cc05983f121fe2fdc36d86df0dc61b9c38f87a90b5e422c36b90fb0fde1094214846a8fdf0fc487f80c9017a23a404584692062113c42e46d78a223cf401983f117ee1b8c3d486db0dce43fc05980bd085a242412588e9111d1b3642c90308a2302cc1f890ff019202f406f8fd321361b5c87d842d0fde059c0b7816b2062422c42c851121fa13f422786cd11e11fbe06f8fd321fe1b5c87d842d01c643c41f880c912121bb43d4851508e11b5e07190f101660fc487f80bf1cee39e41bf83ff181a0f6426591051b56)) (q (ReplayFast.packedGroup 6 0x45e2404987024c3c8d84015802a440400390ff006640c401d800121fa10a40248f3d01160f8c038408b806640c401d90ff21fa10a4068808b0dda1ea46dc404987e6047a00ad0ff006640c401d80b32432001e87f8033206200ec87d88fb12123cf437486fd000e0f948808049002a041c2478004800f43fc87d88fb1e7a00cc81880b52202001c247804900090056019903101d203ac82e88c32115001e48486e90dfa034401d8007002a041a05ac9090dd21bf40688493152a0054003404981a200cc818803b08021304264910320ba036407487050dce1bec484808b020e43ec212848f00922bda059cf3d11f643ec059811f085243f405a83fd0e7902ce87f80b31e7903660199031096a13249f0905c816b03641f184031e7a02d487f40d9896a00cc81880a70a1e1324881905d03222ee48d586df159a486479e40b5a13600cc818816f021d029e1f18001016a036405340b5a2064d541f1873d096a000421284371fa6039482e807101690396019903103222ee438286e711d2426a06cc3e30a1e0fdc880408d81b23a62002c001000a2f14002837f21fe00cc8188f3d006a035c04683d9018a113488283f511560322065c42508520f040268fd2811b43fc79e80d7006640c401a800107c60ff402f91050dbe1b8c114871f0f520234064844d018d0326114800108de185452c9106811b156c01ec033206206740cc905d2136422c0b48742800b43fc019903121f600f4002817f011a3cf49c280d70dbe1c7c06484512206066484d8a8b2115032687f8f3d270a1b8c3d4805d21fa20442128f912361023606280011cb5001601e90fb21fe00040028f3d00ba43f404181d680bb4e140a1824a807b00cc81890fb21fe0004880803d20ba03a484d855b030616940b781691fa6422c0cc89070ab900fe20280c8807b2d7c84d90fb220200cc8188493006640c4629892f02d2422a019c03d0066017487d803f20ba03bc87f80f9233e465479e80cb0fe63f4a01fd0ff01fa3cf404680f12116017487d8e771cf200fc9c284530db2441c3698daf096a26f2046c05d21f600cc8808001011a0f8c1f68cf91e790236046908b01fe426c02e90fb006600f400080390dbe1c7c2d78fd300fa012c2858119022e134c6f982b8811b0234019855a811b0174019803d0efa4ca4743873f023500e601c8bf680bb023429584a90d4e013c01e837f00ba0f1c5f388c881ab17dc88340cb806644041f98acd0dc61ea436f871f019600f42348451089e440c87e88ed026e422a046c0330ab901761bf8033220200f400080e701de03c482e908b031201747e9850b21fe018c06a81270e1a1ea404680a780e23cf2046c03d21fe000428580332202035c1f9813880c70f8c1ff8f3d01ae04e43d1927d03ce018a02ec0ef20ba03c4845837f011a0ffc79e910521fe039402e408d81de4174078908b0312039c019910101aa049c91e871d026d00ce01e8e771cf203b4019808d21f6013c253837f1f720e1467780f30a56178453b94110ad2327a046d0ff006600045be8f3d007e114422791030a1e43f2019c08d000200f45be8f3d01da3f4c01980cb07c60ff402f90ff21f61b8c93e80f90f52029c23890f10c220a22046c0ed1fa600045be8f3d045e43fc04683e307fa088421690fa811b023487e90ff000200f45be8f3d0e7a143c273910308a200fc61b90fa811b43fc117800116fa3cf40768fd3006602cc04640ed800200f4285852b277a03b427984e7094e0872076c001007a142c29593bd1cf237fc08d403f807a03e49c28143102100f60b3803f1fa6012c0b9909b2116060407690fb21fe036c0d2871d24fa4e1401e8f3c8273109421b859c807f00fc07690fa821f032c566810f0dbe440c38f8d9881db14b42ae88a5241902d687f8f3d07e61324880405d831200cc06583f5023e2b3421284290db21b8c87e81d50f52472c27e92b918b211347339106807f00fc066909a807f000401f910101da417402e81671e7a426c05a874281db00fc8808167000203bc94f910316fa3cf484d8187034a02d6076871c807f000401f80b521160fb456686df0e3e04de2d7909a816b2df479e403fa13604dc82e803f02ce02d4212808b0dd61c7c0d28187030a440c87c84d1033502d684d807f007e059c000813901161b9437587830e3e069405a8187030a440c87c8461255623cc62090fd20d21f5209bc03f02ce04dc375808b084a04e6215935521f904de0b3871f0e86426a08fcacd019632d2087c0db00662b3436d86df0dce1c7c0458ee30b5e10942e7410981b61e8c93e91f1216503fe79e80fd808e00f207cc001084a10b42858fd281db49f495f910481bf176c9d284651f5a33b206ac4b5096e0f64230910281934e1437187a90dbe1ef4270824b096a1cf487e40b387ea4412053c42d0dd2220a01ec00100cd001e2168778800b1004000806e800701fc9528173014e3c046e6850a800300147e980df1e7a014c07090f10002440c84d818721fe000c22880b307e2032405e803d21ce001c11782050bf6042436c86df0dc643e438f87a9034206a4407908b04d621d201ec053030e114403c8255162e207c301871f24fa06a413985fa800f00147e980df1e7a014c07090f10002440c84d818721fe114405986590c9e196c0648e77037608ac3c083292116) (q (ReplayFast.packedGroup 6 0x3a3452b400f99c2140c08d8bfb06621c845b3400b800e0aac00580130b124b5c32c82b9060a003c00a83048027002c1558012802b0a241bc401385fe2f14007c0e306f1002e005800f0b124fd42b681de801f002c1da84031b3a161c97783c90b820782005ced30e2a0ec415580010016019c5e2858d25ae1a9c71d8047064237ac5fd800d204e149c821400b81c607b457d83ff26aa38ca003d3f1076a019c0718e5e8003000484d4005865a08b2000d0ff007e3f4c00990fb000200142128df9009a027c005800721fa39e41bf80cb1b420f0a002c03f1fa6002c00280530075001600290ff01b6001c87e8455030e01ec00a800f0da21c642054015807e3f4c00990fb009a002c019801520ba00d4883825b007a43c201ac37f14b64f242648d78802b001487f80db030e00d48788039007a441c00a923d0e3a102a00ac0332062004c87d800b002900f601f8fd3002643ec0268e771cf20984873843f234100e6019903101d2004c87d800521fe036c00390fd08aa061c23687a30f4a48f438f8d07024a37dc0d484b5058244041af83411bf64d2c87c4035806640c400990fb0016001487f80db000e43f422a818700f61ca4883812d08da1e8c91e80159a0e12d47704013801600fc7e990ff000e43f402e803a8017001487f80db000e43f422a803320620f8c00590fb00820df4213805d08d23cf43d184010f123714880400b87c600fc7e9800521fe061c019903100020ffc79e800b00c6059c6fc400b806a2fdc93f8efc800b001c87e8005089e43fa002c0052202002c1fb8f3d007e00f47e9400b8026441c02490f9030a440c00390fd00f600cc818800100163cf401a80d317ee020c36f8bd10e3e0052005c0332062440c00991070002012487c80450016022c5e88cdf0332422c0b480eb030a001488090ff007e169402f8fd280170014880800721fa00cc81880550016417487f803f1fa600e487d8493084e01c2045d1030026441c232804921f200cc8188001007e3f4c03e808b02d2422c0cc80c68117061400390fd00f648da009c013007e3f4a041c0530105004e002910100260fdc01e8f3c8027012487c8267030a001c87e807b006640c40098f3d00a600d406980838e762fda009c01300bf43ec01cc3ff2545004e02490f904ce06140029101000e43f403d80332062124c01c8f3d00260154005905d00be3f4c01e8071084e43fa038c00721fa0df4019903100820e6c3c2878b0f061bfc207810709fa059c0b492c32115017e2158bf88027001c87e807b000a440402490f9030a099c01c8f3d006640c4009803d1fa60334215938d252d004e0029101009243e4009804581b643fa009c00721fa01ec0c2826700723cf41be80332062124c0208ebf252e37f437e878924be1c641cd842508563f4c0228de319c2059c117808d152a43c400991a1043e439a01cc05307da034c39d80388093440c01f8fd3000201f40cf8a68807b0f8c9514005800a440a01dd2a31e79005601e8cde800b001c87e88a521f643fc002840100ba3cf2002c0330982229423083d9071222740024007806640c484d8015000e3f4a00ac015087610e473b8e790d51005622d8049002a00cc01d8f3d1bc6154c9558176807743fc01d90fb270a1b7c38f80492136036c0418001007a031a024d09b21fe036c01d90fb2206061c02481a50352059c6f18f3d07d204247494049807643ec00a871d0e3249f402493851e7a100439e4049802a1b4c26080d9220500ee01990310076017c7e9403b802a01340008437013a47fc1c08e790a5a085493c4015806601c47e98015008a00ec87d843707fe012201dc08b00e23f4c00a80450076422c88080332062000404e8437200a43fc87d83e50926029c27084b50009029e019903101d61ee437d80b5152900560539103080e005487f40a7814e01c47e980332062440421b90fb0926010487f83e5084a00ec84580eb2166032454a87010f1a44142bd839e819300cc81880b582d2426a059c1c71541029e01990311e0e43ec22e803b211601c47e99101014e0084022841d1e7a13f41f68b372135029e78390fb00e23f4c000809d0117059c84d80332062440401d908b01d606042d290fe807700ec881808b02ce23b401588ea811743fc88080711fa600ec881845d0a264aec87d80332062124c020808b20ba3ff484d408b8076440c0cc851308ba020c00080f7154a31ec14e8f0105e100ee87f80711fa6440420380332062022c84d8187070e036c0d2871d0e4648f43d48df720ba065405990fb086e029c407803b083d02ce06d8187034a1c8c3d48083080e00041f2880f0076031a045c0711fa6101c87f8015008a44042288083006640c400081671bc6109421b90fb0082124c1f2808b08d21e8c91e87890f7637dc1cd839f09ca41741bd824708b60f845df8d54811743fc06d909a802b3cf406b801480e300cc818805f800e426a01fc0332062001e0b78006802b440487e803320623cf401a90ff07e6114445c803b002a43ec249803e807743f422f80d4802b440487f8f3d07e611440199031006a017c37187a908d2109495c84fd1e7a440487f83f3006640c401a805f0db21b4c6fb905d002a1b8c3d484510192441200ac03320620654119909a800f00cc818803b000e005405380711e7a06c408f4071800e) (ReplayFast.packedGroup 6 0x1d643fb926f24821ab463140e3a09e0fa482540df93c6070c4b340db8d0213da06cc47d0a46147421a881c81af39bc27a89c481a30c7486240cda5fe1262065c2b505660804064c28f135900e69ce899501923f7c4c9803912fa4b7453f40c981a2261c4ca89851fc23e4c4c580cd131a032c4c480c901ae260c27c834516be250c00989611f12248c2d587e481af447c9818c3281a3035c4c28cf701a1035e7ef899301ab13d441040d1930626547c9898b019a3f7c4c689930ce2158461985a90fae03243f18a2d0b2e25f40e78942819b3f7c4c98749019a13d44c340cd93163f7c4c987490cfa13bc9b989891306250c2e186008197262c7ef89930556260c61987d70fc616a427789430d7226048ed897d1aa6263a064ca7f132902d6295888c814f27844f3840913b502564e486b9141902364af894d12a622144ac408b98aa2862041ca89146d002e0218b9e80030b04100914f1ece45447f7912500020fcc005407193f6429c49e4065869e0dd2031c6610fd1017659c8ab11536071c5614051994a2c945c281c117c1005e2ee8051002e1494425841b11d60174940401391be004a02fc6b914550176323833680a70c741754051802e0144289884a80a3177400b841b083214940288ed51952151c4818cdf01c220846fd944c80a31a6c75683d2802f177473185dd261219145b680510a4a177400b8c6a80a31774292869b00a601440ad86a90032094c126809519be18aa028c0530bba149434d851308321aa43238019191a0cdc6f0809500a1014e42585250d361774756851680a3177412940498ce611d445a403d808614a427991ed242900161278179044a001201ac20105ea012401a89ad1dda1a648c787c323aa19f44d789a11336135c4cf864b0cce269c23a803d226e46ec35b853b0f621eac4d587910fce1edc25d8c4d134a16a42b0882d07f20fec0b08596807b0e441cb8393134a501c4ce4035809200f417a8035127a3bb434c87c323aa19f449f8931125624bc49b8051126a23bc49c4051807a012401a893d05ea4754028805f0cfa24fc35b8f871275014601e803505ea012449e86991256475433e89371dda24c432587c3125e24fc49693f70f621adc3ee893b1866313449a403585ea01440298eed0d321f0c8ea867d0c9600d44ed89f713fa27c44f7805d0d6e31344fc405d93ea16a4434403580a60bd48ea86490a562b1402982f523aa192c8c784d70cfa1f0c776803d00ba00d414780631f0e25dc5048a17176e071c82a8a2680c7014c17a87c323aa19f434c8eed2242018c35b8a3280c7446c30886c10c6a2c0435b901d145500d64ca80350e5d017602982f523aa19f434c803d00863e1c43b405380a2012417a89fb0a5600fc02e82b90caa1adc6df8a3a80a3014c028804905ea0bfc9708a3b0d6e0172028c05300a2177c77682f523aa19f434c860480a3014c02f82f523aa199c8c784d70cfa1f0c34c8eed084a1b0408a83bf00c60144510852114cd01460318a0900a23e9c51e4063884a119c8919047098e458202fc2f523aa19f434c8eed0bc6217a029c04905ea014c4bc8eed0d321f0c8ea867d12f625b44b3896b0c9625cc9fb87b10d6e1f744bb8c33189a25c2029c087084a012417a805d0d6e1ae402f805312ba25247768699231e1f0c4a8804309ae253c7cf894280a7017435c86b7084a012401e82f505f2018c17f89930e8e0a6402980650e720de2032cfd103ea3f12031c425007a080417a8eed0d321f0c8ea867d00ca010c4e887031392018c43b4065884a26344c389831322018e1c985b70d562c047fa405f809200f417a806305f2070c02f91d50c96504c4c58c4d1321018e4ae895b12921f0c8ea867d0d561f3c32589430236237c62692850019017e02482f505fe264c4298043057228a432c829905362ada02ec04912be0bf417c8a3f05ea1a644ca804313b101565fd8fb280a708040ee4049840212e2023c3e71e1d00f6023803d05fd00461008010808f202c296820105ea0dcc1bc8b5f21d648340cf80c701c205e42608045833e1d0201fc20104ea2d344c9403d85ea3bb434c8b0880774a8c2814039932a0b0448180390d3a19244bf937323aa0d1c41d876d0d2900e632f8368806b08044be8153040200d413a8992806b14ac10082f51f5a209401a898b01be156201ac97d131a078c4a188df270100ce299809902662bb2008c2f70c0d003e00786bb0021004e4b8898b03822552008c00f19820c7418280110daa4352008c48d001f0a1c138821b060a328a005ca731565001e7c982ab076215541e883b10556205c003800b0c12003a005c00b000e19849ea860d06aa1cc40f188cf0d0e1a9c25e81f0801f003c0088f8303f64392008c20903fa3cda007d13f1ec2080c869400b8556001c68890f70ad2077c1d88555102e18241aa400785560ec4003800b010201f4801822900fa020490480111161002e1ff800b055619842c4858d27ea4b5c32b86510cb2192c2b5856d0d4e38ec007928d063a0c6c0238b7d17b612140978e8d05ba4ebc59682f2801f16343538e3b0e2a4b5c67082ab07624fd42c4856d0016001c007806716fa0074190831902fa2fec14483750a3e0d441a6872102ba182440b900d14c1003e2b6856b0cb20ec405e80bf00ca038c113841f06ea003c72b82c9057a))))) (q (q (q (ReplayFast.packedGroup 6 0x284c5088133142d051e155813a828b07140e08b62827720fc09d41438662110c0ec413ba31e0bd4189803923b6268409d88cb0ebe1f9c50989df0b6e286c6a98a148277463c5af893102060c4c01c8105028e27fa09cc1c507320ac43af87610fba1d4a09bd0810d4e246a099c1cf0cf2158445e87d70fc60a2a092c6f120ee1b3a08cc3dd005a0782088c6dd182d03b672b8bd681cb1ad430c902481bf213c04340d5834e479a046d013010d016606a805913621ae44e14059810e037c4dc89c30d6e26fc07289bb011a13e458d82ab0ab60d1443f8997006a258c02c820e811b037c4dc80e5137616ac0538043007202340e289b51d1e43443f089b70ec63d343f68311132d039606f89b9217632ac01c808d014e3bb40e289b50b8643444db408d811a26e406fcf93137e1adc4e1408d811a03564e086b51385023601c89c30d7226c427a8a2d0e92265c4dd80870ac21fb40e285ab1afd004600880d512ea158c05385dd12d20e5404685750552021c46f85c30afe1f7c3d9935501be25b43c38db7077e0c1c86d40df92d2029c25a93f712d613d4389874907120f7206aceed0c0a004401a865f0552029c33e87491f5e135c4b58397010e237c2e192630e4a222c5e58962811b0aa4295852d0a52148482389691242222c4b5896f19ba1ec43ee8c3312e61d2477684d712f60c1c4b6853904450046154808d05ea4b84008408d8cbe037c29484f5011a4c8c32984ab18ae021c0e286ee811b14a42ba80d509ea0aa404640df8cbe15d415480df264614b407280e781322384385817c81cb15d40539047077e420438340df810e15d405380df077e411c58340df810e170c32f852b111a071406f829120c6281c0e283970e49037e4da8927072e036608281c5056a0b4c31b8760814f279c3ae80a70bd203642ef862681b71a6c9278d0881b303b44b380a7010e4f4c2ba81c313da17e44f2867d1f5a0bd4426804325ba00e44cd828f28364dc43b8814b13661a7406c40a793da210c06d85df1f2627b44f1808727a6197c0218039038a029c4d9869d25ba2f2c436899b1256277414786750d09029e9e9865f01b6177c1b18f9313c6021c0218039038a05141488dd52836101c053839115a1036e7c989e30ac627b404393d312ce037c42680430072051465389b30d3a4b744cd828f01ce506c4f2867d01b3197c1b48faf0bcd035e94383e30bcd023646084ac810f41e4046894f010e135c099894d024e00e408c8955239e199c33e867f0d02255c4a889450ac20a3c6338b5f123d02367d89079010e135c099894d024e00e408c89550e92255c06b82ab09ee036c4a8918f0c9a19244a2808d05ea4f5c517828f11b2042c96280130722506c4ac40d78232255404384d70e92255c099894d129616a461987d70fc6035c4a88959221a257a06bc119010e135c09982be810f41e406c80e502322554099894d010e253c23a941512b1021e83c80870206051a046c1270232255406b808c81cb257c83c80870206049c07281471175039607289510ce63ec483c865f010e040c099894d024e00e408c8955006a051c70a894f128e4d6423a82910f561ed436587630af24802072ceed20f1021e83c8035026604644aa808714aa253c24e87b50ec6049c01c88cb128a4b744194087810e051c83c4087824e021c17a803f01ca049408c8955024e021c01f82f501ca3eb44ab856109e2254401c8201128a0a3c099894f14aa01244af40e5824e021c01f82f502663eb44a58127007208044a2828f007e253408c895512ae158461985a905ce1f844a78763197213d4159895b00262d7c06b40879f462574099894d024e039408d808709ea3ec4093811912aa035c3a48956810f049c08d8119123e253401c89551282004c95e80871f9e13cc253894b072a21ca072cfa312ba197c093803902322554088894112be1adc4ad8e1501ca251a088c8331f4625740998127007204644aa8111129e2954924828f027504462988111026e50147d841378d3e33ac03384f50e2104ce419895f1f46257409986b712b604e409b894082774b744a241398cbe17742959281128e247c2da836b25ea254c9b9889f02820a0435741379f46257432f86b712b617742959281128e049c01c811912aa00d4072c0e512b104ce08c895502660abc4a38127128225642b185330072084c01a83390bd2184c76a895a826702644568fb0825b3bb430540f381e63eb2093d0790f9e20ca092c4f3231d047e29682148233257c7c98faa81b33bb44a840d781ae215c4a840d78bbe03644af408d811a257c06b80d9884a19dc01c85750cbe1ae44a484f50a5228b467b92810a1a252c256847318c1035e2ba80131282109401c894f14aa22ec9b08414811b10944af8039123e19dc2b085750bbe25644a080130bf24db4251808d129e252c06b84f901b2343a087c03501c9042634d8774820f0c0c13640f98cc603e207fc3711f2903f60b1837881f31a6c38d40a9a79e0d3405483750b2a0a22079c30f19563bb404d40ef8d361b7466540ed9f26278a075c47b110e139c5538b0b1a2e1352074c5c321a1039e2d587351d16354a067c34d03fe0b0a020c1c70ac60a4410b9201225a506c3af875900820d243fb926f0c3608ec2ea85d917de033c0b6842b04ce115c0c5925881cb0a440e392010ebe) (ReplayFast.packedGroup 6 0x39a46e8403d800a1ad44724005807a001441b40759f2621da01ec6b910a90016002806709f213d402180750a5a00ec03d8079007a1a7445486f30e124d0c0844075800a019c27c804300ea00e403384f90086135c32f836d06c620a4711884080eb001403384f5107900f61b68b9a800b0244485866100ea01dc03d8363120a04043e480050a0e141447e84790a6a14a401e88ff0fd603aa080c09112163e4c48b891100f601e43fc8142812301d44888dd10ff61fe43bb8091000a235c7e188fc80eb1a9c34f891100f601d403c8893123a040448582151f2622bc48b8e2d04de41ea080c91d112624446e887fb0e9a040445785df0231040603a807910f9024603b80790e960c9c46282931cae2332002c00510e201dc03d80750e2e1f240b88e03118a136c48240059222045c4628113021614b4080890b1ba21fec3bb874b11ae247435b89170bbe09fc0028091241a1ccc31541019f26040448b41178226042c296807b00ea199452f88a7123a23f447b891102b61e642198399241a242c0cf821503a247ac4544113923a046448888af1126045c4628665123a297c47e815b0fae059c7c9890b241a070c7e0811311ed056e03b807b00f21f043f88e031c5a374448289171216176c1b1411780ea01e40e081170e8a090208bc11712163e4c48b807b00f21fc40a1ce2d1239045e03a80791c21042e1ba8269021622bc488891d1126045c4858f9302331adc48b411780ea01e40e18dd11c6a08f2085c3730216231418688cd14be23f448e889300f601d403c8e0f114e245c47b89111c5a16c43fc88490f3a4a4c21983991215042e2968079123a042c46b869d022e383c10a89171126242c2de81c514ca244208bc10b11ae0dcc17a837504d201dc03d807500f222bc44981c10472072c3a2863b051a1f049b38905156a1422085c37504d201d403c874b0ee60d24085823f115d042e3a587730fee01e448e807b1c1e245c716891082031adc48e40d18b8e080434790910c6235fa029c03924d20162025d117221e0fbc7a1400799fe0de2000c16102861a1c23d866302d60004012807d151e131432e400182d6012c0688897074611ec5178007021634cc0b7815b0d0e0804331802f0002481c40d831d0d3e3bec37b400188f6012c0688a2f112e0e8c003810b005e05ac699816f09d230640b0815b02861a1c1008663022e3ea444c83cd07fe4d5408091fd063a014c0f3811906b2333c2c985ad000104662ff824c822f012c0688d3302de056c0a1868709a23e2a080c69d02d201a45968b7c81a3012c003816f09d230640a1868708f614a42558ec90746034408b8d8902322974080816d0ae2406c54c41198d0e1a7434d93bf00d2335c16b8fa88203056c60c816102861a1c23d866314ba04640af400789d230640b081430d0e11ec3319459020212bc7c793d70d4e1a841d98007048a38e40af416f809613a460c816102861a1c23d866302d605bc52e817d28b204049eb86a702bd05f60b7816b02c2050c52e804b1cae1c9c2748b5e82df395c02584e91832050c343847b0d3e194434d86a1048a3c6c2558ec9277e045c0348ceb06a223e20b5c3d10097012c44340ad8d0e198c4048a5c8097058402585e50589012e0b0815b02861a1c23d866302d605bc00f8021015a012c1288caf098a4ea42b985a11abe0bcc28f831c82eb45948b783e91f0105be7278161094e0dfc41083c282db11ec3318a5d1d9a236c068416b848a050c343820108f6198c0978e4f094e013c035816907063b34606855a82d31a6c68c86f7114201a20b1c52f20a50586294821509ce461208bc0d1022d057e2b9801f08b1056e2758687239d050e7278aa7053e0a840a1807d005e0e8c1d3865507520a5423d84e70a522d7c2564143954e0a8414e829508f6139c3aa88871fb23d3c08b41198bbe41b2035d2a3074a01aa080c3a3095d001e276936307a20344080889f000e3dba068c0d11cae0462068c10d025e1a1c77684871f520ffc011802907a20a8401580d10cca3ae400389a90c1e3b542f9827881a304bc15080290d0e034208cc26502350436015801d004600a4343811920b6412440185910be2043409786870542198c243852f0ace1684179801d00da050c06f836f24a60c720a1c487054208042c086f70b41046600e806d090e0a8434382010cc204642c086f700c607c208cc661003a04bc150802b004600a43438119023634b41db859119b217c42504119861e3e4c1c74115a5220de204ec77d0c65019e8cf8b5f0e92463c189811b00ce20840438115096a0bd48ed931d0e7a0f7c08c8b0107ba02fc010809d02b600e40538175039e4f9c0a1415b8bde00e405389f7134e2814147839309b24922033c55d022a12d40ad85211956156c6088067004236120adc115096a156c655887e82a707ac784414b8e4a01620a3c11b02773b4c2814115822a021a099c689283904563a481150276052c0a38b5f231e0c4c8ed80391262284c4f88a11026616ac456882b12d904567c98147022904ee694813a829704ec5af91db02a6078c0a54153a39e192c1d690f71f11052e8c7813b16be0c4c0a58153036e012c2404153828e2d7c8c7831323b6046c01c89a11262284c50889ff039e0714082902082973b4c5af814b009a0e320a5ced3080a04ea099c0391342)) (q (ReplayFast.packedGroup 6 0x477c1ed83d90b1e12d425f84c1000a02643fa8dab0096203406480cb20e60fbc78b40cb81ba0fbc065819102e9037602185d11ea206cc7128e831e39032e1f7912f265e420a064c09d22c1001605c8043014a477c1ec84c1097e12d41ed858f01220b5c16a830f052a199416080c311ba34d46d5880d019200149928412800b001431682fb088a05d4895913d1eea444c0c884510366037496940c987d20f9c2228f47036a3d4c0d98e251d063c7a061c70707ce1a4a052c0a5263a0fac05283d9018a1cf40348091061e4cec33284fb01862ffc6e584308187024418780a509f60f64061873d00d20f7499d82950cca0bcc2d081db058d029699d82950172132425f82f301920f5c60b80a481931994736806903e102e6048830f00860fac936928c814b0a5433284c911ba166c9a240a389a213242ab409d8b8e00f204cc58f05821a743ab80db182e02e437882d70dea1b1c12b8ee90d5e38940d681b3045a1bca048d33b01224a8c03780bf07b60f6404c827700930a543328e3d00920baa04cc0bf170e0972048c2011ec502361cc81c5006a04e431c863b0b064c0c24d408b834e3aca041c1c501d101ee35c8a2480f3170c2d48b1280e30a3c540406b817e2a8a032c4f900cd015627a8066809313342d04041869e053c032817702f2394c8d28334807b00f402080310092020c080897900e201ac5fd811b11c6015405f80a301c2108400f903b2056089c118903880d703ac01e804100620124294806b020201c404189fb146e28a410d856321323f3495e809080d7461c016802b004211fc43d4049807a00e44ea8a3b1f2628a403c89d514763e4c5148521007a00e4018893d008227ec5e689d7146e214c9b68a0b08fa048466d878f0a8a151ca0f91c5013a13cc053837906ea0e5417a834d0192506a018c0eb008227ec514803100920e5467b89ea809300c4035810314522f344eb804113f628dc01e803910a6012423e8eaf02a201ec09e815700b219a44bc8cff000e0dd417a833a80f70124018847d00821ffc1c3941e809300c4296804113f6288c041804902f2021421987990bae1f0450c8c8b22e501260208083144600c40358a29179a275c4fd8a37007a04f40b980490f8a1f1c3ed879b0fee417c918842f0ba6086c30a88ad147501260208083144627ec51b91790a0a11e429a808a806301ac0818a290a5a01044fd8a3714160e64018808502f204f40248a2319ba474c9f640498a5a00c40428179145201044fd8a0b073200f40358103146e158c01c8157147e0164148804901962862018c06b008200f499f904d145227ec505839902062f340b3803900f60554a068f57023a3ef477f8fcb006207140d5407b93f6288c0418fdb19b901ae51b8a290ac614b402089fb1bd605dc042813d00d6023404c8a0b07320294511808300f5029602c8a3f014a032e2a1920c814b282c01e8039052214b450c84750ce62bbc79240998a5a05dc09e8deb010a01044fd85d70122286404c85412855026651b89fb1446020c23c84331c1645e2046c52d02ee04f46f58085008227ec51b869d215a288c041807b14162364a15407b873239249f6406b8a5a05dc09e8a37145201044fd803d007225e433482af00b101060028bcd13ae28dc01e803910a20104035897901d628a404682af00f5023601e8039179a275c020806b12f228dc514821b055e032c02c82b70ebe1d64148834924de08ec82c832280d714ac6cf85e50f2e02642488e9104fe20ec7ce805b1136112a020c52b007a00e4020806b00b21a741b08a29011a223453a811b0211023651b806b00b21a741b08a290ac6010401e803912f2086c065875f0fba1fdc046844714760bec2a6811b0c3e40b2035c06b12f228fc0528a291f26502a052ca37007a043c01c406b808214ac01e80390bca01ac08d80a50d360d8c10a810a814b24f401e80391446050405282150d52042e514810980f2377a052c89f1bb101ae2f28041127a0eac53a9255113e288c0a08dd90d5e058c0354041927a28dc01e803910a2040c5fd9305061228a40528059008225e42f2917d14ea49541728a2300d62242052c03d17f64eaca15409187220e5425989ea80830014020407b80b2010601a804080f307144ae40778b564d6a019c103006500f651f93b100f2049c01e89fb01d628a4103897900ee01ec0e18a0b00e228dc4bc82b7285a3f0201eca3f2816010c03c8059147e305451187151452029401e8091141611dc51b8e570ac60adc4d6867522124322052c043182a288c49e80a502123064505847700f201640a085fd064a14d4276938e814b3054511807900b224f40a08a3f1432322c8e187cb0eee0294084ce57135901e6a158e1701d628a4093810112f2070c03b8a0b13f60e6451f86b913ae01ec0388a370ac63f0484c87df080e020c3d98db70a4201e2080d42b147e1ae41a289d681d73e4ca154091813219941b48af5100d01ee021812712f227ec0e18a3700ee14b45058fc10fbe1ecc5aa807994322bbc9ac4077947e1ae41dc89d6807b28fc52f93b0800b001435e800501d601e400285c7007a01dc35a8912807b03ac002803d00f600f400286b51cae024446381c5000a1ad444a40eb9f2603aa048c0eb1f260242075c0050d6a1aec48c409180f2001203dc1a700f31ad44864077922a) (q (ReplayFast.packedGroup 6 0x22c32f8665007e0f8c028863f063a0c641b785c7002e391440a88190eb61cdc049804b018e014c1e783328127197c332831d06de3b3c18c82c100a20b6c09a8e85003a098c8d98e6b1b5a034c6c640418cc6018c32f866507c61a9435180a101260c641b785c7002e391440c87370082046c2e582cb0097197c3328319058200fc134863f0c8e38341798165039a084404340418cbe199418c801710321cdc40a875b0b8e391416080a106de00fc13486a50c7e191c33180410096503c0ca8e0d05e60734043805302ca0842025c65f0cca171c050803f0cc20c040a68bb50095024e32f8665007e02462e38ec08117197c045827d007a199433080250b8e39aa045c65f0cca00fc330831d1d822b9401e4051815a014435280a280a302440458051012618fc32382ef06de4d12048c08b039a0b04028835f096a09a432f809106de0b6c04c8ecf1c8a38340c2803d010e04ac00b923d10321c7439b91530421026632f809c8123197c04e8ec08117014404886610116018a048c65f0cca0c6433086650032197c04840518132014400c86650cbe0c1405540518142199432f8317060a198472a84a500ba0d6c02883431d61028676b80a08133026410080ab8126198432f866507a20bec9e640938126198432f85ad0156024c32f8609102e3bca056c65f0cca00fa055c0930b8e182477991770cc2199405585f90bd635ac5f5854f002e20543ec807712b502ae32f90cc814b086c6ef409980321984332801311a5024e32f803d0b8e39ac00c86610cca0092048ce55004a086a031c65f0079013e33086650097004c73540498ffa047a017c0ff060100ae37b876d01dd00a635c89cc804b1ad4028401f8d6a31c200bcb9f15c20d147c9801f002e171c10086b5004a139c27680030602014478a8029241a150c2a4854b09623d3c8e3862901261cca014c11b10d640ba012c82116be01ca00fc0e5004a08042e3801f0d6a1a3c336874f17ae03440e28b0e804b08042e3801f0d6a0394347866d16f603b40e380d0803f3e4c8f34017973e1aec35a8a3d053a326c9b48e95069a1a7435a801701ca1a1c7c98025003e0bcc26e82e301ee198c23d8aa72756517405640178b8e080435a868f0cce0a749b48e95069a0094179801718a500967078a4e802f033c1868f9326d20d3434e8201025e383c0288301002e0da49618e65253e483200fcb550cd64b0c1798345149d000e001804328663972002d26d104d000e012801f000a0dfc14a80430092000c6b8802f009e0af2001c00506fe010c14a933b0006007c012802b00960f6c62b802905e60bb42cd830f105e0dfc1ed80431aea013c946402b80920dfc0018c5700524cec14a80430cca4b1c8ac91df009e00ac176404986fe000c62b802926760a540218023003a01249638b0123be0bcc2cd8f031ae90126001837f26760a5402180490097477c1eb886280930dfc0018c57005219945d98023052a0f6c2b48c6f03e500a699d82950086080437b80db05e6477c1ed83d9096a0262012c00500060dfc99d8295008619940128029025e03ec963873d0cba477c034402998ae080403184cd02d21fd2012c6510cae0014001837f26760a540218665004a4b1c58093c900c6477c2d0856916ee41241878ed520d900963288657003e00141bf933b052a010c332812f0262132401283db005235c416b9327009e0aea014c4c9000a007c0978131004a0dfc1ed8569052a199432b86510b42315c99d8043009200a474e800100963ae4946404b98d22a4a014ce9d0086416c946402580060dfc14a804323be0f5c8d381df009e3a7494682f0803f001462b800306fe4cec14a80430cca007c0128029009619442b881b91c3206f41ee83db1816384c05f80c523be000498f828505e20c3c2d3884f1281012e0148c5706fe4cec14a86650402012c03184cd02d21972031d2c7018a04d2025c37f26760a54021806307b60f640ed84b505de02640254063803e000c1bf933b052a010c22d91df00d20bcc17681db061e0f7401e8a5d01620f12025c029004a007c1bf933b052a0f6c1ec81db1c720bbc1e2830f016200f2001c37f052a010c001806300964ebc07885010149018e03184631c861a741bf829509860f7404880f914ba06f4709886e812300a400f83ba80c7007c34e837f052a19941ed83d914f2076c23d84cd26fa0f1418793f3071d000e1bf933b0cca000c05f83db07b21124000869d052a010c332804b0122018c1d7400386fe010c00180c506a64d3c0ac82250095000ea198295008602ac0528295066e22241bf94331c8619941c7804f01e2177c017844904a2000c1ee40aba8660dfc14a8e43044a010c02580ab1d720e3c5ed85b3021a177c9f9885e8157010c052d28d0575024602180f50a022f1a025ce43005e3fe4027802ba8664a32002c005005a00ac14a8027071200843328387009601a4766838b17d20f7c05f806f1d46368c34083eb276e13ea025c005004208040368f63070e00b414a866505b20b546d1869d0391001602180a5000a01bc93680ab1659001605c8091014a010c14a8665000a02fc59683db07b21a7425f84c11b56010c18782df20d9001605280431ae20014780846301220c3c34e80430cca0e3c31691d1264a1aa2002c0b90122029416b82d5061e0a5402186650582) (ReplayFast.packedGroup 6 0x4302012c6b5004a2e345cf81a71cae2e7c0d380250b8e080400b88150c4a263a012cb9f034e005c40a87d90b8e15d448a8e570049008e33685be80430e4c05340078092001c0328046800f001c033852d2102029c3378055077e0082003c52d2102010c01a800700460c64018811501bd00c6003852d210209fc124805b0111008e29683790dee092402540078a5a05e4211804d000e008c02a8030800f14b47ce817923d622b487580a9253a3354757800719fe0dd416c8090809b19bc2969081014e0efc023802100cd011e3378035060200c2016c5e50a56012a013c027005a3e4c51e402d89f2029c2778a2b010e020c50d402789f2029c277808713fa286c2e490be804300842ac852b0d4e483427784f507c600d47b1860b0236011c013838b0b16035c016402789de0f8c013402d8236011c94388bb160e00e2013c3dd279200842ac86a7215e14ac90684f501e6189c08d804710d62f8c94380d7192216ec2f69166804313bc27a83e30aa600d47b1860b0d223aa4287882308c20e2499f802d004e011c01c8021009a0034049809d10d64fa403a83bd068641f41ba804b013607742ef8cff19d215ba03ac19f032e0d9a026c0c30e1d00861f184ef006a3d8c30584f5104600e40108027005a0e2c1c484611d521a4429a84d725ba0134043805900fa0ef403a8a0d1f4228ac0e285c3072e437a03ac33f13962724422839700ea273a03ec2d1033e01f42a8409d852e2db499f87af02ed026e9fa811b008e4a1c45d80130b86438479a83e921bd011e04d9181008e3c4204dc0e31e25026627c8021104500ce0199268801b003424f4093801a0a9a048c00d0415022e006851a811300349854081801a385203fc00d264501f6006848880f7003446a4079801a0da2031c00d22fd014e006900e80a300345e5404f801a4eea026c00d26ad012e00686a880831afc51e403b8166120a01bc68b16fa0c04946402b8a4a003a014c7d1014d008e06a8b9e801f00a40118425006e019c26b80410086003c02580a70a5a13bc27a803b006a268c01c8a01010e283c147867b27ee11d43da8763272e25bc50f90ed143a3e4c10a802b01f9008e4f98023001a00dc00780410096013459593c514390136026806709de014c028804e80a7019c27a852d0086039a028d26718063b1a027c3751f324f54763404d80ce13d4021852d00764bc43cb80fd06ba0dbc9ea81108047010401a8037001e012c299943921021bdc349804d197e04443b68023027d01367c9804b0082029c00781e300f204945888c34809700dc96e8028808300dca3a800e807f0034595402f8006026a011c27f1b3d003e007802880370e5c053400f801e00da00cc00d0169003e96e800f007a006401c93c700ce13bc27a8065014e135c00d8c2d150e348c6a0828f006a3e4c7eb83971a7d006e9e3806700ca135c00d8933134628841478f93176e28740e380108037019c27a8a00803300dc3e7802f006e32ac00d8a250032010401f802300f63024659814916ad0106a198036807f00dc01784f900ce32dc01f8037005e0aac2ef84f9046a156c43f8e7d004246ca01fc037195600ba01bc00f007900be02180298052289200dc00f144a3e4c928801b1f2636d465b4023944a1ae456c401b9f26010c65b40198d7232c2007c6b51449003600681030036197c331866517f6003c7698dea801b003c35286630cca051c351800d0032094c00d86610cbe1994052401b8cc6199400d86b5004621aa00dc6a50d46008c00d85c70b95008e331800f0d4a199409d40199da6003e00c800e8037198c332811a8033003477b400f805e163c011800d0cc2197c33186a30036256c00c8ea51b2a39447398037035e003c755822f04a60bec2e2890f02520f2c36c857b240a3a840e9804d07fa02dc1e38ea7084a201200cc0230036256c00c8da50c4236b200cc0230036256c00c8e7f0c423a1200cc02f0cbe008c00d895b007e00dc2c7866127321cac90286e70db236441f185c51dce00640c688811db500fe73086211cd5006e00d803f1b1607bc725403f83f6079200dc00d1b2a39440f48e72801f00bc2c78023001a1984321863f0cbe168c427895b009e171400786211b4a39fc73093dd015e4e62007c65f0cc20bec4ad8665001e003435286a31ca2086c07f83010b7249ec220801b07fa3a9a017c023001a198432f85ad1b5a3aac7738e8503de188c4ad4023801a198432f86a30cca008c2d692071b5a3aac735824d03f61dac10d4023805e008c2cf8dad1dce3bcc30e895b03f639aa017c023001a3aaa011c02f001a008c6ca8e510406256a017c00d0046187c75240238046185c310859f1dd5008e011820912b5008e6d2862112b607f46c5401b8cc2197c33185ad16462c0c1e888a2803339ac0068eab0cc2197c351866504a6373c007821b005e1094689400d80360034330865f0cca20ec6d682fb0b8e006410d8d8a80370144006873d0d4a1a8c011801b14ed008e00686610cc60efc00680a700a2197c331857709f63b641f78eee80372204220400d807e191c64d80c1017601f4011801b010201fc02886630cca3cc46348f4b058201041b79375236604d408e8de91bb636046e9800d0112375a020c08100fa3cc43238c9b18d23d2c10082291d8100fe031865f0cca00fc048804100c6)))) (q (q (ReplayFast.packedGroup 6 0x360038027001a3e4c009808b12760004043802700960c4417a806900ce135c7eb85cd051e07045a5401380ae01540038027001a3e4c648811b002601cc024904e802700040098eed263a0092009c391001a3e4c043802700d201540e0901d16e200845b2400d810e009c0348013001a071401d81c100422e0c0368144801b004c02b8055000e046c043800d00460134816400d80ae0154003811b001a40ba009c00100ae012c02a800702360c4403382f500d2004c02e92191072006481793e9250e04cc44540198002012c02b8055000e046c04383110046077400c405d80ae0154003811b010e40a401190de804b015c02a80070236021c78580231e69004e000800700960c4417a806900ce135c02b805d0076402c521400780020034038800700ca019c0258eed010e009c18882f500d2135c00989ab12ee28f450b828f1196070433a84750ec6033431e83910042006c2af89f9280e289a009c00100ca001c0068eed001e015c02a8f9328720efc009802520524cfc43340718002001c025800f00ca0034188806900aa022c7c99439004a267c5018a0700e225aa045c02700aa2822013c02700aa446a01dc06900ae015401d40278002019c00780690d6e009c016800d0d6e25ec000804b010e1adc03382f500d2135c0e082b50ec21ecc24b84751dda286a025c00100ca00047d6800123aa19fc025805700aa003401a811b002901be60e808d1879012e000804b1f5a304c033406d80021774007932a80d3015c01c40479e9a000201ec8470033054c00c4023808e016c6488f93250d003e000806709f20004350869f02f61a7496e8069007a015408d80230d8a3e4c0074069907610f4037402380aa008c362403d80024b74350864923aa00f4840806c807b000401e806718ae22943ab872d080e13fc03490f30eda001c541406d8d261c1c026870e8087010c041835680c7015c00e808300c1015e3e78000803b50cc00040059cea0002001d14900024a8c001804301060d5c017805724da01b40378005107619fc00e80bd02ba0af432d809100c601847dd8c9312410226776800081070004096873e80fb463c00040799f5e0002019c7650065011601a82b4804b00944184015a0860054580903e802b0134820400d809601141a280451f26003402a801500f20efc021801311764a1c02d802521bd011602a8043001a1da200ac00d00aa1a74022801500861614007883b00de0de41ba80bd23ad0116022804b80ca0002022cf93007a1a84006805500861614011806709de01bc09185588047010c45d928700b61a4a00ac00d00aa040c03288270b09003e0218c911176011c349400d8a5a1564081852d02ee37ac025800d017e03841ba8379000213bc1888044801b040c007807d000237ac2968065210200d400686f700290036032852d0096420427790eb18820dbc188869101fa037c0f18023001901f6007800705120dd2025c0670001003e0818deb241a012c1ba90eb16be003c0478f28801f040c6f580070a5a05dc906804b06ea01f403c809f017e020c0cc800f000213bc6d44083820637ac003852d02ee4834025837906ea01f403c809f23ee0c44000407d8d3e460c63687511a4218aa025c52d02ee066487591c508ca1d9c5af90eb09620a0c0038deb00f2027c04c8000802b0de402580e10492005202ac055000101ee35c8a3280eb13ec34191d480e70fa4053406b8b6e029a02dc5c3014d01361f380a680930fbc05340478b92029a007c157001d00f634d800e806f00d413d4033806a0b32018c0350af900962ba85e680471954045401f95ba2eb465e8c5d04f6331a00ccf0b03ee4082000c0010079005e01a8059240200e2000c3b10002479a005cd67170a31dc662810717c1000600082010a9d00062a78001004a002c00380728017334c01280010b8e002c14a82bd1b1201cc62185df1f3640540288693006e2ebc035400b804a0004039800b0bbe1a2c03f831d0dee3b4c83b91b304a5002e18080018092000429280250bca1a6c02540018016153c00b88150d661dbc3ad881305821094012800f003e00cc000802308f2158c2b286b50d7a2a440a091c31bba496c28385370326097c1a584110f2a1dea000c0190d6a153c0128001143500662a78017102a1d6c005801f240207143d68019014e003c0df93d0803f007c081854f0016005c40a92e9038a1ad456a401f8a9e171c00b881500161f6402381c50062007c98b917d0049011e2a785c7002e20543ec89150d6a320a018c39124622b3a00fc54f002e20543d68019014e003c0df801e8033009400c800b0a9e005c40a876f0eb600cc35a86bd00f6001c63240198016153c00b88150eb60094018804724d21aec35a8019190d011e2a6803100160aa4346403180160aa42a7801710320094345809700620c7448191b30dee01e2018c0970a9a046c2f2802d04fe18ac45986c914dd002e2a78017102a0864012868b0062002c14a854d008e0e8402686c306163964666404d8ac60af45b0830a808f153c018800b0a9a009400b881504321f642e380470ac648c41c88b611c3e0124026822d0bca32bc72b8e29059d0136018854f004a171c00b88150fb2011c918839115a22b9c54e404980320092023c0310d16153c72b8ccc8063153c00b8819004a17944c78fd509be) (q (ReplayFast.packedGroup 5 0x2d6c01e87d700561fc4027844680130014038802500e6026c23a8497008a1ed2003c001004e00140108069007e00e404381c500e2006c02d8007008e005401d4007800a01a4043805b0042014c20b8009003d000603480210082005c0348087004200fc000805b000d01060208093104100860108017004e0152010c0170042135c0098054804300840344041800a01c400d80170072012c045805b00dd008603680210ac60192010c00500e20224039887900b6021a00bc0170042025c7c98a2a80431ae400c8069002f01d400b803900fa021c0819257008225ec02e8bf1004201642ef8050808301742d58561048602146f540178072021c0338017007e1ae40e280770fc21d8c020863b0fbe1ecc03683990546125200bc07f0072021c0e280170d721d7c9cf804880ff019c03e81031d2200e404381c50b5601fc00b86b90ebe01b43ee87a680ff019c34e807f012d019e01c807d020a1ae4033407d8072021c03b8039010e07143f080458ec60112018c5ab0ac200c203cc00514d5007e0028071026e1a4c7ba8053003d01d6006800580f233dc002400f8d4e003a01ac1e3221500be35c85f900c9005601a8014800b00bc0024007806a001a037c03501b1011e01a8724808700d48504041806a0ab2011c01d008500667c98096802b00fc0e3814a800b006403e8093008e008c03a803500fa008c0028041002a21ac01c86b901350056002807d0046010408d8015207a011c049809d07bd0056002807d0046010408d8047012601bc01a801480df21ac9f48343013600e2020c07d0046011c0498075182500be047802f013d0086020805c803f006c010806e800f001c00f4001a8ea0002050c0f3000100460088000813f001c18a409d800e4d2a04dc00720f9018600380608133001c1ea4097800e21da04ad3730001024e27c80008123473c000408f8cfe0002046c67d0001022e0038a7a80e7001c4e54071800e2722037c007192d01b600389c680d3001c4e74067800e24a2032c00713a5017600389d880af001c53e4055800e2742026c0071331012e0038adc8093001c4b2403d800e29c201dc00716a100b600082ab10fd009e6558000804b0aac000402389ea000200cce810001004e3a480008017001c00589d9007225ec02c832b1471003ea378000801b0254003c00100ca003400383450115001e00683450002012c007800d0bc63e3402b8055000e009c648811b010e0c4497781e30079003e0008013004e012c17a806900ce135c0078019051e3f5c010801b1a290066000805700aa001c013804b1922021c188806f00d1003e006800f0059004e00380271275) (ReplayFast.packedGroup 3 0x8c043806b0012006c8ab400980d6001c011801d0012073c01a4009800e00744d240078032001c005822f0012025a005c0010d72007c00984d7001a068c010801b0016021a010c079003e003401c801309ae00a400a80870042016c01b80810021007e00f800080531ae40004005800a00a201ec005013100ee00283be804b00146154021800a34da00ac0051a5d00460028c70801b001400380390002005400681050036025c00f801309ae010c0e38010803f005c03d401590c20002004c0110071001e02f8001800a00e403880690042021c0e28001011a025c04884d7000e002400d805b00de015c2b1803720be))) (q (ReplayFast.packedGroup 2 0x1a001c003000b02840034003800a01ec04b8087000e020c00e80611f261ae451585dd000e008c0418003003a1a549768059127e26bc10681f912f605040158d92801300bc018400580f6002403c8f93010e001c041801d007a1ae400a802500220014019400980f6025c0038083003a01847c9803b000e) (q (ReplayFast.packedGroup 1 0x3c04a862f0c9e001492282bc800b000c0498003002600b42ad40038006025c0038083003a3e4c002800b010e01a402a805900ba0024026400b80c6) (ReplayFast.packedGroup 0 0x12e001400180190001000e001802700f6005c04b80058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35286 : (runProg 6 (evenMask 217) (s35286,get4 s35286 0) p35286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h82 h84 h87 h94 h99 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s35286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,Z7056,(R u1 Z3 1)⟩,⟨Z985,(R (R Z4860 u12 12) u76 76),Z985,Z985⟩,⟨(R u99 Z1853 99),(R Z5430 u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2843,Z6194,Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4144 u84 84),(R Z7301 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1224,(R Z4990 u127 127),Z1224,Z1224⟩,⟨(R u121 Z2119 121),(R Z5581 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),(R Z6432 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,(R Z4636 u117 117),Z7593,Z436⟩,⟨Z1403,(R Z5149 u84 84),Z1403,Z1403⟩,⟨(R (R Z2316 u46 46) u61 61),Z5708,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3420,Z6725,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4786 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5291 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u58 58),Z5958,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3613,(R Z6881 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3868,(R Z7082 u82 82),(R u65 Z23 65)⟩,⟨Z1047,(R (R Z4880 u12 12) u76 76),Z1047,Z1047⟩,⟨(R Z1921 u117 117),(R Z5463 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2897,Z6256,Z2897,Z2897⟩⟩,⟨⟨Z297,Z4221,(R Z7428 u80 80),Z297⟩,⟨(R u121 Z1277 121),(R Z5063 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z5614,Z2171,Z2171⟩,⟨(R u126 Z3198 126),Z6502,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4734 u12 12) u76 76),Z7639,(R Z492 u76 76)⟩,⟨Z1461,(R Z5180 u84 84),Z1461,Z1461⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z5752 u127 127),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3473,(R (R Z6779 u80 80) u82 82),Z3473,Z3473⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4804 u12 12) u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1739,Z5338,Z1739,Z1739⟩,⟨(R u99 Z2659 99),Z6000,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3690,(R Z6899 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4019 u12 12) u76 76),(R Z7132 u104 104),(R u1 Z44 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4904 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1971 u104 104),(R Z5499 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2950 121),(R (R Z6332 u80 80) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4300 u117 117),(R Z7506 u82 82),(R u71 Z324 71)⟩,⟨Z1341,(R Z5089 u84 84),Z1341,Z1341⟩,⟨(R u99 Z2220 99),Z5640,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3317,(R Z6562 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z609,(R (R (R Z4751 u12 12) u76 76) u84 84),Z7733,Z609⟩,⟨Z1558,Z5206,Z1558,Z1558⟩,⟨(R Z2426 u48 48),Z5793,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3522,Z6812,Z3522,Z3522⟩⟩,⟨⟨Z875,(R (R Z4824 u12 12) u76 76),Z875,Z875⟩,⟨Z1760,Z5371,Z1760,Z1760⟩,⟨Z2681,Z6052,Z2681,Z2681⟩,⟨Z3733,(R Z6942 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z164,Z4068,(R Z7225 u116 116),Z164⟩,⟨(R u7 Z1145 7),Z4935,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5518,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6382 u82 82) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4455 u117 117),(R (R (R Z7559 u82 82) u104 104) u116 116),(R u71 Z363 71)⟩,⟨Z1379,(R Z5124 u84 84),Z1379,Z1379⟩,⟨(R (R Z2264 u12 12) u48 48),Z5664,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3357,Z6664,Z3357,Z3357⟩⟩,⟨⟨Z649,(R (R Z4768 u12 12) u76 76),(R (R Z7810 u104 104) u116 116),Z649⟩,⟨Z1611,(R Z5257 u127 127),Z1611,Z1611⟩,⟨(R u57 Z2509 57),Z5854,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,Z6838,Z3569,Z3569⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z4841 u12 12) u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5407 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u126 Z2815 126),(R Z6116 u82 82),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3783,Z6986,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R Z7063 u104 104),(R u1 Z7 1)⟩,⟨Z989,(R (R Z4865 u12 12) u76 76),Z989,Z989⟩,⟨Z1879,Z5435,Z1879,Z1879⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6216 u104 104),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z268,(R Z4167 u84 84),Z7320,Z268⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5035 u127 127),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 Z2126 121),(R Z5586 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3069 u127 127),Z6448,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z472,Z4683,Z7599,Z472⟩,⟨Z1412,(R Z5159 u84 84),Z1412,Z1412⟩,⟨(R Z2321 u61 61),Z5717,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,(R Z6733 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4790 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5305,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2610 u82 82) u116 116),(R Z5972 u80 80),(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,⟨Z3635,(R Z6886 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3975 u12 12) u76 76),(R Z7087 u82 82),(R u65 Z31 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z4892 u12 12) u76 76),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1928,Z5471,Z1928,Z1928⟩,⟨(R (R Z2926 u116 116) u128 128),Z6284,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4239 u117 117),(R (R Z7466 u80 80) u116 116),(R u7 Z306 7)⟩,⟨Z1288,(R (R Z5069 u84 84) u117 117),Z1288,Z1288⟩,⟨Z2180,(R Z5621 u117 117),Z2180,Z2180⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6524,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4738 u12 12) u76 76),(R Z7658 u116 116),(R Z517 u12 12)⟩,⟨Z1484,(R Z5184 u84 84),Z1484,Z1484⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z5764 u117 117),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3498,(R Z6793 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R (R Z4809 u12 12) u76 76) u117 117),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1746,Z5344,Z1746,Z1746⟩,⟨Z2669,Z6016,Z2669,Z2669⟩,⟨Z3696,Z6919,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4031 u12 12) u76 76),Z7148,(R u65 Z65 65)⟩,⟨Z1118,(R Z4908 u84 84),Z1118,Z1118⟩,⟨Z1975,(R Z5503 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2954 121),(R Z6348 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,(R Z4312 u127 127),(R Z7512 u82 82),Z334⟩,⟨Z1358,(R (R Z5101 u84 84) u127 127),Z1358,Z1358⟩,⟨(R u99 Z2224 99),Z5644,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3322,Z6580,Z3322,Z3322⟩⟩,⟨⟨Z623,(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z7743 u104 104),Z623⟩,⟨Z1574,Z5216,Z1574,Z1574⟩,⟨(R u112 Z2432 112),(R Z5811 u117 117),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3531,Z6817,Z3531,Z3531⟩⟩,⟨⟨Z885,(R (R Z4828 u12 12) u76 76),Z885,Z885⟩,⟨Z1764,Z5376,Z1764,Z1764⟩,⟨Z2685,Z6068,Z2685,Z2685⟩,⟨Z3739,(R Z6950 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4092,Z7256,(R (R Z189 u67 67) u76 76)⟩,⟨Z1182,Z4952,Z1182,Z1182⟩,⟨(R Z2052 u48 48),Z5537,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3019 57),(R Z6392 u82 82),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4503,Z7569,(R u1 Z389 1)⟩,⟨Z1388,(R Z5128 u84 84),Z1388,Z1388⟩,⟨Z2270,(R Z5683 u117 117),Z2270,Z2270⟩,⟨Z3375,(R (R Z6684 u104 104) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z653,(R (R Z4773 u12 12) u76 76),(R Z7833 u104 104),Z653⟩,⟨(R u64 Z1616 64),(R Z5267 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2535 121),Z5860,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,Z6848,Z3579,Z3579⟩⟩,⟨⟨Z973,(R (R Z4846 u12 12) u76 76),Z973,Z973⟩,⟨Z1831,Z5415,Z1831,Z1831⟩,⟨Z2825,Z6134,Z2825,Z2825⟩,⟨Z3792,Z6993,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R Z7069 u80 80),(R u1 Z13 1)⟩,⟨Z995,(R (R Z4870 u12 12) u76 76),Z995,Z995⟩,⟨Z1894,Z5444,Z1894,Z1894⟩,⟨Z2878,Z6232,Z2878,Z2878⟩⟩,⟨⟨Z287,(R Z4180 u84 84),Z7373,Z287⟩,⟨(R u57 Z1242 57),(R (R Z5053 u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2138,(R Z5597 u127 127),Z2138,Z2138⟩,⟨Z3107,Z6460,Z3107,Z3107⟩⟩,⟨⟨Z484,(R Z4715 u117 117),Z7608,Z484⟩,⟨Z1427,(R Z5166 u84 84),Z1427,Z1427⟩,⟨Z2334,(R Z5731 u127 127),Z2334,Z2334⟩,⟨Z3443,(R Z6743 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4796 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z5311 u127 127),Z1712,Z1712⟩,⟨Z2620,Z5980,Z2620,Z2620⟩,⟨Z3656,Z6890,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3992 u12 12) u76 76),Z7097,Z35⟩,⟨Z1077,(R (R Z4896 u12 12) u76 76),Z1077,Z1077⟩,⟨(R (R Z1948 u46 46) u54 54),Z5479,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R (R Z6296 u80 80) u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4248,(R Z7490 u82 82),(R u7 Z311 7)⟩,⟨(R Z1312 u58 58),(R Z5073 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2187,Z5626,Z2187,Z2187⟩,⟨Z3231,Z6534,Z3231,Z3231⟩⟩,⟨⟨Z538,(R (R Z4742 u12 12) u76 76),(R Z7683 u116 116),Z538⟩,⟨(R Z1495 u94 94),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2393 126),Z5781,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R Z6800 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4813 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,Z5350,Z1752,Z1752⟩,⟨Z2673,Z6028,Z2673,Z2673⟩,⟨Z3712,Z6926,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4041 u12 12) u76 76),Z7169,(R Z87 u82 82)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4917 u84 84) u117 117),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u7 Z1986 7),(R Z5507 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),(R Z6358 u82 82),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4380,(R (R Z7520 u82 82) u116 116),(R u7 Z338 7)⟩,⟨Z1368,(R Z5112 u84 84),Z1368,Z1368⟩,⟨(R u99 Z2233 99),Z5650,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3328,(R Z6596 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z629,(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z7764 u116 116),Z629⟩,⟨Z1585,Z5222,Z1585,Z1585⟩,⟨(R Z2453 u127 127),(R Z5815 u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3546,(R Z6824 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z938,(R (R Z4833 u12 12) u76 76),Z938,Z938⟩,⟨(R u99 Z1799 99),Z5382,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2735,Z6100,Z2735,Z2735⟩,⟨Z3756,(R (R Z6957 u82 82) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4115,(R Z7270 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1197,Z4966,Z1197,Z1197⟩,⟨(R Z2056 u48 48),(R Z5550 u127 127),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3029 57),Z6404,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4539 u117 117),Z7578,(R u65 Z418 65)⟩,⟨Z1392,(R Z5135 u84 84),Z1392,Z1392⟩,⟨Z2276,Z5693,Z2276,Z2276⟩,⟨Z3384,Z6708,Z3384,Z3384⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4778 u12 12) u76 76),(R Z7851 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5274,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z5866,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R Z6858 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z977,(R (R Z4850 u12 12) u76 76),Z977,Z977⟩,⟨Z1835,Z5419,Z1835,Z1835⟩,⟨Z2829,(R Z6164 u116 116),Z2829,Z2829⟩,⟨Z3801,(R Z7011 u104 104),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R Z7076 u80 80),(R u1 Z18 1)⟩,⟨Z1038,(R (R Z4874 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1899,Z5459,Z1899,Z1899⟩,⟨(R u64 Z2886 64),Z6244,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z293,Z4200,(R (R Z7399 u80 80) u82 82),Z293⟩,⟨(R u121 Z1270 121),(R Z5057 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2160 u58 58),Z5606,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6488 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4727 u127 127),(R Z7628 u116 116),(R Z488 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5170 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2344,Z5744,Z2344,Z2344⟩,⟨Z3469,(R Z6762 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4800 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,Z5321,Z1729,Z1729⟩,⟨(R u99 Z2651 99),Z5990,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3671,Z6895,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4004 u12 12) u76 76),Z7112,(R u1 Z39 1)⟩,⟨(R Z1097 u30 30),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1959,Z5486,Z1959,Z1959⟩,⟨(R u57 Z2946 57),(R Z6310 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4272,(R (R Z7499 u82 82) u116 116),(R u7 Z317 7)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5085 u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2210 u35 35),Z5630,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6550 u104 104),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7703 u116 116),(R (R Z544 u67 67) u76 76)⟩,⟨Z1499,Z5193,Z1499,Z1499⟩,⟨Z2413,Z5786,Z2413,Z2413⟩,⟨Z3515,Z6806,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4820 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z5360,Z1756,Z1756⟩,⟨Z2677,Z6040,Z2677,Z2677⟩,⟨Z3726,(R Z6934 u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z141,(R Z4052 u84 84),(R Z7203 u82 82),Z141⟩,⟨(R u7 Z1137 7),Z4924,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z5512,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z6368 u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4420 u127 127),(R (R Z7537 u82 82) u116 116),(R u7 Z342 7)⟩,⟨Z1374,(R Z5119 u84 84),Z1374,Z1374⟩,⟨Z2244,Z5657,Z2244,Z2244⟩,⟨Z3351,Z6614,Z3351,Z3351⟩⟩,⟨⟨Z637,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z7785 u116 116),Z637⟩,⟨(R (R Z1603 u87 87) u127 127),Z5241,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R Z5834 u117 117) u127 127),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3563,Z6830,Z3563,Z3563⟩⟩,⟨⟨Z943,(R (R (R Z4837 u12 12) u76 76) u127 127),Z943,Z943⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5393 u117 117),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6108,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3776,Z6976,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4124 u84 84),(R Z7294 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1206,Z4983,Z1206,Z1206⟩,⟨(R u57 Z2095 57),(R Z5577 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z6412,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4551 u127 127),Z7588,(R u65 Z427 65)⟩,⟨Z1396,(R Z5142 u84 84),Z1396,Z1396⟩,⟨(R u112 Z2285 112),(R (R Z5704 u117 117) u127 127),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3390,Z6715,Z3390,Z3390⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4782 u12 12) u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5283,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2564,(R (R Z5870 u117 117) u127 127),Z2564,Z2564⟩,⟨Z3606,(R Z6872 u116 116),Z3606,Z3606⟩⟩,⟨⟨Z981,(R (R Z4856 u12 12) u76 76),Z981,Z981⟩,⟨(R Z1839 u35 35),Z5426,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2836,(R Z6180 u82 82),Z2836,Z2836⟩,⟨Z3808,(R (R Z7029 u104 104) u116 116),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,Z7059,(R u1 Z4 1)⟩,⟨Z986,(R (R Z4862 u12 12) u76 76),Z986,Z986⟩,⟨Z1859,Z5431,Z1859,Z1859⟩,⟨Z2848,Z6196,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4147 u84 84),(R Z7303 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1228,(R Z5008 u117 117),Z1228,Z1228⟩,⟨(R u121 Z2121 121),(R (R Z5583 u117 117) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),Z6440,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,Z4639,Z7594,Z440⟩,⟨Z1405,(R Z5151 u84 84),Z1405,Z1405⟩,⟨(R (R Z2318 u46 46) u61 61),Z5709,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,(R Z6726 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4787 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5300,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5960,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3620,(R Z6883 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R Z7083 u82 82),(R u65 Z28 65)⟩,⟨Z1049,(R (R Z4881 u12 12) u76 76),Z1049,Z1049⟩,⟨(R Z1923 u117 117),Z5464,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u64 Z2898 64),Z6260,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z298,Z4224,(R Z7453 u80 80),Z298⟩,⟨(R u121 Z1279 121),(R Z5065 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2173,Z5615,Z2173,Z2173⟩,⟨(R u126 Z3204 126),Z6512,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,(R (R Z4735 u12 12) u76 76),(R Z7641 u116 116),Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5181 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z5753,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3475,(R Z6780 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4805 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1740,(R Z5339 u127 127),Z1740,Z1740⟩,⟨(R Z2661 u116 116),Z6008,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3691,Z6900,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4020 u12 12) u76 76),(R Z7135 u116 116),(R u1 Z45 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4905 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1972 u104 104),Z5500,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2951 121),(R Z6340 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4303,(R Z7508 u82 82),(R u71 Z326 71)⟩,⟨Z1346,(R Z5096 u84 84),Z1346,Z1346⟩,⟨Z2221,Z5641,Z2221,Z2221⟩,⟨Z3318,(R Z6564 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z618,(R (R (R Z4752 u12 12) u76 76) u84 84),Z7735,Z618⟩,⟨Z1560,(R Z5207 u127 127),Z1560,Z1560⟩,⟨(R u112 Z2428 112),Z5794,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3524,(R Z6813 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z877,(R (R (R Z4825 u12 12) u76 76) u127 127),Z877,Z877⟩,⟨Z1761,(R Z5372 u127 127),Z1761,Z1761⟩,⟨Z2682,Z6056,Z2682,Z2682⟩,⟨Z3735,(R (R Z6944 u80 80) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4072,Z7226,(R Z166 u12 12)⟩,⟨(R u7 Z1146 7),(R Z4936 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5519,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6384 u82 82) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4456 u117 117),(R (R Z7562 u82 82) u116 116),(R u71 Z366 71)⟩,⟨Z1384,(R Z5125 u84 84),Z1384,Z1384⟩,⟨(R (R Z2267 u12 12) u48 48),Z5670,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3359,(R Z6668 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z650,(R (R Z4770 u12 12) u76 76),(R Z7813 u116 116),Z650⟩,⟨Z1612,Z5262,Z1612,Z1612⟩,⟨(R u57 Z2512 57),Z5855,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z6840,Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z4843 u12 12) u76 76),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1818,(R Z5408 u117 117),Z1818,Z1818⟩,⟨(R u126 Z2816 126),Z6120,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3784,Z6988,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3839,Z7064,(R u1 Z9 1)⟩,⟨Z990,(R (R Z4866 u12 12) u76 76),Z990,Z990⟩,⟨Z1885,(R Z5439 u117 117),Z1885,Z1885⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6224,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z269,(R Z4172 u84 84),Z7322,Z269⟩,⟨(R (R Z1233 u84 84) u87 87),Z5048,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u121 Z2128 121),Z5590,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z6452,Z3071,Z3071⟩⟩,⟨⟨Z473,Z4687,(R Z7603 u116 116),Z473⟩,⟨(R Z1415 u12 12),(R Z5162 u84 84),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2325,Z5723,Z2325,Z2325⟩,⟨Z3428,(R Z6734 u82 82),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4793 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5307 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2611 u82 82),(R Z5974 u82 82),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3637,(R Z6887 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3976 u12 12) u76 76),(R Z7089 u82 82),(R u65 Z32 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z4893 u12 12) u76 76) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1931,(R Z5472 u127 127),Z1931,Z1931⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6288 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4240 u117 117),(R (R Z7477 u80 80) u116 116),(R u7 Z308 7)⟩,⟨Z1302,(R Z5070 u84 84),Z1302,Z1302⟩,⟨Z2183,Z5622,Z2183,Z2183⟩,⟨(R u64 Z3219 64),(R Z6526 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4739 u12 12) u76 76),(R Z7665 u116 116),(R Z518 u12 12)⟩,⟨Z1485,(R Z5185 u84 84),Z1485,Z1485⟩,⟨(R u126 (R u112 Z2388 112) 126),Z5766,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3500,(R Z6795 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R Z4810 u12 12) u76 76),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1749,Z5346,Z1749,Z1749⟩,⟨Z2670,Z6020,Z2670,Z2670⟩,⟨Z3707,Z6920,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7150 u116 116),(R u65 Z66 65)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z4910 u84 84),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z1976 u104 104),(R Z5504 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2955 121),(R Z6350 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4356 u117 117),(R Z7513 u82 82),(R u7 Z335 7)⟩,⟨Z1361,(R Z5102 u84 84),Z1361,Z1361⟩,⟨(R u99 Z2226 99),(R Z5647 u117 117),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3323,(R Z6584 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z625,(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z7746 u116 116),Z625⟩,⟨Z1578,Z5219,Z1578,Z1578⟩,⟨(R u112 Z2434 112),(R Z5812 u117 117),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3533,Z6818,Z3533,Z3533⟩⟩,⟨⟨Z887,(R (R Z4829 u12 12) u76 76),Z887,Z887⟩,⟨(R u99 Z1794 99),Z5379,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2686,Z6080,Z2686,Z2686⟩,⟨Z3741,(R Z6951 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4100,Z7257,(R (R Z190 u67 67) u84 84)⟩,⟨Z1191,Z4953,Z1191,Z1191⟩,⟨Z2053,(R Z5538 u117 117),Z2053,Z2053⟩,⟨(R u57 Z3020 57),(R (R Z6394 u82 82) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4524,Z7572,(R u1 Z392 1)⟩,⟨Z1389,(R Z5130 u84 84),Z1389,Z1389⟩,⟨Z2271,Z5684,Z2271,Z2271⟩,⟨Z3376,(R Z6686 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z654,(R (R Z4774 u12 12) u76 76),(R Z7834 u104 104),Z654⟩,⟨Z1623,Z5268,Z1623,Z1623⟩,⟨(R u121 Z2541 121),(R Z5861 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3585,(R Z6851 u104 104),Z3585,Z3585⟩⟩,⟨⟨Z974,(R (R Z4847 u12 12) u76 76),Z974,Z974⟩,⟨Z1832,(R Z5416 u127 127),Z1832,Z1832⟩,⟨Z2826,Z6136,Z2826,Z2826⟩,⟨Z3793,Z6995,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R Z7070 u80 80),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z4871 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1895,Z5452,Z1895,Z1895⟩,⟨(R u64 Z2883 64),(R Z6236 u80 80),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z288,(R Z4183 u84 84),(R Z7375 u116 116),Z288⟩,⟨(R u57 Z1248 57),Z5054,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z5599,Z2151,Z2151⟩,⟨(R (R Z3118 u116 116) u128 128),Z6472,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z485,(R (R Z4719 u117 117) u127 127),(R Z7610 u116 116),Z485⟩,⟨Z1433,(R Z5167 u84 84),Z1433,Z1433⟩,⟨Z2336,Z5738,Z2336,Z2336⟩,⟨Z3445,(R Z6746 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4797 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5312 u127 127),Z1723,Z1723⟩,⟨(R Z2634 u35 35),Z5984,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3661,Z6891,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3996 u12 12) u76 76),Z7101,(R u1 Z36 1)⟩,⟨Z1079,(R (R (R Z4897 u12 12) u76 76) u127 127),Z1079,Z1079⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5480 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z6300 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4251 u127 127),(R Z7491 u82 82),(R u7 Z314 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5075 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2188,Z5627,Z2188,Z2188⟩,⟨(R Z3237 u61 61),Z6538,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4743 u12 12) u76 76),(R Z7687 u116 116),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1496 u94 94),(R Z5190 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2394 126),(R Z5783 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,(R Z6802 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4814 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,(R Z5351 u127 127),Z1753,Z1753⟩,⟨Z2674,Z6030,Z2674,Z2674⟩,⟨Z3713,Z6928,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4044 u12 12) u76 76),(R Z7173 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z4919 u84 84),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1987 7),(R Z5508 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),(R Z6360 u82 82),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4392,(R Z7521 u82 82),(R u7 Z339 7)⟩,⟨Z1369,(R Z5113 u84 84),Z1369,Z1369⟩,⟨(R u99 Z2235 99),(R Z5651 u127 127),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3331,Z6600,Z3331,Z3331⟩⟩,⟨⟨Z631,(R (R (R Z4760 u12 12) u76 76) u84 84),Z7765,Z631⟩,⟨Z1591,Z5227,Z1591,Z1591⟩,⟨(R u112 Z2481 112),Z5823,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3547,(R Z6827 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z940,(R (R (R Z4834 u12 12) u76 76) u117 117),Z940,Z940⟩,⟨(R u99 Z1803 99),(R Z5386 u117 117),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6102,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3757,Z6961,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z194,(R Z4120 u127 127),(R (R Z7285 u104 104) u116 116),Z194⟩,⟨Z1200,Z4968,Z1200,Z1200⟩,⟨Z2083,(R Z5562 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z6406,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4540 u117 117),Z7582,(R u65 Z421 65)⟩,⟨Z1393,(R Z5136 u84 84),Z1393,Z1393⟩,⟨(R u112 Z2279 112),Z5695,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3385,(R Z6710 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z683,(R (R Z4779 u12 12) u76 76),Z683,Z683⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5275,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2556 u117 117),(R Z5867 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3594,Z6859,Z3594,Z3594⟩⟩,⟨⟨Z978,(R (R Z4851 u12 12) u76 76),Z978,Z978⟩,⟨Z1836,Z5420,Z1836,Z1836⟩,⟨Z2830,Z6168,Z2830,Z2830⟩,⟨Z3803,Z7012,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R (R Z7077 u80 80) u104 104),(R u65 Z20 65)⟩,⟨Z1041,(R (R (R Z4875 u12 12) u76 76) u127 127),Z1041,Z1041⟩,⟨Z1902,(R Z5460 u117 117),Z1902,Z1902⟩,⟨(R u64 Z2887 64),Z6248,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z294,Z4201,(R Z7413 u80 80),Z294⟩,⟨(R u121 Z1271 121),(R Z5058 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5607 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6492,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4728 u127 127),(R Z7632 u116 116),(R Z489 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5171 u84 84) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2345,Z5745,Z2345,Z2345⟩,⟨Z3470,(R Z6764 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4801 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,Z5324,Z1734,Z1734⟩,⟨(R u99 Z2655 99),Z5992,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3675,(R Z6896 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4008 u12 12) u76 76),Z7122,(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4901 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1960,(R Z5487 u127 127),Z1960,Z1960⟩,⟨(R u57 Z2947 57),(R Z6312 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4284,(R Z7500 u82 82),(R u71 Z318 71)⟩,⟨(R Z1337 u94 94),(R Z5086 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2213 u35 35),(R Z5631 u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6552 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4748 u12 12) u76 76),Z7708,(R Z545 u67 67)⟩,⟨Z1553,Z5195,Z1553,Z1553⟩,⟨Z2420,(R Z5787 u127 127),Z2420,Z2420⟩,⟨Z3517,Z6807,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4821 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,Z5361,Z1757,Z1757⟩,⟨Z2678,(R Z6044 u80 80),Z2678,Z2678⟩,⟨Z3727,(R Z6937 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z160,Z4056,Z7215,Z160⟩,⟨(R u7 Z1139 7),Z4929,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5513,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2963 121),(R Z6370 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4428,(R Z7540 u82 82),(R u7 Z343 7)⟩,⟨Z1375,(R Z5121 u84 84),Z1375,Z1375⟩,⟨Z2245,(R Z5659 u117 117),Z2245,Z2245⟩,⟨Z3352,(R Z6622 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z641,(R (R (R Z4765 u12 12) u76 76) u84 84),(R (R Z7789 u104 104) u116 116),Z641⟩,⟨(R (R Z1604 u87 87) u127 127),Z5244,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z5835,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3564,Z6833,Z3564,Z3564⟩⟩,⟨⟨Z958,(R (R Z4838 u12 12) u76 76),Z958,Z958⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5394,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u126 Z2809 126),(R Z6110 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3778,Z6978,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4127 u84 84),(R Z7295 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1207,Z4986,Z1207,Z1207⟩,⟨(R u121 Z2112 121),Z5578,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),Z6416,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4579,Z7589,(R u65 Z428 65)⟩,⟨Z1398,(R Z5146 u84 84),Z1398,Z1398⟩,⟨(R Z2292 u76 76),Z5705,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3413,(R Z6716 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1659,(R Z5284 u127 127),Z1659,Z1659⟩,⟨Z2576,(R (R Z5871 u117 117) u127 127),Z2576,Z2576⟩,⟨Z3608,(R Z6874 u104 104),Z3608,Z3608⟩⟩,⟨⟨Z982,(R (R Z4857 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1842 u35 35),(R Z5427 u117 117),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2837,Z6184,Z2837,Z2837⟩,⟨Z3809,Z7037,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,Z7060,(R u1 Z5 1)⟩,⟨Z987,(R (R Z4863 u12 12) u76 76),Z987,Z987⟩,⟨(R (R Z1870 u104 104) u116 116),Z5432,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2849,Z6200,Z2849,Z2849⟩⟩,⟨⟨Z247,(R Z4148 u84 84),(R Z7308 u82 82),Z247⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5020 u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 Z2123 121),Z5584,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),(R Z6442 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z459,Z4643,(R Z7595 u116 116),Z459⟩,⟨Z1407,(R (R Z5156 u84 84) u127 127),Z1407,Z1407⟩,⟨(R (R Z2319 u46 46) u61 61),Z5715,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,(R Z6729 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4788 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5302 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5964,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3632,Z6884,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7084 u82 82),(R u65 Z29 65)⟩,⟨Z1054,(R (R (R Z4882 u12 12) u76 76) u127 127),Z1054,Z1054⟩,⟨Z1924,Z5465,Z1924,Z1924⟩,⟨Z2908,Z6272,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z304 7),Z4231,(R (R Z7463 u80 80) u104 104),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R Z5067 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2175,(R Z5616 u127 127),Z2175,Z2175⟩,⟨(R u126 Z3205 126),(R Z6514 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4736 u12 12) u76 76),(R Z7650 u116 116),(R Z514 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5182 u84 84) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z5759,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,(R Z6781 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z4807 u12 12) u76 76),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1741,Z5340,Z1741,Z1741⟩,⟨Z2667,(R Z6010 u104 104),Z2667,Z2667⟩,⟨Z3692,Z6901,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4027 u12 12) u76 76),Z7146,(R u65 Z62 65)⟩,⟨Z1105,(R Z4906 u84 84),Z1105,Z1105⟩,⟨(R Z1973 u104 104),Z5501,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2952 121),(R (R Z6342 u80 80) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4307,(R (R Z7510 u82 82) u116 116),(R u71 Z331 71)⟩,⟨Z1347,(R (R Z5098 u84 84) u117 117),Z1347,Z1347⟩,⟨Z2222,(R Z5642 u127 127),Z2222,Z2222⟩,⟨Z3320,Z6568,Z3320,Z3320⟩⟩,⟨⟨Z620,(R (R (R Z4753 u12 12) u76 76) u84 84),Z7737,Z620⟩,⟨Z1564,Z5209,Z1564,Z1564⟩,⟨(R u112 Z2429 112),(R Z5795 u127 127),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3527,Z6814,Z3527,Z3527⟩⟩,⟨⟨Z879,(R (R Z4826 u12 12) u76 76),Z879,Z879⟩,⟨Z1762,Z5373,Z1762,Z1762⟩,⟨Z2683,Z6060,Z2683,Z2683⟩,⟨Z3737,(R Z6946 u82 82),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z180,Z4076,Z7232,Z180⟩,⟨(R u7 Z1148 7),Z4946,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z5520 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6386 u82 82),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4467 u127 127),(R (R Z7566 u82 82) u116 116),(R (R Z386 u80 80) u104 104)⟩,⟨Z1386,(R (R Z5126 u84 84) u127 127),Z1386,Z1386⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z5671 u127 127),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3372,Z6672,Z3372,Z3372⟩⟩,⟨⟨Z651,(R (R Z4771 u12 12) u76 76),(R Z7815 u116 116),Z651⟩,⟨Z1614,Z5265,Z1614,Z1614⟩,⟨(R u57 Z2515 57),(R Z5858 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,(R Z6843 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z971,(R (R Z4844 u12 12) u76 76),Z971,Z971⟩,⟨Z1829,(R Z5413 u117 117),Z1829,Z1829⟩,⟨(R u126 Z2818 126),Z6124,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3786,(R Z6990 u116 116),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3840,Z7067,(R u1 Z11 1)⟩,⟨Z992,(R (R (R Z4867 u12 12) u76 76) u127 127),Z992,Z992⟩,⟨Z1888,Z5441,Z1888,Z1888⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6226 u116 116),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z270,(R Z4177 u84 84),Z7326,Z270⟩,⟨Z1235,Z5049,Z1235,Z1235⟩,⟨Z2131,Z5595,Z2131,Z2131⟩,⟨(R u64 Z3088 64),Z6454,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z476,(R Z4691 u127 127),Z7604,Z476⟩,⟨Z1421,(R Z5163 u84 84),Z1421,Z1421⟩,⟨Z2330,(R Z5724 u127 127),Z2330,Z2330⟩,⟨Z3430,Z6735,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4794 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R Z5309 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2612 u82 82) u116 116),(R Z5976 u82 82),(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,⟨Z3641,Z6888,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R Z7090 u82 82) u104 104),(R u65 Z33 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z4894 u12 12) u76 76) u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1937,Z5473,Z1937,Z1937⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6292,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),Z4243,(R (R (R Z7481 u80 80) u104 104) u116 116),(R u7 Z309 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5071 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2185,Z5623,Z2185,Z2185⟩,⟨(R u64 Z3220 64),(R Z6528 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z519,(R (R Z4740 u12 12) u76 76),(R Z7676 u116 116),Z519⟩,⟨Z1487,(R (R Z5187 u84 84) u117 117),Z1487,Z1487⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z5767 u127 127),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3501,(R Z6796 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z811,(R (R Z4811 u12 12) u76 76),Z811,Z811⟩,⟨Z1750,Z5347,Z1750,Z1750⟩,⟨Z2671,(R Z6022 u116 116),Z2671,Z2671⟩,⟨Z3708,Z6923,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7158 u104 104),(R u65 Z68 65)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z4913 u84 84),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1977,(R (R Z5505 u117 117) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z6352 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4363,(R Z7516 u82 82),(R u7 Z336 7)⟩,⟨Z1363,(R Z5110 u84 84),Z1363,Z1363⟩,⟨(R u99 Z2230 99),(R Z5648 u117 117),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3324,Z6588,Z3324,Z3324⟩⟩,⟨⟨Z626,(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z7754 u104 104),Z626⟩,⟨Z1580,Z5220,Z1580,Z1580⟩,⟨Z2438,(R (R Z5813 u117 117) u127 127),Z2438,Z2438⟩,⟨Z3534,Z6820,Z3534,Z3534⟩⟩,⟨⟨Z917,(R (R Z4830 u12 12) u76 76),Z917,Z917⟩,⟨(R u99 Z1796 99),Z5380,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2689,Z6092,Z2689,Z2689⟩,⟨Z3750,(R Z6953 u82 82),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4104,Z7259,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1193,Z4955,Z1193,Z1193⟩,⟨(R Z2054 u48 48),(R Z5541 u127 127),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z3021 57),(R (R Z6396 u82 82) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4531,(R Z7576 u116 116),(R u1 Z398 1)⟩,⟨Z1390,(R Z5132 u84 84),Z1390,Z1390⟩,⟨(R u112 Z2273 112),Z5685,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3380,(R Z6688 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z657,(R (R Z4775 u12 12) u76 76),(R (R Z7844 u104 104) u116 116),Z657⟩,⟨(R u64 Z1626 64),Z5269,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2542 121),(R Z5862 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R Z6854 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z975,(R (R (R Z4848 u12 12) u76 76) u127 127),Z975,Z975⟩,⟨Z1833,(R Z5417 u127 127),Z1833,Z1833⟩,⟨Z2827,Z6148,Z2827,Z2827⟩,⟨Z3795,(R Z6996 u104 104),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z7073 u80 80),(R u1 Z16 1)⟩,⟨Z1025,(R (R (R Z4872 u12 12) u76 76) u117 117),Z1025,Z1025⟩,⟨Z1897,(R Z5453 u127 127),Z1897,Z1897⟩,⟨Z2884,(R Z6238 u82 82),Z2884,Z2884⟩⟩,⟨⟨Z289,(R (R Z4187 u84 84) u127 127),(R (R Z7390 u104 104) u116 116),Z289⟩,⟨(R u121 Z1265 121),(R Z5055 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5600,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6476 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z486,(R (R Z4720 u117 117) u127 127),(R Z7623 u104 104),Z486⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5168 u84 84) u117 117),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2339,Z5740,Z2339,Z2339⟩,⟨Z3446,Z6752,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,Z5314,Z1724,Z1724⟩,⟨Z2635,Z5986,Z2635,Z2635⟩,⟨Z3663,Z6892,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3997 u12 12) u76 76),(R Z7105 u116 116),(R u1 Z37 1)⟩,⟨Z1082,(R (R (R Z4898 u12 12) u76 76) u117 117),Z1082,Z1082⟩,⟨Z1956,Z5482,Z1956,Z1956⟩,⟨(R u57 Z2941 57),(R Z6304 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4252 u127 127),(R Z7495 u82 82),(R u7 Z315 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5078 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2189,(R Z5628 u117 117),Z2189,Z2189⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6546,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4745 u12 12) u76 76),Z7688,(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1497 u94 94),(R (R Z5191 u84 84) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,(R Z5784 u117 117),Z2401,Z2401⟩,⟨Z3509,(R (R Z6804 u82 82) u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4816 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,Z5353,Z1754,Z1754⟩,⟨Z2675,Z6032,Z2675,Z2675⟩,⟨Z3715,(R (R Z6932 u80 80) u82 82),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4047 u12 12) u76 76) u127 127),Z7179,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z4920 u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z5509,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R Z6362 u82 82),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4408 u117 117),(R (R Z7529 u82 82) u116 116),(R u7 Z340 7)⟩,⟨Z1372,(R (R Z5114 u84 84) u127 127),Z1372,Z1372⟩,⟨Z2238,(R Z5652 u127 127),Z2238,Z2238⟩,⟨Z3337,Z6608,Z3337,Z3337⟩⟩,⟨⟨Z632,(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z7771 u104 104),Z632⟩,⟨(R Z1600 u87 87),Z5235,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z5829,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3548,Z6828,Z3548,Z3548⟩⟩,⟨⟨Z941,(R (R Z4835 u12 12) u76 76),Z941,Z941⟩,⟨(R u99 Z1805 99),Z5387,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6104,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3763,Z6965,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4121 u84 84),(R Z7288 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,Z4971,Z1203,Z1203⟩,⟨(R u57 Z2086 57),(R Z5565 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),Z6408,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4543,Z7584,(R u65 Z422 65)⟩,⟨Z1394,(R Z5138 u84 84),Z1394,Z1394⟩,⟨(R u112 Z2280 112),Z5696,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3386,(R Z6712 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4780 u12 12) u76 76) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5276 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2560,(R Z5868 u127 127),Z2560,Z2560⟩,⟨Z3595,(R Z6861 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z979,(R (R Z4853 u12 12) u76 76),Z979,Z979⟩,⟨Z1837,Z5421,Z1837,Z1837⟩,⟨Z2833,Z6172,Z2833,Z2833⟩,⟨Z3805,(R Z7014 u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R Z7078 u80 80),(R u65 Z21 65)⟩,⟨Z1044,(R (R Z4877 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1919,Z5461,Z1919,Z1919⟩,⟨Z2888,Z6252,Z2888,Z2888⟩⟩,⟨⟨Z295,Z4204,(R Z7417 u80 80),Z295⟩,⟨(R u121 Z1274 121),(R Z5059 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5608,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6496,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4731 u127 127),Z7634,(R Z490 u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5178 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2346,(R (R Z5749 u117 117) u127 127),Z2346,Z2346⟩,⟨Z3471,(R Z6774 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4802 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,Z5325,Z1735,Z1735⟩,⟨(R u99 Z2656 99),Z5996,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3677,Z6897,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4011 u12 12) u76 76),Z7128,(R u1 Z41 1)⟩,⟨(R Z1099 u54 54),(R (R (R Z4902 u12 12) u76 76) u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1968,Z5496,Z1968,Z1968⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6316 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4291,(R Z7501 u82 82),(R u71 Z320 71)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5087 u84 84) u127 127),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2216,Z5638,Z2216,Z2216⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6558,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z599,(R (R Z4749 u12 12) u76 76),(R Z7710 u116 116),Z599⟩,⟨Z1554,Z5198,Z1554,Z1554⟩,⟨(R Z2423 u48 48),(R Z5788 u127 127),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3519,Z6808,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,(R Z5362 u127 127),Z1758,Z1758⟩,⟨Z2679,(R Z6046 u82 82),Z2679,Z2679⟩,⟨Z3729,(R Z6938 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4060,Z7217,(R Z162 u12 12)⟩,⟨(R u7 Z1141 7),Z4931,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z5516,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),(R Z6378 u82 82),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4440,(R Z7542 u82 82),(R u7 Z344 7)⟩,⟨Z1376,(R Z5122 u84 84),Z1376,Z1376⟩,⟨Z2250,Z5661,Z2250,Z2250⟩,⟨Z3353,(R Z6656 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z646,(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z7796 u116 116),Z646⟩,⟨(R (R Z1605 u87 87) u127 127),Z5245,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R Z5836 u127 127),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3566,Z6835,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z4839 u12 12) u76 76),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5395,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u126 Z2812 126),(R Z6112 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3780,(R Z6980 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4131 u84 84),(R Z7298 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1222,(R Z4987 u117 117),Z1222,Z1222⟩,⟨(R u121 Z2115 121),Z5579,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z6428,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4583,Z7591,(R u65 Z430 65)⟩,⟨Z1399,(R (R Z5147 u84 84) u127 127),Z1399,Z1399⟩,⟨Z2295,(R Z5706 u127 127),Z2295,Z2295⟩,⟨Z3415,Z6719,Z3415,Z3415⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4784 u12 12) u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5288 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5872 u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3609,(R (R Z6876 u104 104) u116 116),Z3609,Z3609⟩⟩,⟨⟨Z983,(R (R (R Z4858 u12 12) u76 76) u127 127),Z983,Z983⟩,⟨(R u99 Z1846 99),Z5428,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2839,Z6188,Z2839,Z2839⟩,⟨Z3823,(R Z7054 u82 82),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,Z7062,(R u1 Z6 1)⟩,⟨Z988,(R (R (R Z4864 u12 12) u76 76) u117 117),Z988,Z988⟩,⟨Z1871,Z5433,Z1871,Z1871⟩,⟨Z2857,Z6212,Z2857,Z2857⟩⟩,⟨⟨Z267,(R Z4160 u84 84),(R Z7314 u82 82),Z267⟩,⟨(R (R Z1230 u84 84) u87 87),Z5021,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u121 Z2125 121),(R Z5585 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),(R Z6444 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4679 u117 117),Z7596,(R Z462 u12 12)⟩,⟨Z1409,(R Z5157 u84 84),Z1409,Z1409⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5716 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z6732,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4789 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5304,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2608 u82 82) u116 116),Z5968,(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,⟨Z3633,Z6885,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R Z7085 u82 82),(R u65 Z30 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z4891 u12 12) u76 76),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1925,Z5470,Z1925,Z1925⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6276 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4232,(R Z7464 u80 80),(R u7 Z305 7)⟩,⟨Z1282,(R Z5068 u84 84),Z1282,Z1282⟩,⟨Z2177,Z5617,Z2177,Z2177⟩,⟨(R u126 Z3207 126),Z6518,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4737 u12 12) u76 76),Z7654,(R Z515 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5183 u84 84) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R Z5760 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3495,(R (R Z6791 u80 80) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4808 u12 12) u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1743,Z5341,Z1743,Z1743⟩,⟨Z2668,(R Z6012 u104 104),Z2668,Z2668⟩,⟨Z3694,(R Z6918 u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4028 u12 12) u76 76),(R Z7147 u104 104),(R u65 Z63 65)⟩,⟨Z1106,(R Z4907 u84 84),Z1106,Z1106⟩,⟨(R Z1974 u104 104),(R Z5502 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2953 121),(R (R Z6344 u80 80) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R Z4311 u127 127),(R Z7511 u82 82),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1349,(R Z5100 u84 84),Z1349,Z1349⟩,⟨(R u99 Z2223 99),(R Z5643 u117 117),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3321,Z6572,Z3321,Z3321⟩⟩,⟨⟨Z621,(R (R (R Z4754 u12 12) u76 76) u84 84),Z7742,Z621⟩,⟨Z1566,Z5212,Z1566,Z1566⟩,⟨(R u112 Z2431 112),Z5809,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3530,(R Z6816 u116 116),Z3530,Z3530⟩⟩,⟨⟨Z882,(R (R Z4827 u12 12) u76 76),Z882,Z882⟩,⟨Z1763,Z5374,Z1763,Z1763⟩,⟨Z2684,Z6062,Z2684,Z2684⟩,⟨Z3738,(R Z6947 u82 82),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4080,Z7251,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z4951 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2042,(R Z5531 u127 127),Z2042,Z2042⟩,⟨Z3018,(R Z6390 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z387,Z4477,Z7568,Z387⟩,⟨Z1387,(R Z5127 u84 84),Z1387,Z1387⟩,⟨(R u112 Z2269 112),(R Z5679 u127 127),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3373,(R (R Z6682 u104 104) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z652,(R (R Z4772 u12 12) u76 76),(R Z7817 u116 116),Z652⟩,⟨(R u64 Z1615 64),Z5266,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u57 Z2518 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z6846 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z972,(R (R (R Z4845 u12 12) u76 76) u117 117),Z972,Z972⟩,⟨Z1830,(R (R Z5414 u117 117) u127 127),Z1830,Z1830⟩,⟨(R Z2821 u117 117),Z6130,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3789,Z6992,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R (R Z7068 u80 80) u82 82),(R u1 Z12 1)⟩,⟨Z994,(R (R Z4868 u12 12) u76 76),Z994,Z994⟩,⟨Z1893,(R Z5442 u127 127),Z1893,Z1893⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6228 u116 116),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z284,(R Z4179 u84 84),(R Z7341 u116 116),Z284⟩,⟨(R u57 Z1239 57),(R Z5050 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z5596,Z2136,Z2136⟩,⟨(R Z3095 u58 58),Z6456,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z483,(R Z4711 u117 117),(R Z7607 u104 104),Z483⟩,⟨Z1424,(R (R Z5164 u84 84) u127 127),Z1424,Z1424⟩,⟨Z2332,Z5730,Z2332,Z2332⟩,⟨Z3441,Z6740,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5310,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z5978,Z2613,Z2613⟩,⟨Z3653,Z6889,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z3988 u12 12) u76 76),(R (R Z7093 u82 82) u116 116),(R (R u65 Z34 65) u67 67)⟩,⟨Z1076,(R (R Z4895 u12 12) u76 76),Z1076,Z1076⟩,⟨(R (R Z1945 u46 46) u54 54),Z5476,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z6294 u80 80) u82 82),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),Z4247,(R Z7489 u82 82),(R u7 Z310 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5072 u84 84) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2186,(R Z5624 u127 127),Z2186,Z2186⟩,⟨(R u64 Z3221 64),Z6532,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z535,(R (R Z4741 u12 12) u76 76),(R (R Z7680 u104 104) u116 116),Z535⟩,⟨Z1490,(R (R Z5188 u84 84) u117 117),Z1490,Z1490⟩,⟨(R u126 Z2391 126),(R Z5778 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,(R Z6797 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,(R Z5348 u117 117),Z1751,Z1751⟩,⟨Z2672,(R Z6024 u116 116),Z2672,Z2672⟩,⟨Z3710,Z6924,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4040 u12 12) u76 76),(R (R Z7165 u104 104) u116 116),(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),(R Z4915 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1981 7),Z5506,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z6356 u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4372,(R Z7518 u82 82),(R u7 Z337 7)⟩,⟨Z1364,(R (R Z5111 u84 84) u117 117),Z1364,Z1364⟩,⟨(R u99 Z2232 99),(R (R Z5649 u117 117) u127 127),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3326,(R Z6594 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z628,(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R Z7761 u104 104) u116 116),Z628⟩,⟨Z1582,(R Z5221 u127 127),Z1582,Z1582⟩,⟨Z2440,Z5814,Z2440,Z2440⟩,⟨Z3545,Z6823,Z3545,Z3545⟩⟩,⟨⟨Z926,(R (R Z4832 u12 12) u76 76),Z926,Z926⟩,⟨(R u99 Z1797 99),(R Z5381 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2691,(R Z6094 u116 116),Z2691,Z2691⟩,⟨Z3754,(R Z6955 u82 82),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4108 u117 117),Z7264,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1195,(R Z4965 u127 127),Z1195,Z1195⟩,⟨(R Z2055 u48 48),Z5548,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3022 57),(R Z6400 u82 82),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4532,Z7577,(R u65 Z415 65)⟩,⟨Z1391,(R Z5133 u84 84),Z1391,Z1391⟩,⟨(R u112 Z2274 112),(R Z5686 u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3382,(R Z6694 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z663,(R (R Z4776 u12 12) u76 76),(R (R Z7846 u104 104) u116 116),Z663⟩,⟨Z1637,Z5271,Z1637,Z1637⟩,⟨(R u121 Z2547 121),(R Z5864 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,Z6857,Z3591,Z3591⟩⟩,⟨⟨Z976,(R (R Z4849 u12 12) u76 76),Z976,Z976⟩,⟨Z1834,Z5418,Z1834,Z1834⟩,⟨Z2828,(R Z6162 u116 116),Z2828,Z2828⟩,⟨Z3799,(R Z6999 u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R Z7074 u80 80),(R u1 Z17 1)⟩,⟨Z1032,(R (R Z4873 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1898,Z5454,Z1898,Z1898⟩,⟨Z2885,(R Z6240 u82 82),Z2885,Z2885⟩⟩,⟨⟨Z292,Z4191,(R (R Z7398 u80 80) u82 82),Z292⟩,⟨(R u121 Z1268 121),(R Z5056 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5602,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6484,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z487 u76 76),Z4723,(R (R Z7625 u104 104) u116 116),(R Z487 u76 76)⟩,⟨(R Z1442 u84 84),(R Z5169 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2342,Z5741,Z2342,Z2342⟩,⟨Z3456,(R Z6759 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4799 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,Z5319,Z1726,Z1726⟩,⟨(R Z2637 u35 35),Z5988,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3666,Z6893,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3999 u12 12) u76 76),Z7107,(R u1 Z38 1)⟩,⟨Z1088,(R (R (R Z4899 u12 12) u76 76) u117 117),Z1088,Z1088⟩,⟨Z1957,Z5483,Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z6308 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4271,(R Z7497 u82 82),(R u7 Z316 7)⟩,⟨Z1317,(R Z5080 u84 84),Z1317,Z1317⟩,⟨Z2196,Z5629,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6548,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4746 u12 12) u76 76),(R Z7695 u116 116),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1498 u94 94),(R (R Z5192 u84 84) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2412,(R (R Z5785 u117 117) u127 127),Z2412,Z2412⟩,⟨Z3512,(R Z6805 u82 82),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4817 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,Z5355,Z1755,Z1755⟩,⟨Z2676,Z6036,Z2676,Z2676⟩,⟨Z3716,(R Z6933 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4048 u12 12) u76 76) u127 127),(R Z7193 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z4921,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5511,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z6364 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4415,(R Z7531 u82 82),(R u7 Z341 7)⟩,⟨Z1373,(R Z5115 u84 84),Z1373,Z1373⟩,⟨Z2242,Z5655,Z2242,Z2242⟩,⟨Z3339,(R Z6610 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z635,(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z7774 u116 116),Z635⟩,⟨(R (R Z1601 u87 87) u127 127),Z5239,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z5830,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3550,Z6829,Z3550,Z3550⟩⟩,⟨⟨Z942,(R (R Z4836 u12 12) u76 76),Z942,Z942⟩,⟨(R u99 Z1808 99),(R Z5389 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6106,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3775,Z6973,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4123 u84 84),(R (R Z7293 u80 80) u82 82),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1205,(R Z4975 u117 117),Z1205,Z1205⟩,⟨(R u57 Z2089 57),(R Z5576 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z6410,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4547,(R Z7586 u116 116),(R u65 Z424 65)⟩,⟨Z1395,(R Z5140 u84 84),Z1395,Z1395⟩,⟨Z2282,Z5700,Z2282,Z2282⟩,⟨Z3388,Z6713,Z3388,Z3388⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4781 u12 12) u76 76),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5277,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2563,(R Z5869 u117 117),Z2563,Z2563⟩,⟨Z3596,(R Z6869 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z980,(R (R Z4854 u12 12) u76 76),Z980,Z980⟩,⟨Z1838,Z5423,Z1838,Z1838⟩,⟨Z2834,(R Z6176 u80 80),Z2834,Z2834⟩,⟨Z3806,(R Z7025 u116 116),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7081 u80 80),(R u65 Z22 65)⟩,⟨Z1046,(R (R (R Z4879 u12 12) u76 76) u117 117),Z1046,Z1046⟩,⟨(R Z1920 u117 117),Z5462,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u64 Z2895 64),Z6254,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z296,Z4211,(R (R Z7418 u80 80) u104 104),Z296⟩,⟨(R u121 Z1276 121),(R Z5060 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,Z5609,Z2166,Z2166⟩,⟨(R u126 Z3197 126),Z6500,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z491,(R (R (R Z4733 u12 12) u76 76) u84 84),Z7637,Z491⟩,⟨Z1447,(R (R Z5179 u84 84) u117 117),Z1447,Z1447⟩,⟨Z2347,Z5750,Z2347,Z2347⟩,⟨Z3472,(R Z6777 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4803 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1738,(R Z5326 u127 127),Z1738,Z1738⟩,⟨(R u99 Z2658 99),Z5998,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3689,Z6898,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4012 u12 12) u76 76),Z7129,(R u1 Z42 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z4903 u12 12) u76 76) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1969,(R Z5498 u127 127),Z1969,Z1969⟩,⟨(R u121 Z2949 121),(R Z6328 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4299 u117 117),(R Z7503 u82 82),(R u71 Z322 71)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5088 u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u99 Z2217 99),(R Z5639 u117 117),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6560,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z606,(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z7732 u116 116),Z606⟩,⟨Z1557,Z5205,Z1557,Z1557⟩,⟨(R Z2425 u48 48),Z5790,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3521,Z6810,Z3521,Z3521⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4823 u12 12) u76 76),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1759,Z5363,Z1759,Z1759⟩,⟨Z2680,(R Z6048 u82 82),Z2680,Z2680⟩,⟨Z3732,(R Z6940 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4064,Z7221,(R Z163 u12 12)⟩,⟨(R u7 Z1143 7),Z4934,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z5517 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6380 u82 82),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4448,(R (R Z7544 u82 82) u116 116),(R u71 Z361 71)⟩,⟨Z1378,(R (R Z5123 u84 84) u117 117),Z1378,Z1378⟩,⟨Z2256,Z5663,Z2256,Z2256⟩,⟨Z3355,Z6660,Z3355,Z3355⟩⟩,⟨⟨Z647,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R Z7808 u104 104),Z647⟩,⟨Z1606,(R Z5246 u127 127),Z1606,Z1606⟩,⟨Z2507,(R Z5837 u127 127),Z2507,Z2507⟩,⟨Z3568,(R Z6837 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z4840 u12 12) u76 76),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5396 u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u126 Z2813 126),(R Z6114 u82 82),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3782,Z6983,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4140 u84 84),(R Z7299 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1223,Z4989,Z1223,Z1223⟩,⟨(R u121 Z2117 121),(R Z5580 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),(R Z6430 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4615,(R Z7592 u104 104),(R u65 Z431 65)⟩,⟨Z1401,(R Z5148 u84 84),Z1401,Z1401⟩,⟨Z2310,(R Z5707 u127 127),Z2310,Z2310⟩,⟨Z3417,Z6723,Z3417,Z3417⟩⟩,⟨⟨Z705,(R (R Z4785 u12 12) u76 76),Z705,Z705⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5290,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5956,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3610,(R Z6879 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z984,(R (R Z4859 u12 12) u76 76),Z984,Z984⟩,⟨(R u99 Z1848 99),Z5429,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2840,Z6192,Z2840,Z2840⟩,⟨Z3824,Z7055,Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35286 ok35286)
