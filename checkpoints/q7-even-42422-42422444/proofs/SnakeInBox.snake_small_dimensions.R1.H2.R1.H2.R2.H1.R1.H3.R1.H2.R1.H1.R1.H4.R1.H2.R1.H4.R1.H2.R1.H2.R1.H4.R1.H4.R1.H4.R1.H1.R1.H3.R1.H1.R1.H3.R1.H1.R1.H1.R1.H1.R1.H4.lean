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
private def s33398 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 774704900767809564) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490495625) (lf 9150566955237920948296) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291503) (lf 747672307484590088) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 1026919677798285323) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 105560230330408) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 1117019159881777254) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 747674506507845644) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626131) (lf 10469851164) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023605) (lf 9150422829054728552500) (lf 66524816023605) (lf 66524816023605)) (node (lf 1117012018962530504) (lf 1130488178931875862) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227927) (lf 909808493958610964) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 12483280954) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 8043645209526441345082) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542276) (lf 138000521101360) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342661) (lf 7453367402570055188518) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597573) (lf 14630871130) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 8043645193033766928412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982156300426) (lf 954875279644983372) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129454063665) (lf 8781415865796572561416) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980976582794) (lf 1026926277485690944) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388643) (lf 1026937269984591912) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 1103483072902791176) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056413) (lf 792710505600253964) (lf 2056413) (lf 2056413))) (node (node (lf 10256777044238822162438) (lf 868392) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414164371814629402) (lf 9150566944242804670516) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029609626) (lf 1130496975293464602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227943) (lf 8781397859094644441110) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 125357748158536) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 1026922978078392378) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911015) (lf 1130525565012131902) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 1071950177185366058) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 1116978477548142603) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 9150566931048665137180) (lf 11611234445) (lf 11611234445)) (node (lf 1062970472097464516) (lf 8855419056655101018196) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056437) (lf 972852292208951304) (lf 2056437) (lf 2056437))) (node (node (lf 1187857) (lf 1117009263874179083) (lf 1187857) (lf 1187857)) (node (lf 34638441930775) (lf 131948912394280) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748119) (lf 1103466580496564236) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 6125012668180596998164) (lf 3187075) (lf 3187075))) (node (node (lf 85231410240267290920763402) (lf 100067638165556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 8855274924974350483510) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913148743045081579550) (lf 138002265882656) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506477) (lf 7453232287984164061210) (lf 3506477) (lf 3506477))) (node (node (lf 15235113123) (lf 119860995244116) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 9150539929242110165056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 134704670769240) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162463) (lf 1071957873766760504) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9740205152083120300038) (lf 837764098019508268) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449600047) (lf 918833285130780712) (lf 7449600047) (lf 7449600047)) (node (lf 1827023) (lf 1080981566769725526) (lf 1827023) (lf 1827023)) (node (lf 2007269) (lf 7969660049559096819724) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 131949851967499) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 8855337969871575646252) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 1130525561656688652) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 8191102047635353419796) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539877081226) (lf 119858981978166) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 954863185017077814) (lf 35738356162593) (lf 35738356162593)) (node (lf 1802456) (lf 1130525563401519142) (lf 1802456) (lf 1802456)) (node (lf 3277113) (lf 107759119400992) (lf 3277113) (lf 3277113))) (node (node (lf 88858040197222780681601030) (lf 131956025983066) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 126458200178888) (lf 9150620994035402981440) (lf 126458200178888) (lf 126458200178888)) (node (lf 16175177901) (lf 5682263782215928414216) (lf 16175177901) (lf 16175177901)) (node (lf 3441003) (lf 118754235842640) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 57728185999369) (lf 9150359765465805717532) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 9150611991234194735176) (lf 1663051) (lf 1663051)) (node (lf 132507192058063) (lf 6494001586253917896712) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81000833945388945089052676) (lf 1116991671687872523) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131954281685164) (lf 918844280247222312) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430134419) (lf 1117024657439916144) (lf 14430134419) (lf 14430134419)) (node (lf 8121032793) (lf 909804095509102604) (lf 8121032793) (lf 8121032793))) (node (node (lf 117108525670533) (lf 11543085096) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 8486367063997741006900) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275482) (lf 1130500273559961622) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 81370840432660) (lf 3162395) (lf 3162395))) (node (node (lf 6375612447) (lf 117660629778496) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 8855301948771138011194) (lf 14161633475) (lf 14161633475)) (node (lf 15906676933) (lf 1103486374658949176) (lf 15906676933) (lf 15906676933)) (node (lf 3195211) (lf 909818391173873702) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 1138794) (lf 1335443) (lf 1335443)) (node (lf 837764100167843978) (lf 864776898818342940) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921925) (lf 981896877409255500) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124990128) (lf 7231952413996934955016) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 385035) (lf 105562445430848) (lf 385035) (lf 385035)) (node (lf 6863008549520194945170) (lf 1117010363385823272) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510330671253) (lf 1130511267736879112) (lf 121510330671253) (lf 121510330671253)) (node (lf 137455329968348) (lf 7453313345080875483148) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 118208171532435) (lf 100067101294636) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911276699) (lf 98964503085108) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 1130514567479771162) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 909809593470238742) (lf 3408169) (lf 3408169))) (node (node (lf 10625612834976808796176) (lf 136352864600136) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747322053) (lf 1080966172667363386) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755045) (lf 1130514570298343492) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 882802290967740464) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155205) (lf 94567328481320) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 85770363551772) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1026937271729553492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 1071931485487693832) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 1117012562409111563) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 131949851967528) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577667287) (lf 1103473177566429196) (lf 16577667287) (lf 16577667287)) (node (lf 3252619) (lf 7453178241490100633620) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769747) (lf 125356405981236) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405495) (lf 7527136373262611120182) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967070927) (lf 16845176864) (lf 14967070927) (lf 14967070927)) (node (lf 3244337) (lf 7969876230037792391194) (lf 3244337) (lf 3244337))) (node (node (lf 12148121733) (lf 131955623329876) (lf 12148121733) (lf 12148121733)) (node (lf 14430052547) (lf 9150548936441364922432) (lf 14430052547) (lf 14430052547)) (node (lf 66528037642281) (lf 5460866824533992112136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3514795) (lf 972881980096708670) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13422895236) (lf 1026915279751708683) (lf 13422895236) (lf 13422895236)) (node (lf 35737416605737) (lf 864791188308672552) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843418185) (lf 1080983765792981082) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523817079) (lf 5682272791614206427148) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 10469310492) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 954857687458938924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248486510664) (lf 1130488178797658132) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326221) (lf 7010591491709087449108) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 131953610063926) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362477601) (lf 8855419040162426601526) (lf 4362477601) (lf 4362477601)) (node (lf 7181492323) (lf 1103478677137915946) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 765703203097755686) (lf 3473723) (lf 3473723))) (node (node (lf 88859811120685952352403462) (lf 131956697071716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 105561572851776) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994217999302828) (lf 6789068426640514777096) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3285391) (lf 1071975465952804952) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 12214951990) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 7527091322972686172188) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 1035937873914544200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 7453232278088559411208) (lf 16040902862) (lf 16040902862))) (node (node (lf 95118293082253) (lf 1116992771199516683) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691421747) (lf 1080973869248479272) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1130485978969063432) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 6494001588452941152268) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954848892909928580) (lf 12885426216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565532897460) (lf 900818889976905780) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610379350171) (lf 1130514567211335702) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490077) (lf 693636808134836246) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 12885770304) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 900822188511789114) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012188368994) (lf 1130525564609478712) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3178833) (lf 1071947978162110502) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 1138814) (lf 1089541) (lf 1089541)) (node (lf 1351106279510458380) (lf 7896161312436369653788) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920104460) (lf 1080976068272013388) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 855758701360300040) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 1026932871938015243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387139475112869908) (lf 119855223881768) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003002017000365523092) (lf 1130522262853320712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 882782498147827724) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117658348609682) (lf 116559775957036) (lf 117658348609682) (lf 117658348609682)) (node (lf 1126004372998078618) (lf 7084387493895012302902) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810637) (lf 1130534358689366042) (lf 1810637) (lf 1810637)) (node (lf 3195179) (lf 765696601867157530) (lf 3195179) (lf 3195179))) (node (node (lf 1368227) (lf 119860458373196) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 9150485886046581620800) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454243913) (lf 138002265931850) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277145) (lf 7453367412465659838520) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1613957) (lf 125351036780555) (lf 1613957) (lf 1613957)) (node (lf 3288719399) (lf 864785690750451752) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 1080980467258097748) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 6124985642184786214924) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 125352782102539) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 819749698637578284) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976631447) (lf 1130500272888872972) (lf 122609976631447) (lf 122609976631447)) (node (lf 3350935) (lf 828743699054985236) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 136351522422836) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299327646) (lf 864791191127326774) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122610245099727) (lf 1103478676869480486) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375413) (lf 828753594659684384) (lf 3375413) (lf 3375413))) (node (node (lf 98967590551684) (lf 125358687682646) (lf 98967590551684) (lf 98967590551684)) (node (lf 15503909065) (lf 981890278997311552) (lf 15503909065) (lf 15503909065)) (node (lf 108807751488355205487591464) (lf 6124949611188743929864) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457381) (lf 107759119499332) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106507) (lf 1080958476085461003) (lf 106507) (lf 106507)) (node (lf 62125695672337) (lf 1035930175722176552) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716465226540187664) (lf 1035953267077333092) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523800663) (lf 675616915288408076) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 105563585773596) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 9150566939844758159404) (lf 1515577) (lf 1515577)) (node (lf 136903762043093) (lf 1103483073708097556) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260687) (lf 7969822183543728963604) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230805) (lf 109963645616186) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953567408) (lf 1026920779055136822) (lf 12953567408) (lf 12953567408)) (node (lf 15504007363) (lf 138000118448170) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 7231952430489609371686) (lf 3277119) (lf 3277119))) (node (node (lf 126456052375714) (lf 136354877866086) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729259970569) (lf 8043699260418551283784) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929871) (lf 666607518621007880) (lf 62129856929871) (lf 62129856929871)) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691347020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831861283) (lf 8043618171436002656284) (lf 58827831861283) (lf 58827831861283)) (node (lf 113813212455107) (lf 1080973870188331080) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856913457) (lf 8781397851398063046664) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552966797) (lf 102263910383674) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550840499) (lf 981896874993221672) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522515988) (lf 1130494775062216712) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905573990584) (lf 8191102043237306908684) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 954862087519248516) (lf 14362001448) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136352328261812) (lf 9150539922645040398388) (lf 136352328261812) (lf 136352328261812)) (node (lf 122610245001371) (lf 137998776467478) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 6272640665065582018582) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 112163608428616) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 8855419042361449857082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 1130511271360757822) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293521) (lf 882798992432857130) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409392645) (lf 864776899690758172) (lf 1409392645) (lf 1409392645)) (node (lf 164929965760524) (lf 8043744272225569259548) (lf 164929965760524) (lf 164929965760524)) (node (lf 121509793849485) (lf 1117004866230616140) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 7969876220142187741192) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 1117004865827602443) (lf 1302667) (lf 1302667)) (node (lf 12148170901) (lf 125352782102568) (lf 12148170901) (lf 12148170901)) (node (lf 12618104422856315822162) (lf 1130534357481406472) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 991345) (lf 972854492306014220) (lf 991345) (lf 991345))) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 8043618185729653817398) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 134702522892320) (lf 14832738461) (lf 14832738461)) (node (lf 3326251) (lf 972862187813208090) (lf 3326251) (lf 3326251))) (node (node (lf 11476983971) (lf 131955086458956) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 9150503900445091135552) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273269289) (lf 1130534361910591562) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440987) (lf 909828286778523704) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 136347495235595) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 94565113888808) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 9150566962934502342742) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 8456585227) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 837764097147093036) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577650839) (lf 1103492968776024076) (lf 16577650839) (lf 16577650839)) (node (lf 3227913) (lf 999880487445200916) (lf 3227913) (lf 3227913))) (node (node (lf 6862900449933387776138) (lf 109963377180726) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015844192414) (lf 900819989488533558) (lf 105015844192414) (lf 105015844192414)) (node (lf 14899970264) (lf 1130507971215212582) (lf 14899970264) (lf 14899970264)) (node (lf 3506485) (lf 96764002959392) (lf 3506485) (lf 3506485))) (node (node (lf 1026919682631024772) (lf 136353804124246) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 15503909071) (lf 8486529200181396406336) (lf 15503909071) (lf 15503909071)) (node (lf 1630363545428901930) (lf 7453115184498247565320) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457383) (lf 972888576092667978) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1155211) (lf 94566456066059) (lf 1155211) (lf 1155211)) (node (lf 91882494582086001678942224) (lf 900825483422728232) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 1117019159479009382) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 6789095450437302304780) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 1116987274044571692) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368585) (lf 134700107169812) (lf 14564368585) (lf 14564368585)) (node (lf 3227925) (lf 7453367392674450538516) (lf 3227925) (lf 3227925))) (node (node (lf 120956816408724) (lf 126456320278586) (lf 120956816408724) (lf 120956816408724)) (node (lf 5033730115) (lf 1116992771602710582) (lf 5033730115) (lf 5033730115)) (node (lf 57731139264581) (lf 1130507971886301232) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178821) (lf 8191183122324250886182) (lf 3178821) (lf 3178821))) (node (node (lf 26940786663433) (lf 1032298) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745161) (lf 7896161336625625464904) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324327) (lf 693629111553441800) (lf 69826438324327) (lf 69826438324327)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 31339370061833) (lf 1116978477548240924) (lf 31339370061833) (lf 31339370061833)) (node (lf 14564270217) (lf 981894678385999944) (lf 14564270217) (lf 14564270217)) (node (lf 110620845065368920025317422) (lf 792708304429383688) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 24740957888517) (lf 98963160465419) (lf 24740957888517) (lf 24740957888517)) (node (lf 132503030833297) (lf 1080969471201902632) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 1117024657037197418) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 765688905285763084) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 131951865233436) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279119913) (lf 837768495193604148) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794139) (lf 137998775877654) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 8191264177221939052564) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 109964048269376) (lf 2214846491) (lf 2214846491)) (node (lf 1663171) (lf 8412580091001303466042) (lf 1663171) (lf 1663171)) (node (lf 195720049893444) (lf 1130525564072607792) (lf 195720049893444) (lf 195720049893444)) (node (lf 3408201) (lf 882796791798988838) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1204363) (lf 15301959780) (lf 1204363) (lf 1204363)) (node (lf 102815948431523) (lf 8486367050803601473564) (lf 102815948431523) (lf 102815948431523)) (node (lf 981896882577490058) (lf 9150548943038434689100) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7583965233) (lf 6789194527430081380360) (lf 7583965233) (lf 7583965233))) (node (node (lf 7527046286980775231620) (lf 105560230330379) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 1117009263874179112) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 1130504670667014152) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 792710507210866700) (lf 2007277) (lf 2007277))) (node (node (lf 10256777044239291965446) (lf 16107044904) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1414164371814563866) (lf 981883683269722164) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224362949183415074970) (lf 1130500273828397082) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260711) (lf 7453367393773962166294) (lf 3260711) (lf 3260711))) (node (node (lf 999903581552459926) (lf 126457259802696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289283) (lf 1035930175990972474) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577781927) (lf 134702925938750) (lf 16577781927) (lf 16577781927)) (node (lf 3473749) (lf 7010591507102250238000) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122437) (lf 85771236130844) (lf 1122437) (lf 1122437)) (node (lf 15906218155) (lf 981870489130188828) (lf 15906218155) (lf 15906218155)) (node (lf 990904631520952460) (lf 9150566961834990714964) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 74773770665992) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 1117010363385823243) (lf 1140957193) (lf 1140957193)) (node (lf 31339772698647) (lf 136347495776296) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967054551) (lf 1130488178260787212) (lf 14967054551) (lf 14967054551)) (node (lf 3195139) (lf 6272586620770541846548) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 105565196386356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 9150422830154240180278) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357382577569822) (lf 16844980256) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522861) (lf 747682205907861530) (lf 3522861) (lf 3522861))) (node (node (lf 12148121763) (lf 125358553464916) (lf 12148121763) (lf 12148121763)) (node (lf 8412670170696942895236) (lf 954868682575216704) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738601) (lf 1130534363252768862) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277151) (lf 882809985938522174) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9664798852) (lf 864785695783780396) (lf 9664798852) (lf 9664798852)) (node (lf 1450033) (lf 1116991671687872552) (lf 1450033) (lf 1450033)) (node (lf 1958095) (lf 1117010363788755030) (lf 1958095) (lf 1958095)) (node (lf 2007253) (lf 8191020978444014092300) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 131950724497520) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 9150485875051465343020) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 134699570495500) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 747678908983590932) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 125356540198966) (lf 1286173) (lf 1286173)) (node (lf 4362592305) (lf 8043744286519220420662) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 134701315325990) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 111057654333472) (lf 3359035) (lf 3359035))) (node (node (lf 88859811084653856798556166) (lf 136354072559706) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 126458200178882) (lf 1035933475868033088) (lf 126458200178882) (lf 126458200178882)) (node (lf 15906676941) (lf 666607513789169672) (lf 15906676941) (lf 15906676941)) (node (lf 3457387) (lf 122052770775120) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 155655) (lf 10469212171) (lf 155655) (lf 155655)) (node (lf 10920940896786848227366) (lf 774704906270769180) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 58829979623499) (lf 1026930674659786824) (lf 58829979623499) (lf 58829979623499)) (node (lf 16108085478) (lf 6789149491433807593480) (lf 16108085478) (lf 16108085478))) (node (node (lf 81000834017446539126980612) (lf 98964502642699) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131953275011216) (lf 954873077803057192) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698569923) (lf 1103458883646619656) (lf 14698569923) (lf 14698569923)) (node (lf 8121032761) (lf 972854491231813644) (lf 8121032761) (lf 8121032761))) (node (node (lf 117110136348821) (lf 12080021544) (lf 117110136348821) (lf 117110136348821)) (node (lf 136901614297269) (lf 9150449850652492824628) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224209946) (lf 1103483073842315286) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 8781623037976501747732) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 119859653066816) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 9150449853951027707962) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260036) (lf 1130507972423172152) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375437) (lf 972868784883367974) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 16107266160) (lf 1597587) (lf 1597587)) (node (lf 102266058326154) (lf 9150485866255372320796) (lf 102266058326154) (lf 102266058326154)) (node (lf 44535388921869) (lf 8855464088253328293964) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124990128) (lf 828737103596027912) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 385055) (lf 963880277192015879) (lf 385055) (lf 385055)) (node (lf 1482805) (lf 117656200593448) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 1130514566271811592) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523735135) (lf 8191183108030599725068) (lf 8523735135) (lf 8523735135))) (node (node (lf 118209782145171) (lf 105564659515436) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 9150666023434607001652) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 137999044706330) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 82470352060438) (lf 3457321) (lf 3457321))) (node (node (lf 1297071879269629968) (lf 13422805064) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 125907840344261) (lf 102263037968442) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 134703328395332) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 96764003221552) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 100059182333963) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 9150666010240467468316) (lf 15906218125) (lf 15906218125)) (node (lf 1062970472097415308) (lf 1117009263874359380) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023651) (lf 5534689831825006821388) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 125351439925259) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 136347898544168) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384919) (lf 1130494775330652172) (lf 14564384919) (lf 14564384919)) (node (lf 3260675) (lf 7969687075554907602964) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 126455917625396) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405471) (lf 7822284278442500816950) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070879) (lf 138004682096672) (lf 14967070879) (lf 14967070879)) (node (lf 3260721) (lf 882790196339834906) (lf 3260721) (lf 3260721))) (node (node (lf 15369412781) (lf 136353669906516) (lf 15369412781) (lf 15369412781)) (node (lf 15503794371) (lf 963875881829974080) (lf 15503794371) (lf 15503794371)) (node (lf 62129453998121) (lf 5534653800828964536328) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375461) (lf 909834882237677636) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13422952585) (lf 1026915282369413164) (lf 13422952585) (lf 13422952585)) (node (lf 26941055115281) (lf 918834384642424872) (lf 26941055115281) (lf 26941055115281)) (node (lf 12396576851988690042896) (lf 1117012562812010586) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 6124994649384040972300) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 9150548925446248644652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549304248486494280) (lf 137998641659924) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3162383) (lf 7231952420594004721684) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 136351656640566) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 9150566945342316298294) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 1130500274902138922) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 6789194543922755797030) (lf 3506491) (lf 3506491))) (node (node (lf 127005875298467) (lf 136354743648356) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 9150666030031676768320) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999)) (node (lf 3309935) (lf 1071978764487688286) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 12483387450) (lf 286739) (lf 286739)) (node (lf 32438747504683) (lf 819740902544556060) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 1117002666804592712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 747672310303211528) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 864793392365174842) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959857203) (lf 1117002666804314152) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369477) (lf 1130488177992351752) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905708437720) (lf 6789149493632830849036) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 954862087519248530) (lf 13422362664) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1116998273120780468) (lf 7896125296833490157620) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510733373595) (lf 137998776270870) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178785) (lf 6125012669280108625942) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 131954281152576) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 918836587021303866) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 134702523285560) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211601) (lf 7010555475006696325162) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 774704907143184412) (lf 872488965) (lf 872488965)) (node (lf 164929965760554) (lf 8043735265026314502172) (lf 164929965760554) (lf 164929965760554)) (node (lf 1495237412451287052) (lf 112158642618444) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 855758702970912776) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 112157300195339) (lf 1187979) (lf 1187979)) (node (lf 169328347856916) (lf 1035953265466703912) (lf 169328347856916) (lf 169328347856916)) (node (lf 9003002018649834291348) (lf 1130525561388253192) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1040505) (lf 882782499758440460) (lf 1040505) (lf 1040505))) (node (node (lf 117659959222418) (lf 117659287601196) (lf 117659959222418) (lf 117659959222418)) (node (lf 1126004372998013082) (lf 7379535399074901999670) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810589) (lf 137999849668640) (lf 1810589) (lf 1810589)) (node (lf 3244331) (lf 828746997589868570) (lf 3244331) (lf 3244331))) (node (node (lf 1400995) (lf 125358016593996) (lf 1400995) (lf 1400995)) (node (lf 125907571875973) (lf 900825487046672448) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243881) (lf 1130522267282505802) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342681) (lf 882806687403638840) (lf 3342681) (lf 3342681)))) (node (node (node (lf 73735) (lf 131948911853575) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 900814488306286632) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 1117009264277127252) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 6272559594774731063308) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 131948912394251) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 7084387488397454164012) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 1103483073171226636) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 855765297221861396) (lf 3547567) (lf 3547567))) (node (node (lf 102815008776339) (lf 12080627764) (lf 102815008776339) (lf 102815008776339)) (node (lf 105565935583414) (lf 9150449851752004452406) (lf 105565935583414) (lf 105565935583414)) (node (lf 122610245099679) (lf 1130500274633703462) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391797) (lf 882796790993436704) (lf 3391797) (lf 3391797))) (node (node (lf 125356406571170) (lf 126458199326806) (lf 125356406571170) (lf 125356406571170)) (node (lf 14430101699) (lf 8855419045659984740416) (lf 14430101699) (lf 14430101699)) (node (lf 61030076604459) (lf 6272523563778688778248) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506533) (lf 972885278631592004) (lf 3506533) (lf 3506533)))) (node (node (node (lf 221195) (lf 1080958477897957420) (lf 221195) (lf 221195)) (node (lf 62126769446953) (lf 1080966172666970152) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396716465226405969936) (lf 9150666049822886068324) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800631) (lf 675616916899020812) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 109961632350236) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 1080958476085968940) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384969) (lf 1130504671472320532) (lf 14564384969) (lf 14564384969)) (node (lf 3293455) (lf 8191183112428646236180) (lf 3293455) (lf 3293455))) (node (node (lf 121506572230797) (lf 116560715481146) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624272048) (lf 1035927978309894198) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 1130525563669954602) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 7453313359374526644262) (lf 3309887) (lf 3309887))) (node (node (lf 15436529831) (lf 15436071014) (lf 15436529831) (lf 15436529831)) (node (lf 57730333810761) (lf 918844282260521032) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826572574823) (lf 6124994647185017716744) (lf 69826572574823) (lf 69826572574823)) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 14227767307) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 837755299711893532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 1117002667207360584) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211025) (lf 6494019600652427411464) (lf 7584211025) (lf 7584211025))) (node (node (lf 6346382602072256233604) (lf 1116994970222805003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170915) (lf 1026932871938015272) (lf 12148170915) (lf 12148170915)) (node (lf 12544182333624451366932) (lf 1130496974085505032) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056411) (lf 747674510937079820) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 14630469672) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 954862085505450036) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1130534358420930582) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326241) (lf 6789149499130388987926) (lf 3326241) (lf 3326241))) (node (node (lf 14966579355) (lf 116561655005256) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115943860034904068) (lf 9150566947541339553850) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007335) (lf 1130514569895690302) (lf 15504007335) (lf 15504007335)) (node (lf 3342673) (lf 93465468338218) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 918820095219302428) (lf 4630618117) (lf 4630618117)) (node (lf 11879686315) (lf 9150548916650155622428) (lf 11879686315) (lf 11879686315)) (node (lf 130305886871693) (lf 8043744303011894837332) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 882780300735184904) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 112158642372619) (lf 1695883) (lf 1695883)) (node (lf 12416622741) (lf 1080990361923141672) (lf 12416622741) (lf 12416622741)) (node (lf 12618104419557713788950) (lf 1103463281961631756) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 991297) (lf 999876090070286348) (lf 991297) (lf 991297))) (node (node (lf 50031738724379) (lf 131952938975276) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 8412553067204515938358) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 138001057775648) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 84669374922778) (lf 3375405) (lf 3375405))) (node (node (lf 12013854883) (lf 136353133035596) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 918839885556187200) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642341) (lf 16442523728) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473755) (lf 101162049732664) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740061023700435124228) (lf 136348770959400) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449468971) (lf 1116987273641295912) (lf 7449468971) (lf 7449468971)) (node (lf 1695947) (lf 981902374967394390) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 9329164394) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 8486367059599694495788) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1130514566540247052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 81370840039444) (lf 3260681) (lf 3260681))) (node (node (lf 8043492070650799079562) (lf 112162400469046) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 8855355989767643299894) (lf 1581121) (lf 1581121)) (node (lf 14899970264) (lf 1130514568285077542) (lf 14899970264) (lf 14899970264)) (node (lf 3522869) (lf 855785088431357984) (lf 3522869) (lf 3522869))) (node (node (lf 125356406571140) (lf 14362329174) (lf 125356406571140) (lf 125356406571140)) (node (lf 117661570236610) (lf 1026926276613275712) (lf 117661570236610) (lf 117661570236610)) (node (lf 1630361895557480490) (lf 630578719991365640) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539303) (lf 111057654382666) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1269899) (lf 94567329153068) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491191824) (lf 981890277923356712) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107619411) (lf 126452293779558) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 7010456379322219577356) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 119857237147676) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 7084369478396991160372) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885013) (lf 134700107366420) (lf 16711885013) (lf 16711885013)) (node (lf 3277077) (lf 882786896194338836) (lf 3277077) (lf 3277077))) (node (node (lf 120956816408716) (lf 12483117114) (lf 120956816408716) (lf 120956816408716)) (node (lf 1614019) (lf 7379562422871689527354) (lf 1614019) (lf 1614019)) (node (lf 1603338648727339076) (lf 1103489672657010736) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195205) (lf 828753597881057318) (lf 3195205) (lf 3195205))) (node (node (lf 57727649128487) (lf 136355548954736) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532535098593321028) (lf 9150539933640156676168) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 61030076833871) (lf 6125012661583527231496) (lf 61030076833871) (lf 61030076833871)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 57728186064937) (lf 85770363011100) (lf 57728186064937) (lf 57728186064937)) (node (lf 119310502109321) (lf 8486529204579442917448) (lf 119310502109321) (lf 119310502109321)) (node (lf 110621361578709332567638062) (lf 74773770272776) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 42334217805837) (lf 98965375500340) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607889) (lf 1116998268757737512) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698602707) (lf 131949851967594) (lf 14698602707) (lf 14698602707)) (node (lf 1117028512710705334) (lf 828739301008474124) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 117110136283283) (lf 136349911810076) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023593) (lf 7527136372163099492404) (lf 66524816023593) (lf 66524816023593)) (node (lf 52232909840411) (lf 1130494776001740822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 909808495569223700) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 112163071557696) (lf 2214846487) (lf 2214846487)) (node (lf 1728707) (lf 8486367067296275890234) (lf 1728707) (lf 1728707)) (node (lf 15906676963) (lf 134701986414640) (lf 15906676963) (lf 15906676963)) (node (lf 3457353) (lf 7969876236634862157862) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335435) (lf 15435874315) (lf 1335435) (lf 1335435)) (node (lf 94569476931722) (lf 864776897476165660) (lf 94569476931722) (lf 94569476931722)) (node (lf 981897982089117834) (lf 963882478899740748) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192107185) (lf 792708308187611144) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 647185) (lf 105562445267008) (lf 647185) (lf 647185)) (node (lf 12550824099) (lf 116556688949288) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 1130507969201946632) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 7010591487311040937996) (lf 2007261) (lf 2007261))) (node (node (lf 84023517546408279781031942) (lf 16643981352) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 1026919679543509044) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956382669815962) (lf 1130504671874973722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309863) (lf 882787995705966614) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976808796176) (lf 13422641224) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840311491) (lf 8855473085556978401338) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846502) (lf 138001460822078) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490133) (lf 828759095439196208) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221568645) (lf 94560953106439) (lf 13221568645) (lf 13221568645)) (node (lf 11879686285) (lf 1026906485403975708) (lf 11879686285) (lf 11879686285)) (node (lf 1062962225558880396) (lf 981901275455766612) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 972852293282758664) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 119856096428122) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 8456585256) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653084887) (lf 134699569905676) (lf 135804653084887) (lf 135804653084887)) (node (lf 3219847) (lf 6789095454835348815892) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897477251082) (lf 109963242962996) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 837769594705231926) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357382309134366) (lf 138003608223776) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3178801) (lf 7010591495007622332442) (lf 3178801) (lf 3178801))) (node (node (lf 15369347235) (lf 126458065109076) (lf 15369347235) (lf 15369347235)) (node (lf 8412670172895966150788) (lf 8043744292016778559552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139051561) (lf 134706147213416) (lf 57731139051561) (lf 57731139051561)) (node (lf 3318163) (lf 882809987549134910) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109960827576452) (lf 918828887084204043) (lf 109960827576452) (lf 109960827576452)) (node (lf 35737416622125) (lf 98964502642728) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 119855224012890) (lf 16040845519) (lf 16040845519)) (node (lf 2007221) (lf 666609717644263436) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 136347898544139) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 8855355984270085161004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 1103512759985618956) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 765693307493105684) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 126456051843126) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592289) (lf 963870384271835190) (lf 4362592289) (lf 4362592289)) (node (lf 6913040483) (lf 137999850209318) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 130849266532384) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120682653817520134) (lf 14630764634) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1080969471202246720) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 6124985639985762959368) (lf 15906676909) (lf 15906676909)) (node (lf 3506539) (lf 130849266532432) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548871) (lf 10470121500) (lf 548871) (lf 548871)) (node (lf 10920940896786378440712) (lf 7527082315773431414812) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 58829979639883) (lf 8855473093253559795784) (lf 58829979639883) (lf 58829979639883)) (node (lf 16108085454) (lf 7010510420318724866056) (lf 16108085454) (lf 16108085454))) (node (node (lf 81000834017453136398098442) (lf 98965375664180) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 131954281685136) (lf 1026930672914726952) (lf 131954281685136) (lf 131954281685136)) (node (lf 14698569875) (lf 1130480481410842632) (lf 14698569875) (lf 14698569875)) (node (lf 66527500640313) (lf 76972793528332) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117110136283269) (lf 12214255656) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184567) (lf 864790092957876276) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558295504352788506) (lf 1130504671606538262) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 999880488116797460) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 125357211287616) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 864793391492759610) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1130514569493037112) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 91266445082662) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 16644137080) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 918820093004709916) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 9150611993433217990732) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175186096) (lf 828737105206640648) (lf 16175186096) (lf 16175186096))) (node (node (lf 647199) (lf 1080973869248479243) (lf 647199) (lf 647199)) (node (lf 169328549208114) (lf 119853881704488) (lf 169328549208114) (lf 169328549208114)) (node (lf 9003002018649834406036) (lf 134699301863432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523735103) (lf 828739304229896204) (lf 8523735103) (lf 8523735103))) (node (node (lf 118209782210711) (lf 109962706092076) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816351084699) (lf 1080962875072053300) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 1130525562596212762) (lf 14832853149) (lf 14832853149)) (node (lf 3522857) (lf 1071939182069088278) (lf 3522857) (lf 3522857))) (node (node (lf 1335331) (lf 116561923440716) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 9150666026733141884986) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273498665) (lf 1103500669115629636) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211609) (lf 1071953475720249392) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1220741) (lf 105562444922920) (lf 1220741) (lf 1220741)) (node (lf 1062946280693907596) (lf 1116978477951549468) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 116556689129556) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 5682263784414951669772) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 1080989262411497483) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 9150395803058917769260) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1130496974353940492) (lf 135804250415255) (lf 135804250415255)) (node (lf 3285391) (lf 747678904554356756) (lf 3285391) (lf 3285391))) (node (node (lf 102814874558611) (lf 12080463924) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691372703) (lf 8043645207327418089526) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967038159) (lf 1103475378334548006) (lf 14967038159) (lf 14967038159)) (node (lf 3309873) (lf 972862188887408666) (lf 3309873) (lf 3309873))) (node (node (lf 15369347205) (lf 14228111444) (lf 15369347205) (lf 15369347205)) (node (lf 14430101705) (lf 8412697187890150195264) (lf 14430101705) (lf 14430101705)) (node (lf 66527500509225) (lf 5682227753418909384712) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391845) (lf 909834883848290372) (lf 3391845) (lf 3391845)))) (node (node (node (lf 109960827576452) (lf 94565113888779) (lf 109960827576452) (lf 109960827576452)) (node (lf 62125695672361) (lf 100064014286888) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901283135817486237712) (lf 8855473108646722584676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147479) (lf 7231799293808627335180) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 100066027552796) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 981879283881033772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384981) (lf 1130494775867523092) (lf 14564384981) (lf 14564384981)) (node (lf 3211535) (lf 7453313349478921994260) (lf 3211535) (lf 3211535))) (node (node (lf 1279038238836817932) (lf 12214845494) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624272048) (lf 981884782781349942) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 1130507971483648042) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 792724800862027814) (lf 3522875) (lf 3522875))) (node (node (lf 12215181474) (lf 15301853284) (lf 12215181474) (lf 12215181474)) (node (lf 57730333745221) (lf 1080969472141819968) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856929895) (lf 666607517010395144) (lf 62129856929895) (lf 62129856929895)) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 12885426183) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 7084387479601361141788) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 109959619362888) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584211049) (lf 7969741112153366380552) (lf 7584211049) (lf 7584211049))) (node (node (lf 112711552868493) (lf 918836587893719098) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 109959619084328) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 137997836353544) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 7231871351402665394188) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 954862087049461892) (lf 13690830888) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136351858475188) (lf 9150503893848021368884) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610245066955) (lf 1130525562327777302) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 747680004065984534) (lf 3211553) (lf 3211553))) (node (node (lf 6375858207) (lf 136352327729216) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 954865384040333370) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238713586335782) (lf 138001058168888) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3244369) (lf 828755795293700138) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 810733704162213916) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510458380) (lf 9150539909450900865052) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886871749) (lf 9150666036628746534988) (lf 130305886871749) (lf 130305886871749)) (node (lf 974899) (lf 7453367386077380771848) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 112159515033676) (lf 1302673) (lf 1302673)) (node (lf 169328549208084) (lf 1080989262411497512) (lf 169328549208084) (lf 169328549208084)) (node (lf 1761367) (lf 134699302060040) (lf 1761367) (lf 1761367)) (node (lf 1040497) (lf 8191264172823892541452) (lf 1040497) (lf 1040497))) (node (node (lf 117659959279767) (lf 119858310889516) (lf 117659959279767) (lf 117659959279767)) (node (lf 1126002723126591642) (lf 7527109351664846848054) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832804045) (lf 138000118136864) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 855768595756744730) (lf 3260715) (lf 3260715))) (node (node (lf 1466531) (lf 126457528238156) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 7896125303430559924288) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755017) (lf 1130525565817438282) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 882806689014251576) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 131948911853579) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 981879282806915112) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 8412697199984778100822) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 6493920523659648335884) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 136347495776267) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 8043618180232095678508) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716439) (lf 1130507969470382092) (lf 16577716439) (lf 16577716439)) (node (lf 3178761) (lf 909808493555613716) (lf 3178761) (lf 3178761))) (node (node (lf 120407194820755) (lf 102266795671606) (lf 120407194820755) (lf 120407194820755)) (node (lf 105565935583390) (lf 864791192469504054) (lf 105565935583390) (lf 105565935583390)) (node (lf 1004422578034032798) (lf 1103483074916057126) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424565) (lf 91264834125856) (lf 3424565) (lf 3424565))) (node (node (lf 125355869618308) (lf 14362165334) (lf 125355869618308) (lf 125355869618308)) (node (lf 15503843523) (lf 9150566950839874437184) (lf 15503843523) (lf 15503843523)) (node (lf 1630363545429098570) (lf 6493884492663606050824) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539301) (lf 999906876395864132) (lf 3539301) (lf 3539301)))) (node (node (node (lf 352267) (lf 1116987273641295883) (lf 352267) (lf 352267)) (node (lf 62125695639569) (lf 1116994970222805032) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728595) (lf 1080989263351119972) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 6125012663782550487052) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 112160655638556) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 1116987273641803820) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885015) (lf 1130507970007253012) (lf 16711885015) (lf 16711885015)) (node (lf 3326223) (lf 828743702276407316) (lf 3326223) (lf 3326223))) (node (node (lf 121506572181645) (lf 117660227125306) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953518256) (lf 100064014712886) (lf 12953518256) (lf 12953518256)) (node (lf 1035953273856082082) (lf 138000118644778) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 828753596270444582) (lf 3350935) (lf 3350935))) (node (node (lf 126456052375714) (lf 16107044970) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933703852041) (lf 9150503904843137646664) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574799) (lf 675614716265152520) (lf 69826572574799) (lf 69826572574799)) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 14228217940) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 9150422815860589019164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 7896161338824648720460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210993) (lf 765686708812726280) (lf 7584210993) (lf 7584210993))) (node (node (lf 7526974222789667537028) (lf 1116994971498381370) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170899) (lf 1117004865827602472) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 1103478674856214536) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056379) (lf 7453250294686092181516) (lf 2056379) (lf 2056379))) (node (node (lf 10256632915856606773254) (lf 15301640232) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 963869284760207412) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 137999044313114) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162407) (lf 7453232285785140805654) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 117661166649416) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342723) (lf 981886981804605498) (lf 112713432342723) (lf 112713432342723)) (node (lf 16577847527) (lf 138001460625470) (lf 16577847527) (lf 16577847527)) (node (lf 3375445) (lf 972870984980430890) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 981870490002604060) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 963856090620674076) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 9150548947436481200212) (lf 121509793800333) (lf 121509793800333)) (node (lf 1666396739890462770) (lf 909801896888844296) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695903) (lf 112159515197516) (lf 1695903) (lf 1695903)) (node (lf 1098979476296319124) (lf 1117019159478976552) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610110882003) (lf 1130484879725854732) (lf 122610110882003) (lf 122610110882003)) (node (lf 925761) (lf 1071933684510949388) (lf 925761) (lf 925761))) (node (node (lf 50031738740763) (lf 136350985551916) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 8486340043499488362550) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451415) (lf 138001460477984) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440941) (lf 6789149501329412243482) (lf 3440941) (lf 3440941))) (node (node (lf 15235080355) (lf 13691240524) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 7896161332227578953792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454227529) (lf 134706147213392) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490139) (lf 1071957873766563896) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 8456044555) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 94566456066088) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 1080981565830152278) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 7453151215494289850380) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 96766755176584) (lf 1117024657037197323) (lf 96766755176584) (lf 96766755176584)) (node (lf 105015642742935) (lf 9150449846254446313516) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 134699570298892) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 6494001592850987663380) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539944263818) (lf 116560447045686) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356228145) (lf 9150503894947532996662) (lf 35738356228145) (lf 35738356228145)) (node (lf 1818844) (lf 134701315129382) (lf 1818844) (lf 1818844)) (node (lf 3408183) (lf 101162049536032) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 125358956118106) (lf 1368103) (lf 1368103)) (node (lf 126457663258818) (lf 1035933474525855808) (lf 126457663258818) (lf 126457663258818)) (node (lf 16175177957) (lf 8190984947447971807240) (lf 16175177957) (lf 16175177957)) (node (lf 3309929) (lf 999910174930747466) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1400971) (lf 918833289358835764) (lf 1400971) (lf 1400971)) (node (lf 91882494649641645491159056) (lf 1026926274868150312) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430150867) (lf 9150666050922397696102) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 7453178237092054122508) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801187861) (lf 125354795368476) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136297) (lf 7527091336166825705524) (lf 66524279136297) (lf 66524279136297)) (node (lf 136903762026697) (lf 137998642249748) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162391) (lf 7969876226739257507860) (lf 3162391) (lf 3162391))) (node (node (lf 990878240020267148) (lf 131953878499386) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 7822284280641524072506) (lf 13624713411) (lf 13624713411)) (node (lf 195720049893474) (lf 1130514568956166192) (lf 195720049893474) (lf 195720049893474)) (node (lf 3227973) (lf 8781478932684030279718) (lf 3227973) (lf 3227973))) (node (node (lf 31338833174537) (lf 16107159664) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532535098123517960) (lf 954873080621727816) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 69826438324303) (lf 693629114774667272) (lf 69826438324303) (lf 69826438324303)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 57727649128457) (lf 7084324429206577840156) (lf 57727649128457) (lf 57727649128457)) (node (lf 118760746287240) (lf 8855464086054305038408) (lf 118760746287240) (lf 118760746287240)) (node (lf 110621361578709332299202606) (lf 6272640657369000624136) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 80999653353768227677749252) (lf 1080962874132037643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 105561572507688) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430134467) (lf 136347898544234) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 855760899175350284) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 10470015004) (lf 99516339626117) (lf 99516339626117)) (node (lf 11511056563710617616424) (lf 8043645206227906461748) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1558297154224275530) (lf 1130496975025029142) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 999880487445594132) (lf 3326231) (lf 3326231))) (node (node (lf 4228128799) (lf 116561118134336) (lf 4228128799) (lf 4228128799)) (node (lf 1859779) (lf 864793390150582330) (lf 1859779) (lf 1859779)) (node (lf 15369789637) (lf 1130534360165761072) (lf 15369789637) (lf 15369789637)) (node (lf 3162443) (lf 882796793409601574) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 868363) (lf 1597579) (lf 1597579)) (node (lf 102266125508746) (lf 9150449837458353291292) (lf 102266125508746) (lf 102266125508746)) (node (lf 1679437) (lf 9150566957436944203852) (lf 1679437) (lf 1679437)) (node (lf 16175186156) (lf 7010591485112017682440) (lf 16175186156) (lf 16175186156))) (node (node (lf 253963) (lf 1116998270033264704) (lf 253963) (lf 253963)) (node (lf 12550824083) (lf 1080981565829988392) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 1103489669972656136) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 7231952416195958210572) (lf 1941725) (lf 1941725))) (node (node (lf 100615985488019) (lf 1032232) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911276715) (lf 1116991671688314932) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810651) (lf 1130507970409906202) (lf 1810651) (lf 1810651)) (node (lf 3326247) (lf 882787997316579350) (lf 3326247) (lf 3326247))) (node (node (lf 1297054836638056464) (lf 131954818023496) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125908377182403) (lf 1035930177333149754) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243941) (lf 1130534361105285182) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539285) (lf 7969876242132420296752) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 94560953106443) (lf 10000375941) (lf 10000375941)) (node (lf 15906250925) (lf 1116978477548781596) (lf 15906250925) (lf 15906250925)) (node (lf 1062970472097464460) (lf 9150611997831264501844) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007219) (lf 999873891047030792) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 1080983764853276683) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855654) (lf 1117024657037197352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881943) (lf 137998104789004) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227907) (lf 7010456383720266088468) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 116560312827956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608588390430) (lf 7379562420672666271798) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14967070935) (lf 16442523680) (lf 14967070935) (lf 14967070935)) (node (lf 3211569) (lf 828747000811290650) (lf 3211569) (lf 3211569))) (node (node (lf 15369412771) (lf 14227947604) (lf 15369412771) (lf 15369412771)) (node (lf 8412670172896167501956) (lf 963875880487796800) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642313) (lf 138004682096744) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342687) (lf 104460584615998) (lf 3342687) (lf 3342687)))) (node (node (node (lf 109960827576452) (lf 981879286095626284) (lf 109960827576452) (lf 109960827576452)) (node (lf 35737416622121) (lf 837769590141796392) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434569) (lf 9150666044325327929434) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 8781316788803793485836) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 136348771008632) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 9150503889449974857772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549287205854937160) (lf 1130534357749841932) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3260685) (lf 792714905257377812) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 12214681654) (lf 18143888236557) (lf 18143888236557)) (node (lf 35737953509409) (lf 981884781439172662) (lf 35737953509409) (lf 35737953509409)) (node (lf 7181475939) (lf 1130534359494672422) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 6789167522324991524902) (lf 3440955) (lf 3440955))) (node (node (lf 88859811120685952419553286) (lf 15301689444) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852101) (lf 1116998268758081600) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906480301) (lf 6493920521460625080328) (lf 15906480301) (lf 15906480301)) (node (lf 3539307) (lf 999917871512141912) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 155659) (lf 327691) (lf 155659) (lf 155659)) (node (lf 89464347826477860678582280) (lf 810733703289798684) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 58829979607107) (lf 9150620998433449492552) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436235982) (lf 7231871349203642138632) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 86321394720901) (lf 100064887128118) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 1035937872303685672) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 1130484879457419272) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872496543862660726840) (lf 6272640659568023879692) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 810733704834072708) (lf 12482723880) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184565) (lf 9150485879449511854132) (lf 136902151184565) (lf 136902151184565)) (node (lf 12765570287405265141786) (lf 1130507970141470742) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 1071938082557460500) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 9150485882748046737466) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 1130522266074546232) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539277) (lf 999890383721447462) (lf 3539277) (lf 3539277)))) (node (node (node (lf 873787397950750852) (lf 1032203) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26941055131661) (lf 9150503880653881835548) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 8855473095452583051340) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175169712) (lf 7231979435594699227144) (lf 16175169712) (lf 16175169712))) (node (node (lf 647215) (lf 981896878281670732) (lf 647215) (lf 647215)) (node (lf 1387139475112869908) (lf 1117012562409111592) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9002984002601856041108) (lf 137997836746760) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523604031) (lf 855760901994168332) (lf 8523604031) (lf 8523604031))) (node (node (lf 100066162565266) (lf 112161729380396) (lf 100066162565266) (lf 100066162565266)) (node (lf 1126004372998078634) (lf 1116991672091082804) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810645) (lf 137999044902938) (lf 1810645) (lf 1810645)) (node (lf 3162411) (lf 747682203089240090) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 117661435084876) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 1116994970625966138) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642343) (lf 134703328591940) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227993) (lf 855785091249979448) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221666949) (lf 112155286634507) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 837764092583575592) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 9150666041026793046100) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 666609712812425228) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 1117018059967332363) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 810742499382820908) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038163) (lf 1103478675124649996) (lf 14967038163) (lf 14967038163)) (node (lf 3318163) (lf 765693303332274196) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 131953475846196) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309471) (lf 8412580088802280210486) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967038111) (lf 1130496976098770982) (lf 14967038111) (lf 14967038111)) (node (lf 3326257) (lf 792724797103849504) (lf 3326257) (lf 3326257))) (node (node (lf 15369412741) (lf 119861129461846) (lf 15369412741) (lf 15369412741)) (node (lf 15503843529) (lf 8486484164185122619456) (lf 15503843529) (lf 15503843529)) (node (lf 108807456308923179341512744) (lf 630578716770140168) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424613) (lf 972885277557784644) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1138699) (lf 94567328989228) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 864793387331960872) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226540220432) (lf 9150621013826612281444) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147447) (lf 7453160222693544607756) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 8855419034664868462636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 1103478675661520916) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244303) (lf 828743700665794580) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 105565599039546) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567416) (lf 8855464076158700388406) (lf 12953567416) (lf 12953567416)) (node (lf 15369789603) (lf 1130514568553513002) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 7010591501604692099110) (lf 3244351) (lf 3244351))) (node (node (lf 15436406946) (lf 131956831289446) (lf 15436406946) (lf 15436406946)) (node (lf 48933166948361) (lf 1116998269160849472) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574827) (lf 8191020976244990836744) (lf 69826572574827) (lf 69826572574827)) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 12885426187) (lf 548899) (lf 548899)) (node (lf 58827831894059) (lf 7527109337371195686940) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 9150666034429723279432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913489) (lf 747672311913824264) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552835717) (lf 981886982677020730) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 954875276826345512) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522516036) (lf 1103473177297993736) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 747674509326467084) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7822230220957683957892) (lf 14227767336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136352328261814) (lf 918833288486420532) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066907) (lf 134700241584150) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 82470351667222) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 12885934144) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 981886980462428218) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911075) (lf 1130534360702631992) (lf 16040911075) (lf 16040911075)) (node (lf 3260753) (lf 828755796904312874) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630585349) (lf 837755301926486044) (lf 4630585349) (lf 4630585349)) (node (lf 164929764409356) (lf 954848891365916700) (lf 164929764409356) (lf 164929764409356)) (node (lf 112713566560397) (lf 1080976069211586636) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 882780299124572168) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 1080976068271767563) (lf 1695889) (lf 1695889)) (node (lf 12416622771) (lf 1117018059967332392) (lf 12416622771) (lf 12416622771)) (node (lf 52232775720983) (lf 137997836943368) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040449) (lf 76972793921548) (lf 1040449) (lf 1040449))) (node (node (lf 963870386419851410) (lf 125355869110316) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 7822257256844736544822) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 138000520839200) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 909811792090497050) (lf 3309867) (lf 3309867))) (node (node (lf 1859747) (lf 13691076684) (lf 1859747) (lf 1859747)) (node (lf 117111747289221) (lf 8043699256020504772672) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500754985) (lf 138002266128458) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391835) (lf 909828285167910968) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 131950724382760) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1035922479140667432) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 8855419057754612645974) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 6789068428839538032652) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 136348770959466) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 9150422824656682041388) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967038103) (lf 1103489670241091596) (lf 14967038103) (lf 14967038103)) (node (lf 3211529) (lf 972858889278324756) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 105565330604086) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565935550622) (lf 9150485880549023481910) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967087321) (lf 1130504672680280102) (lf 14967087321) (lf 14967087321)) (node (lf 3473717) (lf 91266444738592) (lf 3473717) (lf 3473717))) (node (node (lf 125356406489220) (lf 131955757547606) (lf 125356406489220) (lf 125356406489220)) (node (lf 15503909059) (lf 981890280339488832) (lf 15503909059) (lf 15503909059)) (node (lf 1630363545429098538) (lf 7231754255613330292744) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359079) (lf 1071964470836527172) (lf 3359079) (lf 3359079)))) (node (node (node (lf 614411) (lf 1116987274916986924) (lf 614411) (lf 614411)) (node (lf 91880723694654925561987088) (lf 102263037575208) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839167571) (lf 1117018060370149476) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 6272586616372495335436) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 116558702215196) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 9150666019036560490540) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043081) (lf 1103489670777962516) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195157) (lf 855765300040679444) (lf 3195157) (lf 3195157))) (node (node (lf 86321998758028) (lf 125356808634426) (lf 86321998758028) (lf 86321998758028)) (node (lf 1597507) (lf 1080963974583681078) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1130534359763107882) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7969822193439333613606) (lf 3547567) (lf 3547567))) (node (node (lf 31339370061863) (lf 16643981418) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729796874249) (lf 918844283602698312) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574767) (lf 675614717875765256) (lf 69826572574767) (lf 69826572574767)) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 14630469643) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 837755301054070812) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 927853687049044106) (lf 9150539935839179931724) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856716849) (lf 765686710423339016) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046280383705464964) (lf 102263910547514) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 112158642372648) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522401300) (lf 1130500272620437512) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056429) (lf 765688909446594572) (lf 2056429) (lf 2056429))) (node (node (lf 10256777031044682629126) (lf 15435874344) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371814629418) (lf 8855419039062914973748) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675162) (lf 1130494776270176282) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211559) (lf 747680006884605974) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 119860189937736) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 9150611983537613340730) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941351) (lf 1130522266477199422) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 999892582744703018) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 85771235967004) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577771) (lf 8855419025868775440412) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 963886876946251860) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 909801898499457032) (lf 2023669) (lf 2023669))) (node (node (lf 113260302041226) (lf 1080980466318344203) (lf 113260302041226) (lf 113260302041226)) (node (lf 1499191) (lf 126452293746728) (lf 1499191) (lf 1499191)) (node (lf 14564384979) (lf 1130485979237498892) (lf 14564384979) (lf 14564384979)) (node (lf 3162371) (lf 5682272796012252938260) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 11543756844) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211759) (lf 837769593363054646) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364418591) (lf 134703328296992) (lf 69825364418591) (lf 69825364418591)) (node (lf 3457325) (lf 7231871359099246788634) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 117661971955796) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 8043735284817523802176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454227497) (lf 138004682096720) (lf 62129454227497) (lf 62129454227497)) (node (lf 3539291) (lf 999900279326097464) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605864921497911300) (lf 810742494416699403) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 819754091852234792) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 117656200757334) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 666609716033650700) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 1117024658312331376) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 864785694911365164) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 1103503963892465676) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 6789149498030877360148) (lf 3326217) (lf 3326217))) (node (node (lf 8043618171440365453450) (lf 117659958689846) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356228129) (lf 918834387998048310) (lf 35738356228129) (lf 35738356228129)) (node (lf 1818840) (lf 137999850012710) (lf 1818840) (lf 1818840)) (node (lf 3522871) (lf 972885277557686304) (lf 3522871) (lf 3522871))) (node (node (lf 56628540153895) (lf 14630600794) (lf 56628540153895) (lf 56628540153895)) (node (lf 126458200129730) (lf 8855473088855513284672) (lf 126458200129730) (lf 126458200129730)) (node (lf 16175177933) (lf 630578721601978376) (lf 16175177933) (lf 16175177933)) (node (lf 3359083) (lf 1071967769371410506) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1663115) (lf 981883684142137396) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 1035933474257109032) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 1080990362862747750) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 7969687071156861091852) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046450943836164) (lf 126454307012636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953542185) (lf 819754096684089396) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711885001) (lf 1130534358286712852) (lf 16711885001) (lf 16711885001)) (node (lf 3211543) (lf 882786897804951572) (lf 3211543) (lf 3211543))) (node (node (lf 120956816359564) (lf 136351925076026) (lf 120956816359564) (lf 120956816359564)) (node (lf 14161584323) (lf 7896071256936496496698) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339076) (lf 134701986218032) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260741) (lf 855775195645329446) (lf 3260741) (lf 3260741))) (node (node (lf 57728185999399) (lf 16644030584) (lf 57728185999399) (lf 57728185999399)) (node (lf 14564270277) (lf 963880279876485192) (lf 14564270277) (lf 14564270277)) (node (lf 69826438291535) (lf 693629116385280008) (lf 69826438291535) (lf 69826438291535)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p33398 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10946e18d1b1b72420407285052109435e402870aa1ab084c11d90d38d3e434634e824d219f01f4863508784261a7c34e80b3016a0d5413f9087049a431e0d9822aa10f084c34e80b506aa09fc6c3835b15ea02dc059822d0d36025406b84211b7e352c1ba8cb91b724254166805300ee359c12881f9210d43163c8846aa10b050c233c0b10e16086640286ec8427086484b8d771a96425423380b5034206740cc8dc31a3634c48408cff210a039402a8075217202c4109901d828242dc38444679a96119c34e901d218a21ca529c69d14a5407684b8d7708ce42fc80e82dd1ace095c0d78057057e352c84a8d970d3a431c060835506b60dd40d280db0e2632e436081fd0e3a0782863d0971aee086486790bf203a0b746b3825700ae352c84a8075218e4332867c6a10d3a01e403d817b107e085441b50cd8d3a0d5405f835b089a432e0d280b12193422438950c7a10a352a80ec467217e0afc6a590950d3a346c02a835506b60dd480e811d0dfa1b0438990c5210a0692862c163218634c467f816701b2339a861c69d0d36430603d815c99ff33fc0b3807919cd42fe34e835888cf1a742338d8706d642f61aa90af816a0a1a233d0971aee08641178ce7009201e4127869d0d36352c84a90b51972119c0b1809b016a2bd40ae82bf059e0b346988d1b1ace03940d790ae88cf014c0689095049e01d423381a11b86420485dc0b121731bac85bc6c10e26069a233c24f00ea1a741ac8355059a0d6c2338d66a16b01243a5c0d700c51b360cc907488cf07e4068909500ae069438987170e321b0436486cd0dd61b643a580b100c209f42338dbea167015c0f0871d0d821b540669095215e001402d50b180c632e2857c05703f204740f090ad8e061fa439150ab823a016c854c6fd214b200c36a46f78e2a108e40286f684331a7452790a50432108c853c30906b1108e21181d28433108c0e98d970432108c32a8641057a01340ea81b11ace07dc0fe8cb9206a361a852ca4f2135428640487f0a12f1a7483dc07d044d407606f80e520f5295603f901c94a31b3c3924a4f8d4228060d0855c84331a6c52a8219034206646e18d310a0a2bba10cca5d04321adc5284845807e018a10cca010432346c34e8849108a425c211869b06b60d6415f8a4f02c241be00e802903a9293e6a581631a62039408e86fd0d8236fc38980d303492806424869d149e1a6c52a8a0102ba41ba84ed0871b7d086652c869d149e21240ed8d77042e086442288470d36295484b86a1033a423c698813b1402352c0bd817901ce4274850837521470b3c09750a1833a1a7406c8359017e0afc16e844d1ace36fc0f080d3213f1c9405886cf0de542760ce909b8d3a0d52847c69d0d36423a0edc69d044d074e0e9801f03b542662028068a12f352c84ac1810d3a1a6c0c181851a62346c849c07b211d42460d781e0a11f03bc0b0508d84ee422e05887452113200c37550878d36035413b87450d821bac058844f15dd42160698dbe99ff058c0b2816719fe339c841c0470135420634d845515df40c46dc4ae58d662972211c42315ea1a741a99079197224245778d9706d6361c0fc8ae4a0f3010c0314af58d3a2bce05a835895df07f4572cd6715c706c40f644238d3e19443208fff084632e40218069080a162a211c4230c9219046e38695059a359c100890895c306c40f74a5381b621ce1ba835488473ffc34f86510c82162c5718af510e6189c21148739b8e190434f86510b160ffc52944238d362b844398af315de0eac1d0842315c92bd66e385cd12112b8e32886410d3e162c0288af515c6371c34f8dbf0c4e0fdc57b8cb90c4240146c34af590ee1a6c5788af507560e8483c507f804241f601681d0a0f741d4698507995ce108e211840b1b7141de35086530c820ebc25550758d3a1a6c839c07b02c141c62308554a0df04ec698506d8d3a18443afc0bd06a90ea633183a90a6a12aa369c6d30ebd06f60dd81bd0cb941ae32f84fd0d251d4e4038752a0d3199414b82bca0cf19f432f830d0d2d4196810802ea0c701240ea506188f212623f9c7f30c791e863fe87a0a0bf197c34a476b8f7a1f243b5505d8f3a1ed640487b4a0b71a9c31350598f72142282bc65f0d254156299817aa0a712e43ce87a990121ea2828c69d06620ccc15282248eab1ff43aa504f86e2413614280bea09711ec2845049805200ac2ba50458a724112823c1c104494116049817aa08719443218ff694a7171c2e48a52a083137c81fc477092d40f600e802b077d40ee19a903980fa06cc112503789ae133c07c503581b6018a819c383200140c603f845b07061092817c0e7021d40b6087802903ad40ae13c90298e3a200c3a243358d3a0cd2813c3dd0cfe0f6a812c7e90e05408e05d802ea04306d40db865ca03f116c1ed501d88ba109280dc6930cf219ec1f150198c4e405e23280bea02b03b424750138a62111a808c44f08dd1f0640187c0a01f039c088500d8a62112a34cc4ff0d31402e2f386a8a013197c34c50078d3a2eaa802c0db00cd400e4018790a00301fc22d841c9fff1a842b04ffd995614146594ffb890e12247fcc1cf038e00ba7fbc5390d513fd63fd87cd900e1f327f9c5310d513fc6205850c83eb16840fa4fef81ee056a7f6c481090600ba0fac1b903e9082e0ef82f90415) (ReplayFast.packedGroup 6 0x340a874c6c103021a7488646c184c61b022ffc0570de21c8c05885ff03d1086610e80b104321cc2397c8030e5d203e18481d28d831b0440790e7808601a2407c4031ffd1b06873821300de1b04874821300de439c36080d1101e326c03a8a59224307ec65b480f8d3a01f4113824121a51b060fc880f0d82249c2fe89208d931a6c8188d6e8d8307e4068805704aa02c437586ef0d821b2436a872100b6249c49080070bf2078a52cc05704aa02c437786c90e421bac36087450d3a06bc86d909119ce163415f8a5906a62b141ad85f304f9439e03782130d36439c86f8c9503f2433402b825500ee115c05886eb0dde1b0436487450e42448469a912380fa1a74113822b045a06b4673512180ae095434e85d32122436c56282bf0be60d4c1ad827ca23f1fe43904a578ca219242d28a56a1cf015c12a869d0086018c05a80d706aa434c6638d4306b6425c03890e7045e34d288ec71722371fe436c51198d3640c4655406f8d3a01bc88bc19d221b0b3c1ac4d918d821c4c0d4406f8d8a01bc8888d05221a0614699406f8d3a01bc03980751a3e353c0cc8d90a2230304888510d8d8a341402a8213222e095405886eb0dde1b0436487130e0234cc88680550d3a047415f835306b606aa88bc69b08ae44568188d5aa227015405890ef0249444606680c719322114665510d81be0394886510f81aa02c23b1c8090ec544363668d1ea21702f41ac51098d3640c25f3cbe70d662fa2883cbdd17be17cc5f45105830a062c68e46e3900a1b8a881d08b04f1428631e90a10f954406024809a8e3f01d402b81af21b6087438f90ff900a1cc2876d0ed0e4143f602b90da9a1b118468650fb8dd6200c3704ba780f200fc04d4ba38d3a2e9c2f78ba2a1f31a8401f804102f91b4605886d10de943de37780b0a1eb11742aa50f3835a08aa86dc1af03c5423e34e86550c920bac1ba83529a1b1a6c6864d91a0ea00a41154d0d89ae1552503c69b08ae40c46be487380f6423a362c87321a6425c1098a830d8a281c6664aed8e020472560c0df01ca1b346904a079ad6031c03882550d3a0dd469a835306aa0b740c081a10332341c6b98aed1a411b1610988731506434c350869d00ea096c86d837506a60d5415f82dd030206840cc817b158208bc6c884591a1a031c11786c51a0634041b38a069b2335146968d91140f059c50346c580aa096c03a80b10dde1b2438080550d36047400980e50d8a43c68188d289583331c65f8ce11986034402a845901ca42c2539cac1042a29ca875c05b000a0472873c0d508a6439a3a6c74d016143a62298caea1b7084c4398a8321b63342872c04100c5436e12d80750d3a0dd469b835306aa031416e8181034206646848d831a462bb622c816721b52a0e1668ae290e706c457682130d3a29c44398181034206740cc837506a60afc54150b1a1d602c26c0c7f90e012f7e5f68be50bf22f7a541d0e900f242945418d809b2335141b38d9095070dd4870869f0d3618a48188d0d15020d9c69a8d491a8218648724a8195022a1c2f78a829a1b09546868d3b1a4a015407280d1023a42c4877c70121db1fe437750e980f2429402490e91b0143ae3789025023943a603190e91946081465b4d81a1c234dc6918d6b1a12360c12d805501ca116408e87010d921bbc05880d31b0121ce34e8872a1d3080c1038d94a1cf02c430f874d8de609ec367c6cf0e9943962e98ac09a2b345469681931a0134560c5818f1a29438e2e98d10a1c301cc03a8d20a1bf03540668caea1bb200c37e50db80aa42ea86cc05b211302c484486d4a19b40c46a050b19a1a364402a845901612bb616681ec8e1f1fa438746c584b601d434d84570ba62bb410e87310d8a1bb405880d11a3a14146a24a718d3a02d44394a598d3a085453b85f914e1295e52c8a5d0bf2295a852c69d037208aa500ca0106a942561668352a10f40a413b4ce784a2015c34e80b1211a1bbc1ad86c906a61c8415f81e08427339c8438213045a1a741208245009235dc6c38075049e42540c081a1033a370c68d8d4b2102015406880b10dde1b2439090a51ace42c4846909121670d6c15f8352a14b42540c08ce7042609046bb8075048a361c12781a11b8642040ce8d1b00aa352c06880b10dde1b2438081991a6203940d881ed057e047284acce70426091434e909506b20d541668374a12b352c6738213048a361c8668cb9048235dc6b3805721b2093c03a822d0d3a4254859835306b6427238ed0a50e3943666738213048a361c024908721b2359c858c1f9216143666738213048a361c0d881ed059a365c10190cd197143560c5811ca19b339c02490cca167339c10982451b0e07e41208d77035e015c068824f045a0afc0f090b30e3a346c36082cf0e8a365c1b38276a19b421c031508590061c72673cce701724332673cce71a96031403890d51aee421486681a1033a06646e18d1b1a62059c07280552102425485c80b104ae359c0f682bf023a42de85b86fca19b084c8698d4b19ce08b434e835506b643340b18167218634c2866c0c5212a01c40d287150d8a1b8c0438031006640d465c5085a1aa35dc6738d4b018a42540389087005206c43668d671a62015c12b8167219a339c6a580290d9a34c40b390d51aee06c46b3825700ae00b4062909500e21a6c05e81a1033a)) (q (ReplayFast.packedGroup 6 0xcee1ad917f0d4205ec19d919900e61a848bf817b00a606048cc91470dfa200c36a87030fd21c8c8cd81f90e021fe438680e502c646540a181410a0a454c8678d83042206848af519b8196060405e80532156016c128825704be001c86781e522ce16343088d76a333032c8bf8181233242ac12882571a46459c6905199a2fe07e48cc519582c6032c0c09195232f1fa438c81a6a32b032c36d9195232d46668a98d22a32b1c8c350917f02f61a6c8188007233207e48ca51998196060405e80532156079412e825f0b1a366c3088212a32f1a848bf817b00a6016c0fc9109232b454c6be433ba2fe058c065811b0302014c34d8d1f00e603948a387030e021fa43fc86f10e1a05040a1911500e6060432a86490a0a35840d082ef1ab22d4419d840d0161464e12c824f1af1370e05e8457231a370a8c8c5d31b69463e029803707e20172894c69b225146362d08610a31709846bb51898196033c6a1518786c209f28c2cd9b05823632303c181016a1ac430383470c260d6c146518381721a7484881e121e743cc69a50ab80a643ac3e2872503c2004c00390aaa1d7014c36e870521d54606856811ca103116484050eda1da079a8bfc19b228145f634d869d16da0cf459c4d75a2b635d28bdd15b1a6945e60658d48a19302c486481aaa2ef35e41628d08a2eb095c0d780750de21c8c05881e90b1a17ec30890811b8545ce34e908ea2e32d445c347378f8a1cda867c69d219e35aa6d0c2cf1b4145b68b68d30a2b706cc8ad516f833e131c098516d863a35da3bec7f90ef945ae0d9824ca2d3039c851516780f21a7411e8226a1f743ec0585165809209048b1c1b303a1458637680b0a00702c423890030dd5457e6b5831d1af1425634e9094a2bb01f4852515b8d3a01f411d8228a2b344740d25157859a0dc28aac6b318e9453e02980c3010e01748a6d11b0dc9451e072811ca26b0c7410d51178d3a44460cc83549a5b01d410d4ce98c1227d634f862682bb01ec350869b0d3a0a1c05a80d902ba201e83a80e902fd19060b0914f222219023b2c8070ec91a5602980cb030a069408e8d810e2d1906324864113f21acc34a497b82c224846968d2313ea324c10181f91a4a347c1668d2706e225ea4facd2d1a46451c674869f222e34ac698862b0c3e27d2696d14719d244d44908c931a5a45341b59156a29b34b40b086550c92453488882e8a29b24848a6816112420b4c8ab51518f361dd4374513f8a7a27e2696d14719d2248434e915506aa06740d08d2d22ae44fc8a851579a4a082469751559a4e25ee34e897aa2a703641228286a2a30aec18c510180f203641229100a28f451c8a7c9f90d6e2642368c6d10f35453668f914b840234ba4bdc9f912f60cf44c8514782c2451c888c30d222145264a689c701fa24028a3c16101f6451c49086410c9234944a683030d2b1a544fb51478c82195418482bc8e571fbc3955145803a00fc89dc17f02bd058689d816112ce0d0c4fc5143816a43928a0c6a10ab944ee34e897a9b431a741b5835282c3259c8a0899102c20dbc85f8199033a349468082c315c6347a0b0c69d02c20d640b09143033206740d08d2d227e0c520b0d1432276349c8a38d7902c2368418a416180f61a6c34e8161228a05726d0c11b033644fc6d051458d4200a400e80e9228a07428a3c26306e14516122817ea2870c3c888d11113f11ede40387b6a27f14ec34d86490ca627e44ef853d227e27528a0c6b713f144fe27a84daa27b1bcc058513b9a4e21cc687479f900e1e7a89cc293055d44d606d90e4a00f08ac6b64b5186b61a745a89135200d44de34e8b8716a32d4419c834317d12d465ba833d16a144d61a08b3ea2671a7c31551318d723212897c293055944968848d9aa243366c22b8da683b701ec0ed51118d6627da847c19906b1365635d8c8690e7065c4394af180f61a6c34e80e902de057a52bc29506860c82037c26315e2084c362806f14ad359669085d31a5101be1318af10d8a01bc0fb82051ac901be1318af10d8a01bc6ab81fb1b29294e05a8a529ffb3ff46494af18d3a423c1aa806f04c60dd2575caf10a7a2baa847c06f04c602f40ce86110b42423a673c24f04a2353a037c26319ce01bc4849121224a44441669117193244b61038d64a22f0104886511199ce098c0379121222e441484b90e10d361a741a9835906b602f40d0860d0c262b8c6828d4f2222358402a824f0e9a44a622a9114a24b1a8434e8179224a0b3457a835903da02e400f809b198623aa892c6a102f234cc68f8ced02ca23aa88bc69d222d448634e819922492e9e06b8ba6a1d311942ae508381d21b32675c0b50172420a661cceb21d232f40b28cc2a1d305ac0b38ce899d733ac68e8169198d339e67390e904c6010c886c69f00c602dc317860c99cf44a487490970d42437c886801d0d9a43848968ce703f23254024804d02f63234647816b11d5428e0ce90a2a21b425c88686cd21c243a486f9129225a4484673512d993607e44844ce784a2015c0d78ce7089a1844306858d0c2640ac86d510d8caa194c014910d033a066407c912b85760742886c0290d3a4432894c69d03020d641aa82cf0612441483a9127805200740e8512183f24482874c6c103021a748749105224b41d4014801d221b0d641aa830903a144168828d010306) (ReplayFast.packedGroup 6 0x18ba52ccd8b0e070b4c57145ffa326094c6b645fba06236d208dc11b2281079684f81e28237046c0cf8d0503ca080468c41e58236067c68281a11a1e340c32a864905de07945a88a070e0645fc680807304ba032c0c080530bf61c943e286f3016210348848d108bf7097434e81e106720d0453b41e58236067c682870322fe340403981a11a1e097468180cb0caa19241778181017a014c34d85ff03c616342fd86111a12346c8188d1108ae02c437586ed10062014370873103ca341c18e85d3044117ee381917f1a0201cc68180cb1a1e0604029826306e244dc6768d1b0bf634ea381c0b90d3a06b40d7822b1a0d17fe0cf811b1a06032c8bf8d0100e634140d08d0f04ba060402987250f8a1bcc058869b1a2640c42278d1083cb45fc0cf8d0100e6340c06580b90d3a089c8b3822d1ac232fa08dc18100a61954324811b03ca2d9c6a18a59066e097416282ef0bfe35d481480c30e06460c663872122ce1fe469a876f19cd40a60c082c504ba17fc855501d8d36115c86647039aea0cdc1b887029b3308b41134a99817a1844306858d0c262a640f34d75a2fe34722ffd17f040234bc10081f9058a09740c080bd00a61a740398d3722f245ec0d7831d168a0d143b787710ff21fa439085ff03d246646a54a5994b2079469e4d3b84be014c06680b10dd61bbc40187f90e8a1c8413e81e30c2617b42c6910699db094405e86110c1a163430981e3153340a413e4a5983ca401c6a28d4316ce45fc05e8d1d19da2a6452c825104ae097c69b8d351a96425c140860c94b345fc68e8073030202f405c80530d3a36641618d3b06d634dc0668a591a961844306858d0c2609f43a487f90e42078c86d90f294b334dc22c912314b234d26a1c1e522fe35d48038d431a39401e0d08d3c9a872d9c0f28ced03ca35d46a2835b1a7a2a665b381e50d421a6c34f869d06a60afc8848d410a0a366412882571a6e34d48b38cc71a86111c2158a989b33014c0c091830e4a1f1438291469aeb0d6c5b381e522fe1c0c68e4d49867a299a381c073058a09740c080b500a6451c38187e90e461cd48c181f91a6e45ec14381af063a08b410d4ced840235225b4c7f90e02451a5b3c1e51a65281e34d869d22fa0ce41a08b9c8dfb1a6c34e8b4d17ae0d0c5c041e5949e079235fc6fd10061c4c0d5433b8db21fe438b81aa83cb0cec8bf81810d7e281c6ba81e51a4e35e4072869502c6059c8808cd483cb060435f8a070676032c05c80530d3a0974855820116ce089c5b480e5228e1a54380816302ce1fe40f2876f06e20d1418e8ceba20233325b4d17f1a5d2d9e50381810d7e35d408d86550c920bbc19d917f017a1a6c5b386411a46456c0f282810c1a34c48188d6496cf0604065825d017a014c34d807301ca451c34a87030e021fa43fc81e50de21dbc1b8828101620d14306831d027645d45b385f116d1281e35f917f067606040298d1f1ab203948a38a070d2a1c04665816302ca1fe4676876f19d609046a7825919cf0c741a246bfa2fe0cec35f8d1f1ab2281c6658ce702c605946768ceb048244048bf8d1f1ab2353c18e8d5306e244b434e8a6e99cf45fc68f80cb030202e434e86c7063a431c6a74a07a2fe347c039833b0196060405c869d02ce06943638719063a1fa46a786e7044e08b401980868d8f0394039901c8d7f45fc0658181017a014c35082c51a4e401c03980e50d7e058c0bc817b19ce069402383710e2e1c643fc87e90d8e1b643808797023e12d4503805d00320f941bb83da940f02d405c80371b32091404f828b084e10dc3098d9d2022366a35fd17f058a349c03990070196046c0c080b50172014c6cf8d9d0d7e00c4019803719aa366404d809d220208b421b91771b3607e4128844f21190cee065811b22fe060405a80b900a61a741ad833b057e0d4c50382c51a4e01cc6738d9f200e367435f8031006600dc66a8d99013a440421b91771b3607e4128844f2112018235fd17f1a4e039403980cb030202f405c80530d421a6c02e86d510061afc37e8019023e0ddc25a84251b3615841bc8d99222b0ffc1ed500781721a740d681af200d367e08d917f034636741fa91150986367a673d17f0d3a0afc1a982c51a4e0394065818100a6058c0d387170ff21b643808ce7023e12d46ce911587ca02f41f58d99219f0dec1ed4ce78d4245fc0bd869d057e0d4c08d80cb00a601840fc915322ed281e1ad869d06760afc1a98d5906720d044c0433b86b6032c08d917f0302014c19d81e51a3e01cc8a386fd0e06200c3f486e10daa1bc450380b1019602d405c8053219e016c01880331996440404d8d530482339a867d17f1a3e01cc1ad80cb016a099c6a99101050e332c1168d6180664652503c69b0caa19248948d6103420bbc6ac917d16a2103488a41e5819645fc0c08d7503ca348c8ad8d2104ae452c85541e5830235d4065805300e6451c38187e90de21c8c0f28a069aeb032c0fc8251215507960298181228e1c0c3f487230dfa200c36a80cb017a433c6ba90ab00b6097c003917503ca46662c686109aeb08046ba519582ce021a8bad15b1aed433e0298181228e1c0c3f487350e461bc403980cb017a02d40d78257016207a42c682870c2208b410e821b22ea17ec18e81a11b4d281e0c080bd219e06bc12b80b103d2281c2c686111b0d))) (q (q (ReplayFast.packedGroup 6 0xb14560c5d3167d2a061f5846a94e70d845c3433b86760182004d14100121b1e350869b08c21b1c2aa4a43858a42aa3b7c25304ba354a364c46506c51b1e2618560882f02dc14642138426369a207c62705190d96019808a8237046c058421f8f2211b210dccdb049a05161178ad2827f0364317411b8dde446c02f4009a312046c05e869b001240c48c68a808013087c8bf811b22ba43840c080bd00a61a6c34e813f0342067c3b78d09001240c410d81450e16201437680b11a86448418e8b9d172e1b1c2fe8d4a828b050c0a280e5063a343a10dc0bd023606843b7917f22ba43840c0805306ca29cc05840099a1204fc0d0821f0d361a740b18a43001240c4890831d173a2e5c2fe86c88013058c5218d09017a046c09f81a10ede067c10f917f22ba43840c080b500a61a6c05886eb0dda200c40286d50e161cc43c4821b2062103c0728147063a366c6cf841700120172207cd0f1a22103c20b4a439a1202f408d813f03421dbc8ae8365148504fe10f917f023645748708181017a014c34e8d0915de1dbc0ce821304b634d46838ac1027e050c386870b0ff22014380871518c904fe08d915d15de342405e876f0426096c69a813f02c62da2577cd090236346410f917f22ba43840c080530d3602c437688050e161e245a8819d04262bbc0a1801501ca341c8188be495df45fc08d915d21c2060402980b10dda20143c4821f027e1a6c675903115de00540728be5882e3442577c69b206204fc675917f02364574870818100a602c437787f90e021bb440287890dd6200c36a821f15de340c6a08417023e12d467a4aef8d3640c40b1917f02364574870818100a602c437787f90e021bb440287890dd6200c36a821f027e059c5f28aed096a33d420b8aee99eb02f4029837700120f6c1f2805c99d7058c08d915d1a6a2da60b38cea96a31bc43f487c30dda20143c487310e1643840c0869b16d205140a1801516a20c746d39031082e366a5a8c6f10fd21f0c5a84b69830202d405c869b02c62d4410d8b691a7a40c40b281671b3633d466a85d3008e1054213809c96d31a6c34e831d173a2e5c81886b12321086e6a58da719fe0c7411681470026086a5a8cd6d1ae62da46bb46f58dea02c22f8c31d0d3a17c210fc11b030202f434d91410342067c10f876f16a234ec818918d22420c746a186c71a01350e68d84571a2134ee8ae918d06c91dbe3b7825904b646346d3476fa2ba35b48c6876e96a3087c8a0819f22fe046c8ae90e1030202f4029869b01621bb4402870b0e6240c48c68a7316a2050400980e50442438c68d4b51a282087c53986eb10061c4c0d08181063a069c69e4a738dde1fe438086eb10061c4c0d0811b22ba35b45398d34843f087c6848b511a0340746a54b5182c604fc0b386c908ae4424577d10119b51b26577844f1b7d0d9636484571aed087e8a081a102364574684821f0ede340210fd1410342342409d816322fe046c8ae90e1030202d405c80530d3602c437586ed0dde200c40287f90daa1c4c38587310f121c04521903106ca352c8038d41081e174c209821f084e021411680a1198d0d9609d8163033e068409f818100a6059c5f29147057e06ac69d8b510ba60d946cd4b51a2fe046c8ae90e100a608845a880071b3e017269dc3651b4d290e8bf811b22ba43840c0805301621bbc3fc87010dd6200c389813f1ada1b246bb91011485346605e869b231a42046e185fa95df1a6c5774d09823602f48c64d019ada096c6d34c65834a42cc8a34be5a20232fa5b4c6b10a852bb6029811e9503046c8ae917f0c8319046b28d30882f174c20b4a73a2fe046c8ae8d210302014c5394a438236457469a917f1a42060402986a1199a05ec0b38a431ae629ce0cf8d07228e1b1c19c81a494871a6c358850514851dbe12c918a8d2b0afc0f645f5a2361e5209fc11b017a04fc2fa8d79231a1b122fac11b22ba04fc6b5917f1a460c7405e869b0d3a40c46be918d1b0e17c62e986ad1755103e12c831d002a005c0a3840f044104fe05e813f06c72d9c306413f827e046c3628d3d06c6046c8ae86c5027e45fc34e8d4b1a3a34d41b8831d170e174c2f84363823604fc36283631a7917c634d90cc868b1adc632413f823602f45b3860d0d8a04fc1a283611b4e18646d2434596ce046c05e860d0d8a0dc409f869522ba17fc8bf90e10302014c2fa85f10362427408d915d22fe45b4698818100a6080c0f68d97057e0b4c1a28d1b16d21dba52cc7f915d917c608d8ae322fe046c8ae90e10302014c2f880b10de21fa43b886eb10061c4c34d82bf068e0d142f7897b17a204ec0d245f5a2fe046c8ae90e10302014c6938da70be202c484686ef040629622f8c5f10bea2fa234ac0bd0c1a09bc13686951502369a34ac26d04de1a74537826d04de02f4306917f02364574540916c827f046c05e8b670c1a1b141b8915d22fe1a6c34e8d0114e62fb45e98b8917ca08546bb8d211ada1ac409f813b068635cc0cf86951a0d29ce8ae869d06c209a45398d6c9a03046c8ae80bd16ce183436285ff06e245fc0c080531a02438434e874d17da2e245f285fd22da369a680c3611b4e340422b91249a030d9c1b0917f1a4e046c8ae90e10302014c05886ef14b329643fc8ae31a1e1c0415f914699db1bac0584ad386c20c745694b678d3e) (ReplayFast.packedGroup 6 0x3254648825d030e0b140a08cb90ba6456c64d414180ee015c004869d195e356422780b10dde1fe4390814103d206b40d7822b193505062c684630c210196032814122ba0514320406580ca366c0a0915d1ada0da467f82130ba634f40048ca5216a1c92032c36906e205048ae80090d3e1a742638cab1afa35046b7821b06c20c7401f80d7171a2e1c03286c9166a36e22f8c1b103a9131e0a0836906e2131c8ae85f10dd60c742fe914100c61a8434d80b5016e15542b084f300d11bae34f862b1ad635dc69a8d7106c2187c3568bec8bfb1a8434d869f0d3a010401f90f9008a330c2248a191436102c50b45f186d233fa263d15d0012327c50386c914e50da63798369001217ec655436982820da42fd915d001232e42f88c9a86d305040a2c463231905060a28d1f00ae34a403b81411a4e1dbc691897b0d3a0dc468e818706c203448a084c70c8234c403e845701621bac401874506d242348c3822d0bda08a40d681e4898f034469383611a3e015c4bd86550c92131c2068d0906d20afc1778a991a19131e03b85fd098e34aa2fec0d1030e015c05886eb10061d141b49186898f1884697436983f634ba0a2c14502820dc469e8cff042635e432886490d3e18a42d28da50c320da45ef42278086019a0a2ca1102821dbc0c680730caa192434e8371044e02e40a28d5b1afa36e46a0805706c2034459e8db5033e0bbc6889137058a2cc45aa831d0bfa17bc6b78d990e9905161138141142205140cf8ad30caa192417783710ede1a742638ad51a6634d46a58d03058a2b0256ac6fd031a01cc1b080d1226e103469d805501621bc43f487711672174c56a8d4e967306346b38d77058a339a263c69d1a86457c8b8414595a60512113c14106e228443b7818d098e356c6be8db91a82015c1b08b39044e35f46a080d100e61a8466d817b02ce28a451285fd21952cf66a08db9031a01cc34d869d21021ac40588bd7171a1bac09d8d90967335f46a083611b720dc434f869d1ade0c745c38b8d166b17bc3158b88898f2b4c2634ad5858a1ab45aa422780fa1a741208226898f05041b88a1115aa051453984c700f2035c577c461017d131e35081450d3619543248461098d29ce004869d1972326c64a85d3063a29ca56acd6b0be2361a508ca1115a701f434e90c69423284405e860d02822d9a508c141142235bc18e8009195635f4350869b06e235041b0821b01ae00fc56980658d361a745c08b8d001232ac3508db50a7a2dfc032855a843735bc6be869f0d3a086a510c6f1016105160a08371140e42d4350869f0d3a09340bd8a21063a2bbc56a85051a8a05146704ad58d361a745c08ad506c208bc6634aef8d361a7469b8cd11b06059c2828a1894431a6c6b58ccd1a6a35cc0b383610a0a2882503c0090d361a7464d8c9f192a3ff418e8a06945b113c8874a11828228b4350869b1422035c01f914115a711942aa856100cb13cc0324a118d421a6c32a864922821194263c5550ac2131c1778a10945b1dbc0c68073001232646578c9b193e015c06a844f01621bc43f48771031a0024350869b192a45041b084650aaa339c2b082c5098e32420a0c141001217ec64947259b3a366c350869f19aa111c0bd842b0e17059c516414182821bce0048ca50bf7010c81a41418caa19240a085fb1ab636fc1778d11058a343c6dc86510c921a7418e8b45167e17e42d28b3c8bf7456c67a86550c9236fc177814115a61944324869f0d3a284431385a5197e0c7457786510c92169434f86270d421a746b38d1b1b8e0b1459e8b35168211042d88401166505060398cf5030202f4308860d0b1a184c0a08d5b1b6e015c12e85fb1a2203941628d0f035e46040f445fb9b62060405e819f1aea17ec05886eb10061e4423883e507d20fcc6d48db306f6132c1ed4141a2b619543248dbf05de33d40398181016a02e400486a10d3e34645088cbf063a1bcc6828c991abe34cc02a80e5007e113c06980b10dda2014385814102c6365c04e46f3816a002437982c5108a3242379c1af00ae02f4308858d03021a8434d869f0d3a2cd459f8b3903d21104206872500961f1437980b11ab210048024cbf816a00244228c9a94231a8434f869d088e05ec508831d166a32fc1628d5f1a66370c6654cbf8d3a340c6898dc3197d28466b88d351a9e3334683842b02ce0b145084dc382ce10ac50b4b358d361a7459f8b3908162cd26dfccf5033e4502560c31d15812b4e0048c9b063a2b4a6d3c6b918d1367e87d808a95a7002434e8c9919222b4c65c4d97888210040334aef8ba62bba6bacdb101a635026acc009192a034c657406d808a01b268ccd1904b2095c6ac4d199a3235b237dc7e90df5359688b917306d60baa52cc05314b202c26b0c61f08d929660298a589aa70d840d24d3b9a76346a6a1cd7d1ad6174c6c345ffa32617fc6b54a5983da1bbc15f8a589a77174c6834d1984ba353a687d15b1add281e1b08b808dfb281c37e4d0986c21bf2680c4630c1933fe231836299eb1b1c8a04ceba1da02c2632c25721212f964028788975301f405f442180fe10822fdc69b08a2113c2fd4ba580a602c437588030daa017c00381e497470a0c05f4b9d90621acc4164b97816243bc08f4b6989e615825a8c69b084b01fc2124aef95de2eac2f98ba895df1a745d18ba495a7)) (q (ReplayFast.packedGroup 6 0x11c2658c19f025d32be0ce836b059e0d4259ec257035e01d402b90f7227a447c39b8b3c995715942c04ca98a06051a652c29f0669328e0d09016875313bc23e83a8993f177c3544c9b80a20efa64cc1a701121b8c38a4c9587020f0a649c2c31431324637c86e4991f42b40f34c8d82ce069a50dc46107b50c1e1838a1a98cb10bc0444bd1816a0d525c4c37b077d2e1e01683c0970340840ea4b7f8cbe1aa25b3c2510b1e186481581e2843f1e1c10f4b55892a03fa5a0c165034d2cfe1bd83e2967b078411082bf06360d4259cc31b06b12cd629a86a89663446c02f4a2d88c60dec1ee47618d961d42399ca2d0e650c1e3918761060d2bc623180be95db0eac2f190430b152b5604391970dcd2b4e1bd83c095830dec1e1438187020dfc32e424b8092092c21f809e9533092c3544a81831e1e1a539c05b149f42a450c42ed85da04c2516d11f14350bb634182e685cb0b9432782ec8c0f116430341a580ae069219dc053067520260388d9e83cb015c0f2480580ae33aa401c07522691ff60678a808ff3114423847f784a6461a3fac071229d1fce32f901a8fdf01348164213830a084a3f6c18515d90d9603883648e3f095c38f47eb80123ff23f4c04d22551a6632f869880bf014c02f405b80a6016a02ec05300b90186029806083c3015c0f0408b80e2022a10ec0750439050e0398142828f01cc0a3408780e2021a209c077082507a602b81e883c7015c0f141e780ae079a092c0550249047e02a811e82430154090412380aa048a08ec0550239104603b8410882b01dc20a408980e20222046c0710119088603a82208bfb197c2fe47cf8ffa1fca3d5c7fd0f551f263fe87ce8f5f1fe43d746f98ff21be23c3c80319d91dde40187868edb1ddc3b6475b8eee1d6a3a1c7770e851cb63bb872c8f7b1f243de47a58f921e923c6c7c90f191c463e487108fc71fbc3f147d98fde1f623c2c7ef0f091f463f787d08d97202436547df90121f7a3ebc8090fad1dd63ba87ec8f8f1dd43e347b38eea1eca3cdc7750f351e063ba87808f8b1f143f547dd8f8a1f723e1c7e90f851ec63f487b08ec31fa43b047198fd21c62361c8050d851dee402877a8c7b1fdc31e47f18fea18f2365c7f10c79006636580188d871b0c00c46af80a6060c06681f9006a05943574a1b80ae319250cc0e500aa435250bc07d208d107603f841c814701e4051409f80f2027a20fc07f083d08ae03e822a844b01f4112422980fa08a2198c69d066112b633184ac8a3f1a6c28f45218d361482291c69b0a45147634d851c813b01e404e409b80f2026a050c0790141162e330858a8967198c25944af8cc612ba255c663095512c633184b0857b199415e46978cbe1a5a199c69d06650cbe34e832e942301ec7f7415b80f6056a0acc07b02b1057e03d815e8a4b1a6c292414188120502503c0092231211633c90568f130e0c80f4773808640123b8c00919711dbe0048cb28e970024658473f801232ba398c00919551c960048ca88e43002465147098012327a380c00919351bf60048c988de7002464a46f180123242377c009191d1bb60048c8c8dd7002464946d980123292364c009196d1b1e36c87f90e2e069a357d15900b50cee1fa833a8d271d5c2ffc7ef0e7d17f627b867b0d251036206816702ca3972206ce8902d23b521b4c5e708810d7601583dc868b43ac160c7c50ee5058616190aa8283019432a8649028221cc6b241418282019434e8a4f06b1050603286490caa0504175819d19e905062fd82bf0282019434e836b06aa0684004869b1ffa02c20a0d15b02810576401870882831a74032836b06aa368488280b90bf6002464c8c9b04ae174c0a08cb881630d145e840658caa1924032887302ba05841b682e90162366c6be8d8d1a2246141ae8a69040a36da0d2d091042a421a058c06502ba05841b486550c9221cc174836d00f600246528c9f1922328c129835d058202c453490a503ee32620b0c065001217f40328009081a05740b0915d0bfe0dc40328369016301dc4398009193e437c6488c9500aa06441b086af191e0384058819b1966115486440b1801221cc648805500ee1a6c8618163034a1c5c38c87f90fd21c04378811f016212d422684550aaa32ca357c0091936327c34f8af101d232341269075045e066c56f86af19650586032800902c217f61b48ca4898f034403b90b914590586032800902c210361b48caa82c3019443986550c920bbc0ae837102c20da61b485fd0d42018c3a580b5098d0da6074914320e9058637e813902c2103403b876f10e6086c0048c99193e437c64882c5032202c437787f90e02084c64782bb0621084e070811c82bb019400486c90426019409c815d02c207b400f802920ea02d4031821322ba00246558c9b028a174c65c415d80ca0da41098065001232ac0a28cb90012457464d85d308ae09644398c9100aa32540c38077195e356405886ed100a1cc43c486c702ba08b410e8017082610ac8a98c8c8d8f1bc43f4877104b2002464a8187057e0d6c1a386b11966066c363421380ca084c00486c986d23292320c6bd035517f6020807b0d421a6c34e9144898f05fc861421380ca21cc32a864905de084c1b4c0db00f61a8434d869d00c6211400e80412275086e02a80571a09084e09c816110e601ec0048c991956) (q (ReplayFast.packedGroup 6 0x174c0d7826b03ca078c38f872704e21dd4301426b84d6087439c90ff0eea458413a860284d709b41358cc30c0546761c5865ca33705ec69580e920e50e2e22f838b083d46663f187baa32b1f7c3a8519382620bba8c8c4090ba915e63a8875b0d9620042bc868ea31b252447e80fd1385462e0988023017d46260f78025017d24a6494808511d9461e34e86a8a30b11f48c1c6830cb946060208068a2ff0e4c89bc5670af518ce3198635226d45f6299855ca2f70e442e0857aa2f31a9c8bbc17b02f2011c04f51758ad6162a8b8c78d0fa536a62c580511b5145b61d083b3005d3c9602580a29d8f3d9c7b985d31ef939c62b3857d1b4b36943ea4ceb99d6017a27bc4f71d8d39b67928e71085239b2792c42b085a3c928b3c2570f0d457e33c905ea2bb13d4763515b902202e41ac836ea28b14c48a25159872a1fc63f8914f8f4a125a89ac7a50fe13b462ee86a89d8b14e4223488f9da23b140b38e5690232044416888f226a1acc43d51458bbe3d1289ac6b91d0e238e35988e29da713e42554ecf8afa3b0e3e887569d0f01e403e8281226939a614882ae911f2044416888f0d66227a6c8c52f09da3642661c7c52279223e8a0888f004a08b43f48e831019223e7618cc3228200940f682151d9e0dac447883f1da639a429791449cd301e403d8e691d0d3b3e05c8ece9da7149c769514b8ea644ba7a2c07f00f2111a79ac5670af93b0e408882d2282452c79a8e83042a3b0a767c35906e13b0e05c83591e8a3a1a741c07d1d863a0c0b381691d9d3a0e761807900fa394c0b28e82a297451440980bb017215842ae84ed0aa9215e35c88569da73b4c41f4811861e05dc40851478b7e15f275fc567042a175a418c67b20ad204e03f807b0a523afa408c811101a204c011801b061e043c05c835910620d0c74351458046006c08851418a6601e403d817aa26f1264788c2af19c31d6c3d3417780f2008c00d807b19c205da75fc47f0a4539a689b82c51d7e3c440b58e68998702e4661513b8066016a89bc07900f63cbc760816b1ce944d62f0824ca25b085419285d71eb71f8c3b44f318fa215ea761c07900fa01ec73b8f3102d63b0a7a2c88f0686236a769c13b11893a967528f449d0f01e403d8e7b9cf63d6c76981691d0d1d963b2875c9e6b1acc4214e7b9cf63cd2895c6650d5144a6019805d229a0d92763c67b0d2d39ee763816b1cf53d6e0b281671cb13a2e0b48e8a9d4b3a940b38f5aa24b06e40f75123a31e2a86854811c952f012c04f4a8b95422a5c1c88a8a838306fc0e0865ca24319740e08334a23301d4127913ca22b03945cb510f80ee11543c34f3f9e8210b479f5107840e07dc7bd510585b204ba87dc047047b036411e809ea1f306641958158a1e7118c1f050ef847641ea7b6c02b21223fb408841f783ee38940fe8f6ca1db3ab401c8ef483ef08140fb82031c2d438e35d8be298ff1acc35c8c7ea1c318b486a50db8d721acc60c50d597da435435a86b717d5435664486bd17dd2fb635c86b30d762fb26bcc4851af1356e29984ed08fa356a866c5670b01432e0288c94a18f2ea405f807b0669430e21584291cb51cbe33d84f520ad1056019842b011104f60268114802f16840f8400d88ae174c12d80c908560224370872f0eee104c20a800d002e351409e8220810f453404350b9819e113c5cb4b55807a2d52859c32906a5429607080e51c992e5e02a8b96a13f08bc0d78d2ca13b014401750918ae24236340865ca10f02dc0f7801f00cd420630f827ca08f065c0778136a087130c816c46107c136e622d8db886a306641958350a0570cac11450298492407e06c809ea03b0d2414f832ea03714e404c817ea00f15942be50058fae1f2a7fec52f0d513fbe29784aa9dab19f482f4ea1890a147a08cc0e902b1044e08c801d02253a2632b858a9b8f152420f4dc388fe12aa6dfc4fb1b3d36e61c183dc9b6b192482b4db38d361aa21e3c5dd0c5d0ef61de8021078d36c602584371b530df41df4da58eb60ab26d0c5470ab5367e294847f0959367614c83349b371e7c3e6857b0c6e125a6ccc47f0961365e34182e89b2311f42564d878fbe1cea6c1c5ef0bb135f62968d7982a2147a6bbc07300ee353c23c877b8f721e8424c439987321dec3c94d758ade15b40174d7388fe14720b6c0fd02d935c63a182369adb0a041b84d6b850218aa6b3c2930649359603b80751abf159c2ed4d5b821612b26a7c4790a19352e195908e9a8b01dc22b87869a870dec88a4d418096027269ec421084a0df48064d3b857601340eb4d37819e030c0668ea09a6700e402a80c51a66084c69ad0dd0dc134ce0b580869a63199433081d69a5f00dc066820707e2017a695c53302fd349e293853102b6007404e4d23807e027268fc19701de0562224c5e70891347628b8a109a3702dc3064c9f993e0a2a68cc0f505320562689c191058a0472688c4850a4e151c28e4d0f83a6075414d82bc9a1b032401d842f01151a361f9868d0ba1342601580eb01da0f8c683c5970b3a1972682c5030aa9340e2ba865c99ff14dc3544cf5870e0e1432e4ced8a621102675c71d03c5339e1c083be99c3045429b817a99ab100c0334cd18d2608ca665c46107c5331e22887869987008c0974cbf833a02fa65cc03307d610bc02e8cb7a29a0222659c6df0f36) (ReplayFast.packedGroup 6 0x314a5e0cd1d0d6e2f0268ecbc30d76314a5f3cbe70d6e3652585cb0b0d763472585cb2f0d6e2c2a91ec029045548ee05e91fca47300ac0108114a46f00840eb5235805241ca915c3ab10d94846243802ea41f14c42ae52058f4a1f4a8fec22b005a10928efc3ab22e946ce0cb80ef02b546b63fd87530f3e0abc31d8498a33f03f448351858912197282ec4791a9e417424b4a298d6628a2898c0fd11e1087e06a821ea20f18fc35450f1850218ba840c45f0c553d5e1c990409b671d9c14a87ce8c8b147c3228db29e9f3d3c35a86b319053d3e8988c86965b1acc35c8b2c96572cac35a86b9165d3b4e17b8303121937868ed849e97831acc5e04d878d662f6a6bcc1b904552cae59686b3165535c605a822b005205626b3c0e9022d349e35989529a3b1acc5864d09819e46b265cc5332335326602c910695ab031456a433b819e0cea632c0cf241d2d9e0628c9882c307f40b04a719e9e3d5a469c0d52101233606581a6919711442a248c788c6342245fc1fb16cd22ee03c92108d87015c36148b7831e467a459c663230922c60648c64915b14cc69348a38bbe18ba445c0c91971200e12c88028ff3034c3fc47f781a21fda3fac0330fe9221e2978ed28f1f14b43c745d98a5217620ddc1bb2455220622791fc90f3066c8f248718072477a436c5391bc121a607791b290cb06841ab485f8a5a35e2109c05504250d96061836490bb0364538485180e61a6c03b90f0909f1a6c34e815f0056430405e842503320192413c299065d145e0cd8516904b066c68e478f82a21482218c4310e831a9c2ae461d80e601d46b34431904e217c218853b104a18743a085dd03a51d06412853b0c3a1a9c438807100ea1d046b8878e908f11842618d428e831d0446e807700e210cc2b084fb117e0e3c27f88ac8e831acc470461d8d4e01cc03b80710bca17844668d650fca1e343de84330a160e341ca8391118e22fc456847f1da510c642f84310d6a236230dc4f90ab117660a8920488632094218807700ea17646b28d8310f2179446845d9904a10c43f087c90d6a21e42f288d10ace451c42e443180ee01c403a84310bb21f9c3f287430f1a220411a443180e201d4218861d046910c603b80710e821e3430d8430904b01dc03a88250bca17742f188b3116e21944238d831175211e03880750fce1d0c11a826d109d2096412807100ea22c42f385df10d223344658847046a09b4428484780ee01d439d87df1b062342412c07100ea2094423886d0bbe234c425887090db211c038807510ca22cc425c2371b0e3592423c5e10bce22da412c825108e179c4598d650ace1f843e49147109d20960388075046e1cf439d87550fbe359442586390aca0ab441286b905e2457c46a484b80ea01c411b873b0fbe359439e87c90eaa451c2be85a70b76209446a867920be0bc415682910d7a228c8de884a908f21b46b285670fc21f248a3884691070a7c173485f90be222c44348818c4610c242fc8830bba22046b280710bc2217c03a8d710fcd48ce6b287e10f923cd2918c64d20ad222e35a888aa45f1f9c3a182348e5316b4803420d8b5a083480387cd0e5148b6014801d03ad48ae16581f0a45306c40f85227a1520172912c299066109d60d78274a447013408b52219f723f042e98f969e730e548664e8b91ee23cc27289049cff39fc7458f38a43f14bc25645c78b7a171a90ec6830d020f7a90dd21b0b5e1724547521b952616cc607521993060c044a252178d06135c17552158b8e30242e48a8c8b8f172c2e38ab695130e541c98a88a427133c838451781ee145a908c0d7202d483e1fa8470a41b42b40914d2381ae348a905c041201d48260d981d4a40f149c902c47f0a3d480e0cd8118a40315cc01751ff92da254c17b89fea3fb0de42148410a3f70cd41ac51f9837208928fbc0ef214547d614385e1051947ce29991d2a3e3012c04d51ef80d601a405b91ed80420f6a8f5c535096147a623c8496a3cf0dac3174c99807232628f2c51902b534b669687372231478e15f83509cff05ac0b28e7e9b3f367c1df51e18a661aa221ec43d087e1aa28efc16b23bd1b0e03a81af0d85477e0628088993305ac64c4c91807203146484e1b84a2095c70d51dd8bba45d2368c6d108dd476e3d3875b0569476606681f904a21e1c5cb86d5000a016a8ebc1af03c947567618582a1fb095c87e51d38bc21aa28e8c1850355473e0a087309c7b38f42168ddaa39b19842f18ff6a39719947fb511584ba290a6fcc1851e5d32460b58c909bc7437408e4de18bce02642254dcf831644526e6cdcd1bc637240b38de09b9b37346e781691bf137360b581651b9932460448c9101fd47262ef841ea38f109c1e251c58bba162a8e1c5650af547061408374a37f14ac89551bd8cfa0c3482f51bb8bca1aa23b0c761055904960f490ad0249380e70081fb1c053d3e10082071e9d46e629686a89bcf3b9c6f382011db946de6709138a36b09440f251b3832e132c09851b18a5a05fa8d7c115021e14dc25551ad88d62cc6598879484e300fc1385099808a42628d5d02307b946a623183dc9eaf3d640fc8f56a34f02dc30851a5886e468e1be841c8a2f145c83951a1837a07b28cfc505028d330e0c580e502491ce6059837d009e00ba38fc519206509d612b81e884e3035c033426b80ee))))) (q (q (q (ReplayFast.packedGroup 6 0x19162ef864498bb052c80c855c9833177c809874108ba34f2322c53302a2191419a90450a92152c5d44aa78cf249b2290c69d0a664c3c963852126824bb409c8aa71832271c23c89a50726125c3ce87b50a1214f435a8c5c983314cc9a08c4d190a305423c83930b7a4bfc24b4aa78a4214cc9a0869d261e306435a89c908f22a9c33c89a707264a244f7c5ab13dd4bb629992f925ed2a9e4e484790a06197c9818139134e0e4c94484970b8a1e749768aa6983314cc9a0869d261e273423c8c1918d226aa60ccc1907264a242e28ac8a68714cc9a04c69872616f494445218d3a14cc98785210f1e31a29a0c4ff0ac14abe05b855498d327845ebc6b513c91e3e0a8833106961e3a290c69d0a664c3c29092af069e1e3c5e945218a661a745bf8521261e2f4e5e986b70d7a31a25e9cbd70d6a2f4a3c7d2bf02a2411405f841b0a921e3a290d2c70a66054429092f6a67f0e4c5fa533d8a121ee43d091e90726266299dc29107224c825f8c39507262fc261ec47908f630f2961c5370959418e0d990628aa31a740a884852586154494e83350d0619940e05321a6420ab299cd255219948fe588917b162d1f8682683748d571ee43f085db0baa0844355923f06694cde33f865d240315c490045798cde15e299ad2a1005d4cce0a88330a4b701441e0802d03a9154e3cd871a8aa34b1c0a8848510be14b494e85230aa6154400f802d083e496c86352c382a24ccc42f526fa4de2fba3aac7c90eaa0ad415680fb0c724b0c258532ba57e0544995929ca667154c9705331a19a102c3e587b50a154cbe8fc82eea65b170c54347cf852219cc3e7532b82a200b4198834b0a5a217c24285510a4602fc822841ea6530bd4565488385324b1c44152d1872a493c79c4883a03a0d2418491f911061a0c9685327a2a211aa696c3951e7248148f447f1849e34b22bcc29105ee1fc42bc82ac8ec30a4417b8760a64b177c9415307a60e4332991d2051e714c8676190cca63f48148664bc5976e2f1498ec395229f11dc8a78f38a26b44d424e529f94421f0c2a04883853e4a7c44152c780524b1a98dc13902f14c66187905ea62f0a9c94e53158a724c3a989c39318414c4633e830b20bd4b0e1c6858085e74b0c17982ff12194c3e2ef8b7ea61b159c2eb51218d3a448494e530b846e4ace3a187d48a4314b40a88299257e4b849598521261310ec0bd420d83be08322c9c1df0b2546668cc85d4a0bb127490291369abf102c1ca91e920ba1e8c09c87e31abe0cd2981c69d253a0cd40149302a60f1ed43e5530599ea0f8a981c02d091e0702980c39523d24bfe9028582a5fb0e5494452fb871a4712974c01f00524ba297cc29920754bde0bc817b008e045297ac58b00a2074250bc69d142d4bce2438ff8a5e3117421052ef890e1972976c53d0f6a1422975c41f00424ba608a8178a50b0a4494252e7a2da162a972c2cd065d4b8e97080b522f14b861ab8330a5bf117420f52dd871e410296dc40b20b94b6600f802d077d4236330856b2119297e52f82fb1285297e52f830515f5486690c89a8a5af0bfc492524da49a25044a182fb12a14b5605c92b2a5a726ac35989a8a57f01ec012929ca49b4af495f924c96e719a4337866b16e54b4692e8349029604c417252cf86e24b3606c828aa5972c341828a64a5930cc4199807d25894b1e0a6929ca58b0a94153802e82fb01ec03c817ca17301dc85c51b583f246d2961c95705ea2442960c0b705154afe18082f312d549369268b52a57b0bdc1808956942f0cbc50b865ca57703fc37b81a69da3198476852b9876a0df420f519386920a7c8c952b78b4a4ad623183daa567068482851df8bc6477a958c6610bc64a0a957c67d053e0cbc19891f9029605348c95271a03a0d2493852ad86fa4002955c04701354aa62f09186a54f3b0c80352a58a5e1572951c02b0042043a950c6810ae6197294fd1f9065d4a761128334a537198c2ef8535230d3fd67fa868ea533013c1e052979776021456f52958cfe1972949c45f0c594a46028804d09614a3e2ee86269ad71774210900108be35ac83f528d8bc235aa945c5eb04c618aa944d137229f453c3e952878a66056c19a527b872a49ea931c47718b11d063a0926297e70e541c98bf2a50b0bd415652838d3a3fda6cdc3951b354a0605b8286a4c7483c9319261084149fe2988558a4fb17fc3f182390baa098c2f5862c9abf08446af4f119e22127a93dc0fd24a24332927d24f0fa549e614f901d069219f418691f905cd49de2b485f90b2149d631c85d4a4e71a04175525b8126496a938d1f9110549be17f8acaa2e310cc8b88580a4db13fc82b526b8eaa0ab4934c2f120bd499e02480a29b4b0bdc6d28f38a4cb0a4417b82aca4c7149c2ae526188be189a92cc0b724b1497e3598c4ca4bb0a7c1a48330a4b704540be5259850e420292bc0490139495676182b2a4a7289c514c6bb145149463e987d50eb61e94159863b0939493e3d2849ea49b0bd45424a27949a1adc513524b9772492635b8c38a48f0e5481f52458d3a0a7c84852438706116c20f464582a21912920c45f0c2148fe09c850aa3fb0a7c1a7832e9aef03f46bb4d95816e47f268ec5cd0b6a2aca629c0bd06ad2f5662986b70d662f52629cbd70d7631aa628c76b0649313e62886b50d66313a628cc510d72) (ReplayFast.packedGroup 6 0x15445d884ed264a1aac04987cf0f1d2d76359896c8f9f1a1c7a785670d66369c3e786b916ed1f3e33787610d7211ec630478fa64a2cb22a8c47f0aa11aae29980b10f5630743c786ab053e407492e834924f22d24108814b06e20dbc13182f1044a158400f84ed0f9e128c49e87558eaa1cf411946ab8f5614cc0588c1d0f1e158427c84fb16ae1aac14789f7183626a2355cb490d552d5e4b582f512491aae4fb856716ae2dac4d48c1b05222d7420583910b021f243554c1ba6420e444dd4b6b96f2306c99d8c3896af309c5b5933b18011e3e3318533264a2ec4612829f24ba0d243c7814b259e2d5c0bf4c25976213ec4fb84fb0cc64c94612904526522de2612c4fb09f2198c9928bbd208a32245bc85bd178d30765d880b1012613ec4a847ab8f56306635986bb132d2fe633685c11fea45ea5f9c3910b052fb60a88522976314cc2b04b4988fe054494e802d17d91ee630f86d08f5714cc2b080930162198c27c84ed09f62ec499287b916161eac5a4815117ce04e45fc47ab976202c433193250f722d2427c84fb012613b40a88be7161604e42998bf309620e34990863b0f552fce5f384750f572f543d58c1b18720e445dcd3071fe11ee604980b109da13ec3318bb1264a2ee45f9815117ce2c2c09c84a309f214cc3dc8bf9a4de1eae5ea86b70f551ee62ae853b16161d543dc8bd50a161eac205924897e7128c14f869d0a66198c354932509da0cc494e834f005a2fb429987a122f12fb629985d91797371c2914bb99772024c05884ed0a662f2c0bb9051029641c42ae4bcb82a2204c8284bb9977202c434e85330cc62ec43549325176e0ca48bc4bb9816213b45dc833102960544838917c977302c434e85330cc62ec4354932525c6052c1ab4bb7816a0d5a5d8c0b109f643525abc4ed0a66129c0b7917d21ea110a5a4c53302f12bee299855a91070dec1ef45d58ace1752049c0b10a661a746ad8299021640ec0a58151225605fc44185e9012645f423090c691074a6c44147ab97922ee45f78bb10a7a1eaa441c53302fe01243e7c53302fe027c3d0d2af0ab915e62e085c30b762a42058c5790162191635989f88af302c429986b3169219141478647054e0a6414f932516ae2f2c2bc8b6d1a5a2d7a2bccbed08f215e457d4645969202c435987a10c8a220c3e746458a662edc3228bcb17f22db46af8b5f0a42177c1c6839322fa11045ac92b317e52fe68a0853317da357c23c8579162e177c96a8c1897e711745b4855497db2c8c2bc82f705224c8423b839318b62da46014bcb8ace2c6c5b08c4505ee0a44738866f0ec2170423d8bfd16d230fa5dbc665264a27345db8c2913c92f163fd868e976f054481d4b4981622c1e35c8b058d6627f257dc4790ace2bfc5e28b168f9f4b1c8a08533203a0d241b88285044a007c08a817f25da027a3d0c0b10d0e2f9c3d0829f0532191c14780b10ace2fcc35d8bed264a1f3c57d8b0508f215e46968b48960b2d346d28bb695f72c1c57d8b0508f22f1633791588f9f191c99287ce8f4302c43438be701621aec5e280b117e61e8432286870a661acc5ea8bcb0bbe14841c6839308822ecc3a084b9256643d23d0c6bb0cca4c943d08bcb8d0e1acc5ea8d5f17751e863d086b317962eec23b932d25f92fce058868717812fc629d917c8af3159c2bc4bc7852239c25e2cbed01612efe34085a4976b0e5499f4b578a66054497b40b181620a640e9485f8622417a3e7c299054e196c29981511afa148c2a492ea8aa305449848522816302c439789f710be02c42a8872f16ae2ed46af87cf17e92ed6058872f0f42278a5abc4b90161217e058872f13951e862a3885e8aa302c439789f7176a15442b387a117891f3e1c985208f434cac963853322fa158429d84c509e645bc97b8bbf0272278c23c85090f721e848f4839318362d5c3e78b0e978b4cac95f917d0a9a4acc62785df209a306431583710126328a5dfd01d06924cba5dac5510cca4c949958c4f176a199499284790a6645f42b0853b097a13142799121027214243dc87a123d20e4c5decc1b0d6a305a5dacc5d18d515465f3855117822f5425c852107261dee60d86b71761148698f91e8897314cc5b440b18a4202c43bd84b913ee26ec6af8395229e316225cc53302a24a7425c92e88ef7148405889ca8c8b14cc0a892e9253912e60a892f88163074c058864502a204e418782bd01f645f482f86990a76199c5da84b908f21dec28444b9938e12e460e8bf90f570e4499844b988f641643d584b8976b27045f889df249e4332322c533253a4be497440b18c8a40ec0a88139268602c44e38bf323d21e743da8bb518be1adc5e34bb588f644fc28447bb8cfa49b2322d03b02a204e432287bb26862efc5de8d5f0d6e2ed25dec6b717792efe29e847b177e357c99e4bbf8d6e261a3ddc7bb0d6e2f123ddc6b7177d191681d81510c8a1eec61f8d5f18491eee81d8151027214cc34e8b7f0bd211ec3dd8c299abe26f23ddc56715d230842058ff10f721eec3e490cd07222ff493e84ff085e40c47ec46459852316c98e8c448a434afc29985210c8a1e3c94485df0aba4acc2aa845d088e4bb62ef92d58a661574959809320314ace0a592d4a51327fc822c6b513f5317635a8c668c8b4afc29990d50bbe191460c809318ba40ea642d2b30471)) (q (ReplayFast.packedGroup 6 0x73c400806900ca1bb4037d0bd00de1c22597cbaf0cc2177463587e917c22cba5d7c7e9183108ce10a82329717151c75046298bba18a48ee86610a6604fc335cc6b10ba4782314c6610bba31ac3f4813f0c52403480983a524b22d448e58b8b0cd62cbe5f78af915962cbc5d78e2304d23344897466b8d7630a43354be18fd219842ee8c6b17171acc6d28be716161adc5f08b8b0ad217e48cac215225e38268ca85d68c5318a42ee86610d364782586c70900de1bb2314c5dd0fd220043308c6b23c2019485e8628900310849408e088cd72f8c586866b0eb62004347521b890212c28c2c67f2309479e03d802ea3b348d411451d5a34e18b2361c07f0d85464e0d08330a3071a6c60a9178a2f702cc14347558eaa1e222dac5cd0b6a2afa8bcc4852305201e354880702f5456683f841ea29f085418f513f808a01a2890c197026141f683e83bea14f469c14347e9827e1774330853323c205ec0bf87e9210635b2037d09700de08bc38048b1807622c23f4c6610d52461c0bd817f21ea420c3f4836e9f4f1acc13d4f5f8cb206d497a4f4985320af277ec19920e53526028858a90bb05ec0bf807b21ea03a4841804f00ca1b0e1be802e84f71b0c4a94175823e05ce00787868293038408f413f8bba198403c814904f605cc09f91e122fa3ffc280854f0a9a41343f090a706e104fe2ee86610a6e042c35486530962073c1da81cb027e027a0b9c27b029217743308299230e05d40b982bd23ce4892357cf5f1f0a38e47d38efd0d5e3d2213dcd49029219842ee827b0a6e1aa41389121229e217489f514f82920dac1e3513fa2ca1c0403a80490d36184c37991c106ea074404f802d036243d421386fd239e1bac02b8257084a060c39f8d59089a1b42890c6610bba14dc3548db180ca1d1e2048a068d870c0c493427b84f60bc40a480490d8614e48e0901f06e91b0e024827b05e2052413885dd0cc21aa434d91c106ea074401681b122fa29548e7427b82920d6c13885dd0c26198402491650a66478436186f30e421c048ee827b00ea05bc3758183027a00a407381d10de208b414080550e120dc412790df0d821d342268610843b174c10e46c39b62177433086a90e42479c032427ba2ca01241ad85dd0c261984354869b0e4a1c8438086ef007a44840e8822d01320a046b5870900ca1cc41278a8306f21bf40bc90df0d9a09ec06f86c30e8d44860bc90f5805a00a434d90730d9a02f4863cb5100c942060d8907185d60b9c0ce8130a0b319847d28ff58cc2371c97941498292477429985611fe3410c8be4fe7816a4aba7ecc46107b9388e7118af896f32ebc19c8b789f93067c07c4fa5852e460a5b5c305124d0bb617682e4829f14b4246814f179614b45b5851f083e053c8114c3d987a498c6214e09a10210826a4c5dd0cc231ae34e91e08293012c03c85dd0cc231ac2998d490122071454c8e0919d20e9c01780bf02060522704cdb10cc202640e58a99207a019436692f696a71a0460a865c96872d0c5a94d499c1218ba599c33d16652c36586912f1719304660885b715292fa61bd8d5a94df2e3410a8be894d329bc6a48a689e9b0bac762c0f30cb92c9e5808215164d388e6438215175d31ae63583c71c1303641434dc78d0646126d3c101005d356e14d829d005d30561508d5a899b02f41ee44c1899a130432e430186021acc60a4da58d6e2b72635c24518d636c494992b89abf3fa47e486b11fcd356e151802e9a5b18443164a6f86820d0c5374c6b8cc217741228629a3c218a4630d06d00c9317e7ce8fc9063a3d32135c25f04d5316e02b91d898b31c843544b5397160d0c5a94149829205e2622ce2d1f4a07e47bd4c3f8d061224151865c98532a1c5f185b91765309604c8ec48603265c180926f165d0c0618092ca983b0ce44c04c1b8d0a197260ac95125ae2652606c99516fb25ac17c892485f70bec182890c96972df41a18b4a96870d0419e8b4283ef07dc104820503fe3822601c53316fd2ffe07580ed0cb92fe615182e696532ca47b582011c452fce90d8a91181a16dc60b4b6b8a5a14725a4d31516fe14b420e4b2983f6081c7054a5fa57a297a588c9cd0d6a27223e7c6b513fd1eae3d586bd0d6e27f23d5c9930d6a265a2a8c55113951e3e3c790128f43111c3c7cd3d083229523b0c4e5137d1d5633f85a48d57052c2aa45d9934e1ad44d545519352137c4ec42af81260a9626e8bb0816340e441340938a661a74058866301261eac35486ab0aa217a42ec82a5053e407492e8349258e08448fc814b06e20dbc8c9826305e2193415787550d6624fa157c5510f5602c404986630a661aac34e86a90bd21764152901d06920a7c5d884f906de4b1c92e814b23f2464c33382f1055d176629984ed0ac10a961528d27176213e476986b30bb230cc5ba8c1507220a442e08739a3aa0ab22ecc5670bb22d7c5b28bf916b11766148866f0ace39c43b085c117fe11ec60142af8d662ca458885670b823fd491f42a58d3a14cc33186a9228211fc0a885d9169215245f6817922f205ec959828f054a0a9c204873901f602043f0888705e2349c359893f055e1e3c3ab8c33182a1f442e08bf28f1f159c157927d0ead154634e85330162198c3d586a9264a2ec427685510f1e49741a4814b06e21e84145478f8a6602c434e86630d52) (ReplayFast.packedGroup 6 0x20fc6ce8837042a35bc2ee880c907b367403f807b107a24bc4378861081604ec694880c907b367403f8079107a219c042887d1132102c66d880c90fb01ec09d821512f62032433c895042a22d241ecd9d00fa01ec41a889502763484406483580fe01e403e807b010a3a7473b840b0276226240ccd9d00f201f441e88af10ce02144628ccd101b14bc895440da28a006c0118111101a2064206482990fe20d443e888508161032410ce7f156520664108819081620a2206c07f00f201ec2068ec91e6e05ac73e53a789f21582764c07f00f201ec2068ec8915320ac74082ab003600940e88e8711513a261d78e89110d49d63f19274912f225c44a840b1131466600d802503ad215e27c921e90573a0442b8e810b9220aa8adcd9d22b514b64098079004e008c00d8025022204542968b2e8a0f102c8cc8506a74b0fdc1f88efa9dbb08041038edc9d0302ec013882d0e5e0f6c55383e291bf3a0446f53a38bce3fda9d0c5dd23cd4e7618f833706dd3a06743939c918b225c10a88c482d305a474048df91be1ad4473539da73a229a9cfc5270a454e7635b88e6994b01f403d8ca49c3302ec3084e079c0e174c70c4d9d80fa01ec6ce539b9b72111a9ccc02d00560aa29cbc5e30b154e562f08b7e8837106c2a4851ca70b19843329384a72717ec1ba538b8d6e27fa58cd38b16314dee1f883f726f636aa9bec3eb26f94e464a088ed92ba03f4476538f860624729c6c0e10326047a9c5c39516294e2606780cd1afd4e1e3598aa4a70b09140e947db8c720ab2369c6d30fb549760a8925ca7070c646c953818d6e26529bfc94f0d6a254a9becdaf26f701449b9537984a2078a9bbc6e310e14dd606792629a1310ac68453738cc2198c5604c638d6e318a9b8c6a50ac1234e06a88d2a6df1a0417745938cee164a50bc32d104a285a67fc66319fd4db617a8bc68a2b130c3c4438987121454212536b97fe00ba9b4c337063d2e1e00f8b86a6cf00b40f64dc79b8e00ba8c9c19b23250b1e0ef8295058d2b6e56d8bdd042a2e129b2c3c509f20f029b1c053019a093c51053618cc61a6c29486a8a57703840c292baa6bf149c299815a99a300fc668535da18e0df4032535b9b2214bc27692b3809e12aa829d03f08ee414a799c343052a0c7a766c4650c1916be76685af02d23cca79dc0e901da147a76bc53709613b360b585ae9ceb05ac0b28e749d9709740f34ec18186017a742c67703be4aca73cc535096515ee1c8857a98db13ec82b45bb8b763942559ce611d96059c76b45bb9d82059c76645af9d0a059473c45a78b5e169a2d9c16b02d23cea2d3c5b3156e2b1c2d38abc8b5f31b42dd8ab50b5e2aca2ddc5a90b762aea636c5b70b86172463645b3a6b631cc2d98c6ea6b716b42df8c7ca6b31714639535783f23a6a9aac2bb06e94d4e1038060a6a30aec3f7534fa24e043a9a6c3a70bd14d2e35989eca693039408f4d3ba04234ea9a3c0e502854d1622e851923454cfe2978560a67b24143598906a6770704114533184a64322997c3c10056043a996c84f0dd54cae35989aaa6530c3c80453258066017295fd2bf03554c7e2978561108e157298ec6ef0d514c3e042893ca11700749874321852a0c82469c2552116234a987c02b07814c2648286b912051afe0c286bf02391e063c086e8a60f010c0eb81d10bca162a981c0d3034d4bf60dc81eca24303bc89052f98082045297ac45b07060f8a979c1d30be24bbe14b8309009a0af2976c37d25bd4bae0738132a5d303f473452e3889e11b20ecc05103b14b5e0f581d08c3714bc30d52d5821641a23d0c6650f414b3e1849068a507159c3e8857ca37f1a6c8df476b80a21b0a284c76b0a1141461988647066601f494185e720a1358606a8d608237014c08d4c29806a038c0b280cb028630a402e41bb83760f8c982802d05aa07c2739c193096e0522735c189119934d624a8396842721c469a82129b9739cc6e582011cd51e0e3cf8782a597033402f52278196084c01a9226a58f1b6c02e52bfa23a017295ed0050b294ace14a8339058d4abe2ee9293875e45d293ec4210bbe34f293cc5a103dd234e12a88d2a1eb14c49a04bed8a5a2fb245dc1a111752e2e2938b8a9b8714a46e150b18d3a43d27b6d03100c9181e0168f6c888b0984303421780aa42c20d2c2170349110e22286a7088549be0c28148a4c70fac01b805c8e471c8c36d805b000e078a6e7c0731b9d4966021906484ff09fc05f524f809e40f408845718ae20f6a924c04100cd48fe3e68582a46b11ec09d8508a44b013c1df51e78c22189a809c0bd0c193a860958fd909b5388e09582ea9b8f30546e34da585a21972668c0d7013d31662b683a70b1522a635986bb115130a686b86d68b3f167c32e4bef867a25523f4c1a106a901be03781cb0fd12f8623f848320e51fa63f483010fd20c6403785dd0cc214cc0e6806918b12de60bf817b01d204f2400c04f022919ae5bc8bee8c531a0c977413f80d21d2a037c13f0fd218a4178866b0bba198463591e10caa1a6c0e782bd00d204040e386ed00de019440086c320192ebe48882fd12ad19ae3f483010c5318a4299813f23ba1774330866a965f05fc0bd810123cd1e8614b90908c5318a426e8533027e17743308b2f23c21a6c3d08558965f2cbc3f4813f0bba198463591e10d36))) (q (q (ReplayFast.packedGroup 6 0x32f465d82c10412395c0d88ae315c20afc16a82cb0b36197407b8de51cb6463c89181730da90b061608347857e2b8a160ce591cc6032c0c090eb05821f14222858d15c10d160658361040e0d141a34a59836244a46e48cd701ca01cc0c08a58a253096c13082551ca6396472a910395c60d3c87750ad82ee02fa84ec44d1cbe0fdc0678470a08f118c1f14137833a04da801c61708e1104e1bc8412991f323c0914f5f87ca0fc41ee837b1cb504960c88055058a004487b9113223e004c0f44011801e00440924cc383d242b4661421f8c3e087a135c45704d53cde0c281871c960b7472c4ec581e23b12780c36b10c93bee0978e4a9dbb43740fa82bf05ba048c7254ec988a2400a751d3531cc93a469cf8554898f0cac26390ef1ca93a1e06d8e551b2a39940fd82051ca22a0c72b4d959cbe036c72a84031cca18844918d718c5e1a9c2b044c7865611840d08ba9098e397428c8d94898f11840d08ba900aa0cac26381631ae13a0e2c78e6482eb1e543c88d8102e93a0606d80be9cff0afc16e8a191c9539f632087f89c07061c12987868e3b01d412c90f683cf1c740f34de7841239926f2c3812139375665e8cbb00b600c40d88037005e0e0472d4d6f85ba394269fc19f026134e62298e669a53033c02f4d2181aa18842384d0b87ca1e2267bc45d071133ae200806c99cb01d48eb43519ca60d447264cdf83f6399266dc0d1031222fa66cc1771cc91dd60688e4e85c30b8472990fd0e4e1dd430185d31cba144628c903085c311840d08cbd19762ea419585171c9e061472584d72126347c823851105c22e0c99d4cd788a6397a45fc6190b1e07ec0f2807500e600447298e4d117e0cac116907a83cb094402b81e5220606b40d7822d044a394a669c003002233aa666c077089e2e92521ca431c9533260c18e4e9943185c72f4b83812205fa5b8d069111f013408845af8b5e223a5a7cb7117b60ce45d04b3b96762d3c1a18b8296770d0419e8b3a988b132425f865c983b133c26a81bc968721bc60e899690df21bc4b6466b968619aa433c86713992fde60a8d96966304b434184da8a0f11ec2834b2fa1863bea452c8a51e0210b472f48a5885e10a472e4899819e2cc45f747f58cbe199414083190fea2cbc69c47f58fea238c33186650502229415f889925f20a04332865f114a0afc926831319e208b45fb8cd311c631146508d0a988b05ac01c818515a92fde14088a5057e1fd462248a58fea0a044528bf700863312660c4631981331633086650362075a660d2790b4200b41f14bf797ee238c650d3710d4a45bc2ae4bf797ee197c332828106321fd4471863f0c8e197c3318665050208b4175924d1132334c6858d3325f233c25fbc7f50c7e191c1408bf705d6311685a889897ef199432f828106312f0e0708216965f197c332828106012ace1ca847720b925ee02883c49143030c8944893808e045a3fac2810fea032c061915319891fd64498b2f0cc2198c140822d0fea36ac8a9805119ba22848e391288feb2cbc47186630cca08b4122897b1a7e335c3fa816302d6488c67b497b91421a94330865f0cc6199414085e100a20f142238ab30cc2199402881d70362198c45083c5084e238c11686131786488c8948cbb006a017436f879b0ff211b44bd8cdf015a330452a850318512f0e330866311420f1421386a5045a058c0bd87f5199225ec3ca911b00c20804671497b8c261fe42368cdf089a066c4bd4b33809e045a597c24505022cbc01b838d11c61a9433186650bc2184c2258b3319ba0fac450805d0dbe1e6c3fc8cdf178611945f78cd9083a140c28c8cc102f6060c614922319752fbe21492e29787339422992df08da10a466c4b3391c608b444980370cc6199402e87f50dae058c0b586e32446343467c4b2f8cbe1994559c319060234e2538c6b117ed25ee330866523322e8a497c18b232d238e33286612459231632f866506320c0467848b59216245c07e88e8915f033c1fa8471115317d402e48998cbe1994189924d1941224e454889911260f949bd8cac9153224c6dd48a58cbe199418c83011941228601680211a6122661f2828300d5224e1f2889307d20fac3b98cb491270f944498271112a36bc1fb8ca6912b012c9b948938bc20f94141889307ca36bc1fb806b194d224e35286610cc60ef4028844706fa0f0a446c33503320cba442c885111a37540fd8dd0911b08041038e90910b3a8c9ab8dde90ff07dc5948c4490fb066c28890c090df2fbc4ab486b94e2380c7024867a33e254a431cf5f03a521366f3884d1be207e4771486181ea0562426cedd03f63792424c1ef05dd20fe47886b7120d20f61a08b3290772d845ca8339178520e64d588378d6e260a41ac2f5122520ce07286be9057036c036482992221adc493481988fa4a520bec10b0a6e05f2296c6b311b5103635c88e282ef20ac206801b00f2009401381770a662cba0bbc177081b10344548e810d662232206ce81081a14b435d8829107220647414829a59e456a40ccd9d112620640e588a5042a218a40ccd9d112620a440c821511491036740840d0d7620a400d802503a920a67408e87109a170c45048199d0221ac2e18848901b085441a440da28a22a4011801b081a043c414440d881a17748a281cb103220f441d883f081601f403f81cb1066) (ReplayFast.packedGroup 6 0x37c59c812b206e0d64731831b031e119c45b4b39995e399c22b8409155a008c054818d017e030409a8e5905c639440778e4d01e61c3406f802b07c6163459c8e911cc532be0c680f301e232f465d8d070c212ce602b8073031e201451082bf0e1e2ce2556c023031a0b8c401ce510e6b232c732418d826a39641718e5101de03c45d1818d0e6a337c72a85fb1b9207f472b8335195d1cd65d1818d1ca603bc72680f308c2116c2318e630a4a397473385050ba62ab20c6c0ef1c9a332422d80ef1c9a01cc386844d05c6394402b8a210e1e037c0148e5d04560c6c45b84611cc504d60778e4d01e2037c0148337026a0634387880308ca117c39a8e62900704d407980f1197a32ec6838802919702a40fd82011caa3a046e448038c2204d239ace5d116e0c7439a47c3884a107c295851e831b04d45d180ef1c9a06341718e5100ae01cc07980f10e1a32f465d8a21088a398c72f844f1cba135c68392f4826b2e8c09a47359af2394a09ace6701de39340c682e31ca2015c039870d0e6a200c51087c3026a12d40778e4d031a135c73186b11196397a09ac0ef1c9a01cc386818d05c6394402b8803227a2944741833705c6394407880ef005202a46bc8e5304ea0afc09a480381e203bc22c84571cc6397481b92f48e6b02a439a867f0d0204d239ace6701de39340c6833705c6394402b80f301e200740148cbd197619742b58d791ca606bc18e8735100608b40ea473580e61c3406f873521fe1c3c8b0814708ae140c8188e5c9af30cc41154ba3a246397a171cba301e203cc65e8cbb05c61974014859b03dd168e2cd85a30cb92e8e01481ec8e1b2e8c01481ed17463b24733825b1ca635e41308e59065639340158023003a4b1418d80df01520b7407c848d242640c47318e5d116e1c346c08e7e9d932e8c01492788b3f16642cf4ba3804600a40548e5104be094412b8e671caa394c764822517461832764ce5104be118c7334b39967222da685c0a902611c9e0c48ec88c07163c12f820103c61c9c3cd909c890b00a40548efb08a6448c2c6802d197a32ec02a924d259639440dc85a32342394c732807504b6185c89e87870f8a1e4430185d31cba116c818841f090a109c685846ca597493496580750366394a965c25f00aa114c89181ad015243dc88f81e905860b1472b8dcf1cb149360c28e4e9adf015402b8d6f1c95003e0c8911b00aa448c38e8e530daa003c3c3825d1ca2168489251c78322015489191d724461b5488d90dd0246047425a800f238e33047335223a24647b60a2805ca3af064402a91230006001408e8d8115c2168473391c788a6098487b519783f24b2a8a2c361266143ae6908e6485830f948918e650c420b02852d1231cba2294765c44f08d539f62318cd9815233647404dcf86d60d5a689c0cb00b9087612d821c898f3994263838306f6396c72f8443114a0fa44cc44c788c2393c7ec83db096a130c26b8e611c96131c72885a11cce39940bb87f31cbe05d622981748fe702a412a8c8e82eb061402a91230c2e0fcc0ba8470898f39943f98e5f08c2393c05481771952131c1288c8f9d023952263cfd90b1a11841ed84b509ae392c0c28d131cb2448c6728dcf1ca6131c72647f39cbe393c23083db09ae392c0c284cf098612d47ec858d015232f465d80af08a6399c6838e651952344c72c8c8f057e0b0c1ac8e5705321fcc18a4d13858a48347654ca983f61dcc72a40a99a26372405483e51951344e0548e5f028b0fdc73240a9828a394472f80a908a2398c0d08e59033e392c1628e4f033642942278e5d2246344c35f87071cfa1e6c30982c188e6049621392428153397c0c08e4f015239640ce81990342392c8528e63024a398425b811f0e0e1e6c3d987f90d7213a2092c2c11b92100c65440a99cbe448c87582c11b9202a472781451ca2015c0c0825d14421c640928e4b033e398c7648613035639f605a835b06c20a3472a4125828a394402b8e5f224602a40c0825d21ee447c16281e90026085a054ce5f2246051472880bd00ee01cc0548e5d1c9a0e0c0cb81990336392c72c8e63024a12d425b83db08063982160ce4f1cbe448c0a28e510302399410082c11cc6018436d86df0e321e6c73e51298d7a1fe2891c0d31c9d43ae2c681451ca202f4732858f21d5440e0d9823b044943ae3088e66a15308047324ca9816a01aa550c0cb1c9d0d7e85480608383070411542c1828a39440c0819f0342392c88a8e5882e7109418d8ca8828b05cc05a8145033a067c72c8e6305823724031801f24f2399c358892685830b040a28e4f0196014c0cf8e63033a39640b9818100b61b6c88d871906be4bf4729871d088b114472f435f828a393c0ce8e5903020b4c72b835f03550b060a280b9197a32ec01b8e5b036207bc0f6868105b6049c6f24145888a393c72581451b92032c0c08cd7068e2a840018005042e095412d82c11caa440c7294aa182e60d1c065818121d6016c0078aa0a1d7014c0b9818101960d1c53990d91c9a09840cc8e5894b3100c8f6806682e705cc222c0b520f105ce7328dc90412395c57182d3059a392c0b98e4e868b14bc25842c19cca05ce0b98145828a399a0b9cdc9019639640c0912914b239340cd8e630d6205cc72a8347068905ce6e480cb14b239340cd8e6308b244a40c080b900a6)) (q (ReplayFast.packedGroup 6 0x1dd4231870d1b2a0f7213cce650376399c73e8e551cbe18843ba8177002216342d08e5104a207ec13c87490e9e447c3cd81e3035a010c017870d86f60e0c72d8e5d07d22fba13cc70d1ca606ec7338e7d1caa39942d08e5103f609442ce8e5f0c421dd40bb8e4f002232f465d827d04f20d9c1168e57008606cc8b1802f056e33d2386c1bb1cce39f472a8e650b4239440fd858d0d2a397c3108e4f21fa447c3a487f71cb2010c382ce8700d11a560dd8e6708c61a367328177015202fa0ddce65037616342c7845995c23942170c45b017d06ee0dd82e11caa11642f581bb1cca397c30b82e11caa1a34230855f080632a48438e508d1b118422c8abb0b9f416c2ae4459879e1dca170c1bb08b6397403b8e4f08c2398c0c48e5f1cca185c891844d016e17ac13182550c5a0b8455d8853079e1b4403690c285c302dc73281fb1ca22b841e78226837739940bb8011197a32ec1708cd91caa07ec1028e511cae010c0d8802f06f60e141c39307056e168c32e81f10d0606ea170ce6502ee02a464782e11ca206c472784591cb2061c1b08e5f08a6399430c82630bd6397c316885510a6234a22cce650c32098c2f58e4f03da397c3168f37059a35bc2298e5710aa0d9c46942e19cca05dc3f98e4f05c2398c0c486951cb2116472a87750c321a343fb445985c2398c727818908b239940bb87f30152036c5d485cf1ca51a5622c8e6502ee393c0548cdb191d0b8673281770fe6393c34a80ad030e060c72c8e4d19420b8234ace6502ee1fcc7278cd91caa1dd430c868d0fee396466b88be8d1b015c732817700221d243a2911f1a8a078c72e81ad0706010c01745cf97463392288c0111a15131e659805e8583118465e8cbb05820f8c60e81ee858300b40f741e9857e0b4c1668e4b238e39620c6c1f90eea446c03041759c96064452141739542372209ac1ed05ba392c1668e5705ae07bc34082bf0b1a004465e8cbb24f233d42d18e671cca17ec66b81771942372401782091cbe00c489183f7244629cc36e86df1c9a1f743cd868d0b9e11b47308577084e04d472d88a508b6146c20e413587fe12841de412186b6219200bc0f501ee168a008c1351c9649340c68e51026a392c00882c51cb20afc05482c31cae005c6e78e54802f04d472581751b92005c090858d0e1a037c015877503f205cc2318723204a047c25a83db07ca334c5d241738eea005c09a8e4b00220b1472c81731ccd063634a801082eb004415f81351c9600a40c681751cb106360c68121004602a41e78e87017d063600e8068802f063400b8e58831b004415f81351c9600a40bac2c503da394200bc0171b92113401180a9017e3a1c26380a59cbe11447314017802e004415f802903da0b0200bc017014a02b422681210b1a04d4725870d01be00ac03083e507b612d408f90250e460634728401780b2113400882bf026a392c36a90851cbe113c2288e5d1cc6005c7288e65058a0b0c10081751cb2395c78080dc82eb04842c680a921fa2ea472941219cbe04d4725924d005604841f1813502ea372489183dd07ca12d4725870d01be047c0f490b9204a397436d801700c20b068548e5082eb00ac09083e30a22398c2618e6107ba0f9425a81351c961c3406f84011c9e399472d818502ea047c73387071cfa1e6c72a82c121491446891802b02420f7409a8e4b0a76064c22881e91b920e26201855e83d300ac09083dd07ca0f8c25a81351c961c3406f811f172e409400192c6824304d4725870d01be1134230845b1cc6397472f819300ee448c5cb8e5f224604d47258055089a118473181930e1a116c72e80770f0e1b5401584b5096e0f7c73083ff0806396c9318dc8802304d472580550e1a037c0158011089a118422d84631cc6397472f8e67032601dc89186f522261e6c25a84b71cc204841ef83e507fe396c732861717dd048600884611cc604d4725844d0326397c891870d08b6397403b80550dea1e6c2318e67016e00741e780671b9239941fb90028023397c015851107ba16341ed870d2246004473184c31cc2131c6e4838902420fd472a8705204a1c3c52886db1ca2017400381e8871300ac28883db0022398c2618e61024240941fa86db07110046891802b0a220f742c683db091212d409a8e4b0e1a037c65e8cbb0326114488980730022393472880f50b4514461f288b7204a1b6c5568dc9119639443878e5507131dd47514017826a00a422984511cce398c00b82a30a220e2407c470f80521c3c40248cb955a372445b90250db61c1452883e50e1a28844658e55014a2012556c8b70e0e1e6c1f284011cbe396c85282c11caa201473e8d3891970f9438690a91196017a510c1f9232e232e00381e0916f04d4725924d116d048609a8e4b01be12d409048b7826a392c06f811c900b04d4725870d01be008c05480bf1d02030472f8dc91c9e061408e8217204a000c36d91ec8e1f335c93c8e668d2b00a434a44679cca232c85542e388c2116c73185051cb906362d08cd71ccd05ce45f8e64826b393c6578e6719ae03bc726818305c639446578e671d060b8c728805701de3934039870d004602a40c680bf0182288438784671cba2ab409a8e5901be00ac40282bf02e60d62233ccaf1cce115c01180a9031a02fc06081351cb20b8c728805701de393403980f10e1a) (q (ReplayFast.packedGroup 6 0x2a32346c1070202480230fca891515181647f89c501fa252a301c0fd1bc1175e225852b084a110a2c7c33906862eca2bfd3030dee2d522a2c39520b9144e07692108a230b1c3698592863f175c7ad831e898f0a5c3d09334890b17849b0446781d2056a22cce8d085a3d82222c04701390f5667a83de876f2a542e18c0a86a312342458ff8868f19946ad90c70cb90c7631f8649201509f613e82b485c732142be42df8bbe3fca16ac5e121e10b061db91ea84fb3b0c2bf42219f5e3e5c18e8f46842f0a5c2b5905884070c241b741f58bc218ba0f4c64d0cb60ba20f2c6612375078e140836c83c303f48db849e837708c434982ac83730854799418d842a3e720a3c69d19fd05162f38c24826b196432582e682370364024809f1fee4402057c437255902a64378b4306820d0c4b740a780823352052c0d3198d016e57181b115c20a1c14592f323ba014496781d08023012c361400f801e0afc0548ae31ca1003e08d800f00223952007c0a91ca2003c09a8e58801f029472f80a91ca2046c0c68e4b0376372405380af0156030413091d71cce016c36a800f1bc502a6053825104ba095c72a8e591ca602a43828e4c8153063472580a91cae029472f811b037637240608c93204a1b6c0a280608153029c12e8e5904a239541b582571ca6029472f811b031a392c0dd8dc9018202a4877832b1c9a39941ab83f7057e293c030411b814a02dc05988030376372472f8ae303d2379c72b4011814e094c72c824f1ca6095473382511ca202ac05280c1016e02cc0dd8dc9002232f465d85a103ea0b5c16f9305096a375476e86d4814f06ec05380dd0149029e0a380a7015a063472580a5018202dc05981bb1b92397c228811b1cc639440b08e571e02396439a9114828f029c056818d1c96029406080b7016606ec6e482bf028e119c72841479cbe046e22884531cc6399c2d082c0814f06ec6e481e1014e394408d8ae3059a395c1018e55026b06c409a411b831a392c92681e1014e394408d818d1c96029406081bb1b92014c86c8005068e085a08dc0a5002202a403a807700e6394c72e8e4d03720cac87c902b20e6144c5c140a7831a392c05280c1014e0d6c08d86db0e324744727411b83ca029406081bb1b92016c0a380030235029e0f281e1031a392c053924d0235051e0c681468237046c72a81e5031a392c05280c1016e06ec6e480530f0e43dc86c8c5b0daa447c00384b500c2078c1f2858d07c1029e0c68e4b014a03040dd8dc900ea01cc0538e531c9a478c855411b83ca07840c68e4b014a03040dd8dc91c9e06140b090ab1cae0afc1b5811b00ea01cc1a8411b831a392c0528e4f030a397c06080b703763724029878721b21b54002803702362e5c72d8e61096a350a0f2c0a5016e02cc39a41e1831a392c05280c10376372472c819103ca078472841e595c639640f28e510442397a13cc1b11bc908860dd8dc9031a392c15f91c683cb06347258e590322029406081bb1b9207868549114831b144426b81738996157a08dc3f500c1029600880a902361a342308e630326392c098811b0d1a11847318193014a392a0a3d24d1c95029672f80a504f239440b981bb1b92132c73083f5031a1e54875411b9cbe02940b982791ca209440dd8dc903f21dd405482211ca6051c72d803707d6046c03b8e5d08b62ea20a3c2211ca601f4052817304f2394412881bb1b921dd402980a906f6051c87b807705c239720a3c2211ca601f405480bf05aa447c72f80a5037637240b982791ca207e43ba846308b6399c72e861f00ee051c1ef858d03c9051e0dd8dc900a605cc3ba80a504f23944128845b1cba01dc8b090d703f21184731910f0e8a397c2318e670c3e09f41ad82211ca602a425a83d51cb20d5c1aa82bf06360cac0f08e4d00260b8c0a343d582e609e472882510eea06ec6e48053014a116c72e80770dea1f1c2308e6308c6399c35885448443397c052817304f2394412881bb1b9207e43ba8053015201d40d78ce5223243dc2c687370f8a446c0ba8e5b06f60b546dc91a91cba399c2e9861f11a60884302835b067a2cf472c42d5837637240b982791ca20f940c64175806e0fac69440a59cbe1114731817304f239441288775037637240fc80a502ea3964229844f1cce397403f8ca2814b0044054813109ae029213cce5f015239940bb80bf15c206ec6e48e6507ee05cc310820704c616841e7862d152105ce72a81731cc9063e01b83eb113105ce0b9858d08b205cc0bb80a90b1e2bc4733417382ee06ec6e48011015232f465d869502e6080410482791ca2395c05f8ae303620b5454182cb1bca396c1f88e5b1cb2399c230845b079e398c22188a514e105ce34a8e6702ee02a40b98e51031e02fa0b9c1730d2a399c0bb80a9017e113400883d51cbe131c018902303d61212263c1bb1b92397c1fb86172246131a0b9c17308b106f60de81ee82e71a5473381bb0152063c5d48e5302e643f484286d5037637247af81bb00c237220c7c25f037637245d1846108b6397c7318e5d0c2e0fdc6668603031e06540d78e4d1cb2394c382c32b21dd1a560bb80a915e109e60dd8dc9040211620ddc2791cca06ec7338e7d1caa1a5472f86211c9e010c5708e5103f61c343cc86cf0fee1c1472c470d84f239940dd8e671cfa395434a8e5f0c42) (ReplayFast.packedGroup 6 0x2ffc2528c1c980f3d847a581651dfd123e293852f091d2ad63a182328af3305c2bc9215180e173455a4c17986e305c9ac8ac6986f171c90a85bf152530d63598a0a94a302140074a4d94a203f466b408b811611ba00bc01721cd28ee5268a410a7a28ea5c1c0b91b3a0d5222cc4591ec52bde54e8c350b7e30b2381c26904e62bda334c66d0cd11b16227842b08d6022e8a8808a8d2701d403880771d3918a68ba869f211916663148dc6891b31dc35a8c728917058c43c42db8d661ae461b42cb8d3619740b8c48d091600ba00bc01715c60b6c3818ae1080206c40b882bd07a2395a0b8c04302e1005e0218ae1080206c400b817183ae15ac98340178086018c05980b715c205c454182cb036233141e590c70796005c01742cb8086018c0598ae115c605c416582bb15061a0405b80b50362100c2cc459f8cae33922ccc59b079600bc1a38e4b2426157a289ce6d0d26397c73741718b322b8c20081b102e2196414b930682e32b8c021806315c21a0405982e902e215ac90080e91cb505c6021806314a62b8c5708681016a02cc2008cc503624c1c32e82bd01ee3fb46ea85130222122c0b88b8320e63f9c644459995c6010c0318ae10d0202cc85a85fb080233140d886c5221a166498382970b3e3fb415e8bff20aa044272fc42f1e511b16571804300c62b8434080b30bf6100466281b10b360f2c9838c1505d21b146ea82bc9cbb179c8064e5b83620af40eb426f958e296c1378a849cb311942aa4e5781ce450c0984da18a4e368272ac4a52029394e508865c9bf337e40c1818b1e2937e66fc8f1286bf0d7c08f4e5180be32a401a800e991332242ae4e4f89c22722726c45f083d392e24680f89c6b01f480b4a8180e62a02194c1990652218259ac6631669379e7eb8f990ba63f326f1c18903263c5a6eac04126d5373e48180fd129d087e229821e9b4b30546d24dc9833a0dbc8574a4f80ea093c87b4a43949e290a6dbc5310c5e111c06c8db69ac317946b081c522d90b8e13482e29b6f111c8f8844085ff0bfc6cac5ad254d1e0e07e8477072a44d21fdc4df20821e0c1fd4ce18af615948504cc988be468a2bdc5ab0aca15ea17fc2ff225d1d966708765199135e601584cc972320f45c84d1d819234726b9c54f166135866b0858a9adf04ac07c4d61839a35d2284c13b08f20c862848320966740f45994d39818644ea68ec42b1a3934a623e8fee9a3b113c4044d0b9396241407e895099db13b46d04ce581f24802670c3390641337e1498e7099b7196415192e6969f2d3c4c6425d84ba09647b34cd985920d4a66bcce1056533562a3855c969f247417f894896772cec5a741c18c9e191c32a865b038104de078813696cb1c3c29146698cde19a45b24c0b8306302a669c251213d30a60c18c28999b061409148198cc62062664c2f91d09331e03a9362997b114c6b0414f8052053a42ec69d10b90abe2bb82ae812715dc0494c8789f22ec25cbc1f9190d190e3218b96863b14c418e4cbb8482418a586d0d31619106e293841a9967177c6764caf81864c92654c0331d8132862948d72993f11f49ad4c99832e424a649c69b08ca40c403281411b6e05dc50381a11d01181e0138606991f0a5c7fa4c8d85463d325a4d1c91691053e00e814e9913149c943426b80ae09aa643c263193132163328fa48ec31a6c8bc45518ec215425bec2fb16f92da62988b6898fb0a849504c798b82347262dc37b243530963c48446983b01348324c0b818a32325d9c10f0226013c6e14ba983164d2208dc24502352e0e19580b51dfa47640748b82974b06645d44ba38a3229525cbc64b0cb219441ea4b4388ea195c97d8496967f178467f42c78cee0b1a59ec285078d1f1614087c4967317fc11c4ac98122037255dcb3f080d2a265448f56955b03ec98d43698f120da2550c5e7230d2a6e2b2859295230e5454492469517198c7fe4a899e621e8a539c5650b561642538c5310ac1294607e849e949f293c63e85f91905293e2f785f318f1290e6408c890bda321a510c5730455234e1d591c48ec3234c271876091a7266c270899c919714d4255421980ea086245fc56b252922de0a8929c913306f4175486f89f64022432c29720b1215606c8c9e8f0300ec1cb87810111214e3e687530fb71f6c2be47f38a6e05fa3e2c1d303ae17848b5474f85f2250a312c5c305fa258a28bc465034214cc0bd807b0e9e05fc07487450a2e19943318ecd209a4be406e45178e8a0684299817b02fe03a4841807b08ca145c1ac8151065215543f991870cfe18943e2865c8a2f1d140d0853302f61d3c0bf80e9210601ec23283490a2e1fcc35486810c4a197416487e11d9920163598ac890071ad456547f78aaa05441ac47f388ca18423a7c4650c221d144328465034214cc0bd835502a21554341817f029a1a7414f807b0e9e1a8c31287f30cb918969008d1b0082189406e47f38a6606840bd835502a211942aa87c5897a15823d0c9830f331af44d34775830a069a3a7c1a10a6605ec1aa869d02fe05348f086650cc604f23a2d14119451ce631286a88e6f196415182a10e6b45b48e2472385261ce2387c15902be066c28e470d9c6e10ac71a46939cda3c8a30fc61f0d262a6a382c04f24720f0a37bc95905f2260a369ccf507b51a5600f802902211a4e545861f071e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169690085a4a21f05dc1eb8d5a894319842c384a0a21b0e949cb50f997fe0442878c049009a05fa874c56b06f64ada871c4891d4143661da93969ed33fb425545c9a4863442143c2871ed2172458250d7924e42e635a8922a13f14f482950158d66249a7b4c287100b1ae44024a87816a0a2a09ac64b0cb2194432b86611132039c098819d026928a6181894e850f0a1c2dbc2d5183116d634383008adf1acc54385b721c50a1e1438c18888f1aec94b8a28850f0a1c83285dd088e4bbc0e390eb0b6a15bc86b4c618bfe1e8a2dad2cf0bba4bbc0e390eb01ce2cf434083cf215a0d3484f4287a0ca177422386270c5e05dc39b85b5050e4a0406d91a70bba477c8ba83b30742449c0e891590362436484683d107fe123c2b045b5a0ca177422386270b6a118c9d048018a4e152a2dacb3d0bba189c31781770e6e3a243309175079e42b41d09127069a2004863805b26de0f4480a86a8888f41942ee8687088e14bc7b485b503960b54317828300ce0c0418c8721151516d683285dd0c5e05dc2238c590a5e3da460a8c61217216d2630d0650bba18bc0bb844718b214bc7b48c1518c216d6143855d0ac213b47f3869b08fe1acc84685b498c31774313862f0a5e0a1463090e92741152e2a5855c9ed300741dd8f6898c3177462c868123ba15ac30490ad00a231840e881b1256d3da662c866102ee162c32b86510c963da2630c47d09da35ca223d06521e2111c60890650ad6326c832837b23b9111e3308f9d1146111c920828118c20b7a223c8a305023e7433091dd0c120e9416f8447218d43c6343906500de43c460891dd06f64774028856b0d0217743308177256e326c60a81eb1f3a228c6db82cb0c12440493e50f18d0e41940378c1107ae1774317910123ba01442b583d90cc205dc64d91831a7a36da877c0b7157543ae0bb916d1aea162a86bc02b208d15be0bb87370d06435c1e4c3c91ff104d62b781ef026936360a08d8ca1b3473c1e350d786124b3c07390aaa08f411c31350c3a5ea110a750c6831d41326e64d91c48943128432e50b9a59e04147fc50ab95c20baa608c6b30b6b16d460844478bba1a743508b5106aa0f1c2238245215d412609882e897c73e742ef90491b6d16a62d48be281271a740494d878d76361a854c8fd1366021449b4ec98d3a3b225f1c6b317c542967ce85df248236da824c5eb232131e68248c3e98e3149c3544a7d97b216dc53e4abf805a00840ea4ab9803a027a547ca8f0d662ae42db8c70951f1acc2d485c3157d2a3663c8a8f18f22a32850c1771f3a228c304904ca13f0a5c18482e8a13b4bcc7fbcff705d541963599064a127149c2b043b78d660eda843cca30c59049e34082e9024e462a839d38f1291419649385c313d9418e331865d0d4212b282ed1cf161941663318fed16a541561a780bea06f0b9c65f82eaa0571a8c31746078042181a80bc2bd1e622dc280ac6a10796341c079848e998333049b7500b8d662a1e35d8a869fef0a5c167813101ce0af27fac6b30d762f6e54385c317b53d860868f609f9b0dec95a4ec1853e3b0419845718b4a11842b84fa59e0209321dbc3b70b9a3e927d8c7f5215d3e962e08ab89f3b177c3134d29993e34a27cbd2b3095934a61e08d289ed330742584f638aaa45f2270c9db09c2273279bc2e71e6e0baa0afc0e902bd3d86082802e9ebf0d241b74f5b8d7245527a6c24519713d2e2a4917c9e8f44841774f37869a04c2798c0e705d5323664690709e530d3405f4cd788ee03f466b8498890f121c99b4f2381d204423bdd32b0ef53c562978f149e2f13b46944f1589da156a5dec5df237d2e461b7835916f706848be4b59813214e40bd47f38bbe472a259c4b301321fca5a3c5311d4520f686d8bbc8b1f20f45a3883d0b1e2dea41ecb91067220f45ac4f13852a314610a8c509e0301240eb45d5855a1d5c3f185d5251930162f08a8a951b2a346024c51881611ec09d8c510a19260e35d89829df71f2c3ef930c9d5311f499b4ea7856e3792241c4b1090612040e48e3d838600ba6eccdd9085610a47534dd99f6210bc754470d8e1a38f4214842f1bb112ce29b84ad096612041e0804b02fd31de15b8c769dc74e643694edd83be3b8a762cec511e53b36837815a8e5b0364050420b8e5209a43ea872d04153b2633282de812747cc0494ec581fa2512761c39513313b0689082e89d47179c8954d9b95420aba2eac5eb0ba92f166cd8bc49813179c5bf4bfb89ba158255acf35156a1f52547c5c30b522a3a546c5b715192ed65fd8bb518110a9e1538299021d3a762f1900c9d0f177c80648cb8746232a669c32b2181136626c868107c51cce3998cd29b4f041c6d34bbf83d62efa742c0e70261375e76281308e1b1c346eb4e838bc639fe298912a9cfb177c59a4e6f8bbe44aa736ce9b04123742733c4ff20cd31a623b8c6895130e4c2b28a889ccb098c11cc0850471398e18786989cc316b48e14d998a52366272fcc6d09f6193490f4e5b90d605ac442414381ca140c0a14cff8bca33fa72bc189034d392e0858ed71bab196c15e4dc78bc244aa637c52f274d303e32e832d26752a4e5498dc718de17146074dc78b7216b46044a9395262adc2d58abc99cb3da40fe8e1e98ef01446874c7385aa15e261bc3ab272d082e2d6820a982f02dc04f44a58cc6) (ReplayFast.packedGroup 6 0x2eee1ba836f150e0d625d9c30f22bd2dd634d8b74974335d460a88b294ab29549074b8d8f1e49fa5a4c47f16920df42914b7da12248045a943b5876a16ea31bc6370939164e2b485f90b252dd62f2866123712d465478ff885830b0415e4b4988fe2f2c9034493892644da361c68717cd18d615686350d1d0516436814503861b0a59dc271230205fa59cc1c705323d2494e81cf1e452c6e898898696171a6c2938dc6960b21b4361814495ff373c4e44adf8d662eea568c0d3257529f63298a7c8583196c16041538046054a549c5391b352a365468a9294df0f945374a6981a629a22ddc17d0b7515ce2b98bbe958b0664669437f86fe395242ec6a110b92a3e2b6910c83830c9c0e0413785b204da50bc32b142d144633b8510898f1994263421f84aa087a53ec657191d29de0688e02814b06240524a6f87ee4df2536d097267529a60c481a894cb2d445a44133a5d604cc14e82bc94bf025c027844a875b1ae41d64a4987260e444d647418e82221a51ec4e51399282e35984e089c7138c4ed49838cca11f46c88c9f020a4cda42bc38d0b050b0614d8f610582356a3a0c3b1073e3d847f688568d1314cc69580e902f516ee0858ed7039e260a2d4c1a106b115be87883b7848a407a1d9c3ab272e14c42f186512255053e35c814f16090eb672789d6867303a45d9414f82aa053c2f083b71d12282a0a7c14f076e15bc0aa886d075a0e74915814505aa0a1c343817707660ce40e1831707410ce614382d506a60ce43438a5f0626362c6c491f287674b143a08ba30b75053e0aa814f039619942b782870d0e0b542d4835306720ecc8f983171b1516a60aa856f0bc2053c3328c6a829f15bc0aa83b7050e05dc16a85a90cc23584015814f20021a2405e835700ca47ca344c1550d1229222d4c1550d120b542d446898d0e0a1c0aa82d50626297c2b783b702ee28f43308d61079e0714015841f0d1207b46c691f2947b055434487f50d0e0a1c16a831314be15bc51e833906a6362c8f94a3d82aa15bc2f086890fea31aa344c1f502a915be1db81550d120f3c16a856e8d130554505828705aa072c53291dd071a1a2452f8a3c82a700ac00e92c902a602fa532c155149317848f34a3d8d0e2b12505cff505aa05522ddd19325c105a62dd8e7502d23cba2ebc5dd0756234c45191010ada175a2d4c6bb0b511a2e32c829b053a1cd20aac1550d161774313846323cd1a2e0aa8a8e8b5316a453e415782ae4c5a08cc3290332046415e46259da6242a223ca6f15bd05560aa8533050e419433085dd078e189c8be8ae319261aa21d9c2870d0e18945be89108743369c6ad82bc86a302d405b8359209d0556143817720ca29940aa83b723ba0ecc1d08d5b0bba071c875868706a240ec07483171e910d461db906523be05dc359828714ca05540e391dd1e4a0f3c2ee907b0c5e07b48578e810d0e1aec8058be7088e2e3456f82151ba60804747415594ca41941db92af23be05dc8ee838d07660e841e7841f0bba2cf485681c707a2189c5688d5b21d61a2c15d81550c5e098c34482870d660d445058a49146e287c51e823318c240fa1a8ca69127e26f44fc89db13023c4c4f2415586a205547e485248d171a2c0e385dd076e2cf40bb8d5b21d6199415e80630e42231a534cb4516ea2d7c5b08b6d02764b6a494c2fd12d9170e494895a86730a1c59d8a690b862f6c53b833914d92b96026802e94d30a1c5728a6895d30af4837888e95cb170c59d4a7794ee170c5d04ad1844a0d2c4134ac596162f02532c3b703a64abc8ef91dd071a0f441438a6515ca2b4417e8ac50d662b3a562cac50d662ba2562cc3505222b12568c6b315a129962ee8a6515fe0bf435986891822283c58b8b1b163a18bc042903f04c62ce43d14c11a50a1d5c3ac85ff0f4a304451b903f147930463018c211cca18ba57fc2870d661a2c3448b611426180c57f4a658d661a2c3448a0514ca180c5524b358a8e3c52562c689156303f478843b798220edc9954aab8d3a2a2a54fd0e70e41260e0e38fec8c13179c59a45cd9fce15721dbc3b7130517062b590d8876f17341438687076e17040e583152382402a2e0c3b70b820b546c3454b8cc63aa2212c0e925c10ede21283b70b9a0a1c2a5852f0bba31648ee8177038e44ac0f68f610c923644874454b884a198c2ee852f230e41ec8ee868700de15ac86c828719da189c30492b92142152a52ecb0d06e1152e14391130d6629945028a77158a2a7c5588a5d0a962aaa850c6630a5e461c23f912716c933b633185dd0a5e461c8ee8c5902ee15ac33f8d911e2a33b41ec84a502be153c32a91fb26b936de02781109a7b404c1ac4cd58226003a212c42521b610944c1c5cd10091096212900b0b9a260a585cb0b0c06494a628c3152381109699585cd084a4e1a2a5c29118a110962e683b70d0e01bc14384e5084a152c0e586b3155629b45028a6519370a4466b40b1869602c25b2c52716c9152e21283b723ba01442ee82870a96071c0f690e90c9239fc5c4454b876e1774343806f23ba15ac83f8c9b1b6e3e748508531086e18242a58d3c884b0b542124a4d85262932212c3b70ad619fc1ec91dd00a21a1c0bb806f0cc233540e3910f0596109488ac3d7077d10962ee83a5084a36da66ac5dd20fe326c6db853119aa1092889c6b314d9)) (q (ReplayFast.packedGroup 6 0xed661181330a02120c1da813318461404241810b0a6e34ac18481550cca15e436491e1087e38a2241c133184614040858d2b0a6e120c2dd81cb039e027c2c4855d016a02dc9b08554890704cc6118501021614dc695881102aa19942bc86c909062a6492d4483821614dc6cc848321e2173404f41358ad604d20bec8eb02fa0fa41f58e4482fb39041f88fe082ab04cc60b815515a60c3c0be85dd20be1924601417d982e04cc0aa8ad3061e01448af817d077a0f0c1ba836f262a00b41be91cf19a607c20becc1b061e05f408582c1057a496c32a939495a704cc280810b1a5601bc0258ad3021614dc0bc8e7d203642c40ea4155a652055260dc5370a720ef20aacc17026605540378c390216306c2564c39826601bc60b8551077a1d2c7374c17826605546118c17061e309e8af902d22f9305e3c481330a0205f40858c5b1966120c69590f1182e0f6a611cbb102650556299813382664c7c0aa41338266055415d852f096212046e94c1b8ca612040288e7d07812fd6956806521a62bd492b4bcb861e4b4a4b3cf2b07d63c9a3aacdf7058a385a399c5cd051504ce8738132834b448417241339c2204cc0aa852f034a4cfc2538d0f057a195476841a5826638440aa852f1baa04340d286651c2a14bc399836d161a3b4455f92b50c591ce60a08a068e671e24571852f239e1ce469c46979cca259a0d2c13302aa14bc70892cf020a38540d284a70d2e496c76883a70d9205dc7fc46978bbe4d845c641a582aa4b3c0828297026614bc0d28ed123ba19245708f368407308c61c853d184d06967088e3882670554708813300a24cfc29784a7259e0af48ad86551ab60b049a6912a826705542978e111baa041470a81331fde12040d2915b1ff23fbc32686970a5e3a020d2cfef0c9a120432b86531b8614bc6ea82b9020a04343328c8d040606c41a690230aaa156a099c1550e6604cc2978dd5094613ec7088e1505720d6c3328ae31d02071c74e82250eaa06945f986c92256161460d41a5977e1e241f0902d21e602dc650828b10fe24840d2814f19da27ea0d2cde71c560fac0d28f2b05863e323aace11044a05542978e811d3a19942b5858b0d3e19745e5859d0eaa244c4d28e65146a36346ec814f17e92f2e3328e1102aa14bc740856b0b161a7c5df87891a0e3a3c0a78bcb1cca2492747cbbf1bf228d44b3c96705fa27da740c5790d9244ac2f4878908851cce0aa852f1baa128c27d8e111c2a0ae41ad82bf1c72071c74e86290c162b841f0902d0f1202dc6508225051621fc4908913034a1c34715814f1539069669b8e3f034a053c1f883f71b123f2a0d2cde707d63eac7c68f9b034a1cca72ace551f8138e655f92f31d020f7a575caeb15f138864ec89e30a7a27fa70ad10106e9343e02884a71a1d38460aa8e11039619944378a8d0d923ff412383749927356c6494dd59baa12c2708c375039605543328281048e457c2bc86c91ff9383e7dd8fb5085e3ab2703ce071c260fbc7c14e0787ea0f9c7074dfb9f7e391c0fe8f8e9007200c5634df9900a2492475cfd31f9e0fdc71c487d86d608941974821a02a24922acc04f078507065ae896a831b193c57441558ab2055418785011ae205541b59103104e440418785510a0237e42b0855f10fa208499e41559bf215648e0837506de3d2415e910103820ca4327905f0a0215444108905120223bc4758155031937e62ac82bb009a0ae49aa91c106de04441428ae9004600ac59c85dd1bf237ec538924f23ba0f7a6fdc50122be442c8f34df986de4c441a685012032157a69cd05b0c4e15742ee846103aa00b41ed4a359cca4882385c70b1c29286602690210cba30742b681d48e173e141f58f8a801b110c6fc800d1066381c7008dd11bf61c3438548338886384450c88331ee20fac7ba48338186393c38b871b22361e6c69c8e2105fa059c5238a35145e29041c7840b1f0100360068e011ba237cc6fd80c5106500366fc8e11001a28667a983eb1ea9003606180331c9e1c5c38d8d810f36388450c81671e323c7c790800d1e3938867a08f431e7e4042644c0c52191279e12b825f1c41277e4e389e713be4c044db42398bfe08e23e7c34b1911108622584208ab3439c2ac87cf0d0e1544280874b039e3a3c7418b888ab31f3c34385011d1e0ef429885589d1f1f3c3438501029e15447e98e4521b60fac7f04e898056008408846af90421abc47988f7071e23d2740c2970d020b9c1a682970d023fda73accf520461b4a732ce651c5607fc7034e65841207f46728f910ba63e2272ac1fd1f21384674b83eb1d29381e7038e109c9f032c0d54e3f9c7e0fac1fb8eb29c7f3adc1f88eb09c5738fc70f85d31c9115662ac8461219d20461848d9d102138a615d84b118b6193432b83df1c072b8c95b4dd387b6373e230855c9b373fac7cf85d31fb92efe5df8d9b07ee0fa47144d9b9c5a0fac7da42c1894e0e8c1604d8d9f7a3edc2e98f949b170a5c1a6909c99a70c3c14b867d069a2b847fb4c939ec20af23e7cc930f9e334a6c4ca9d08162aba6c3c5cb19db16c455e4cd393f6324e187915f20be193c15e8c8f809a044401583de99071ad44f64c618d6a276a61ac6b513993086338927698270af4026900e9823166c1754bdb87264bfc7ab4bcb9826320c2e58ac2977f3eec71583f11f65) (ReplayFast.packedGroup 6 0x1d743e68e608ddb09b456e46af94ea2eb42df8b9e8c1b1834518847b14651a5e2d7861a8c1b11e423b8a388bd307240e18c928b9b071c6ba87348b8704342a545af88c22aea1d0c3a1176916461d38f608b13011c08841a5834a0cc2268c4d10ab51616112888c873b02641ce8e5c86af0cbc44683568afb129c289456f9c663f141f58fc68ab343cc31345258cca379228fc99b1d862682289ce890ab114260868f6889930fc41fb8fc2898b16f44f743d38aca1644802857c87430e841e98c46897b20ec5a5833d06822cda243ca1f1726021456c43d3871e0e4c61643a187220e4c60f435d90ee085444e43598a3e149435392610f850a767f6874083331a6c6384169a71626520a2c6b5137104be4828e2113c625ac4e5850912fd042e0bb8c5f1abe227a051cfed21f10036873810b0cca028c0068145228214cc1ba836f069a04bc34f880701b202fc2a6917c828b0034051810b06de051485f854f22f90516006810b014604be1b7837522822dec097811907a609fa097c66522820dd40cc8bb1051603648be8d2b0d1212f426282b9143104660e181c907410036051810b22ba0034097811901460034085915d0b1104be0e591c103450466051800d0d3638548188584801b0034051810b0b3e1a0c14b92ef259e199487c8c1305d6166c570400d81460dd408c81691da2073c08580a30502456c2cf836f0cca0b7c0068487025e2ce41ac412f81460af40e7810b0b3e35e4088400d81460a04085915b0b3e04bc2938ffb039e2b8c1b7872d0c2645741ad86650c9e0a641948d5b14da442c92184c907ae4b4c3088145001904be6098dc9053a04ba0b4c1190502199416f925b157e2b8c08580a30b3e0dbc396861322ba0d6c574829905720ca41ac910b25a62e2c0c08dc9083a15bc5df8e3f0b8620cc0fe82c30a26245208cc0a306ea028c085915d06ba072c57181c9168e199411d9101048e44ac7fe852706de16bc7a4811902d116be57182b901460dbc1de810b22ba0444074833525a62efc88590331bf2183434b435d81460dd41ae80a3057a042c8808ae322ba16bc19481699bf205a4984435da2b6028c08582b9009a4b042cf8ae91d06121c9278f1706ba04422ddcf1706f634a22d7c0a306dd167e276933e8b131a7483d87011c2a1bb499686f302ce1b241438a471412085450e44218d421a6c34f806526ba10822c2c0650e622c345718140890f1994243416982d216ba2bac2970cca43e46098c1082d337340fe81688adf373438688f4899301445f4448392b6077c4da425784be095c7d044599c0e1c2a21fc6f305821a741b887091a7a1b02160c183030a1bac43986f0834715e4364419987da45f2051c0a30346042c299819883472ec4051c0a306d6068c8848064834710fc0d182c1021510fe53881a2858b27a41c989c884d7129c92741a38346072c0d18483014620440858665056e073c0e3843f0992311467a858507ba46a42cf41a38216120c0d184ed0779068e24180a306d6204418783090216199415b82bb22022b8c0d1822d038607241408c7325a613242658c4519ea09ac058802f1c7e037c9848575045a12d41ec827f2486060408f86ff0dc60d941da816b08b1068e051830915c6440415d82b702160dac2418811061e19948378abf1796132425f84cb0986311481081a30af202c49848225104e07041628a8702b10b160b482c51cf5068e2ba836b07b2341c921887d209a189c0d186a70e1d120e051881102161994241856f056e073c0e381cb0b1210fc1bd8a2d07ba167e31392c089070c3c085859f090636441de459f902215bc1de8b8706f63d822b7c30f0907055496943ed8a9e1534826426b9c6637dc6f88ddf1c0a1d5469940a38146042c298819914e105f65c4815582aa05f41fc83ed07e638da058c9671bed028e05881cb039e028c18782bb06122b8c1e3856e828b120c41040b186120dc457182bb0216364415b8811061e19941de80b10386072416a8579107a1b240a2817d0992132c25f8c452486130c67a85751e9e1634683859f1a96379c7158d9b07d6378c7c68fe51fb63e6c1358faa8adf4c2429b8df881630aec0858d9106120dc457182b710220c3c83792672072428c52e80b109ba16ec2bc85e92256149c2ab92430f9e3bf469e856e8b770dc431786a70c5a0374651855c8adf0ef44ef8d9b1bce378c30f884d110a21ac2d990a916ce23dc98088fa81630dc4837926706122b8c15d810b1b220adc187835b1b4215bc81d80b11d9915be1de92d31dfa1abc7458dcd07de0fe460345379cb62132243c1c7087f15ac21f44838382077c4f986b313e2077c0e0443fa30a121c01743b5914a2cbc77c42c18a620666261855c82ab05f40a2c14507de0f9c72141459c760fd47e8413380560f0a085d0e70266042c18782c10a720dbc0a292cf1e92423c0bc414582660b048a0810116a204cc08582c1061e041c080836f02aa19f40a28d8a82ab0554085830f06ea066412292cc833304cc0aa810b05820c3c29c836f02f606648418b4706b20abc64189e8858304cc085830f05820dd4299856f1a550b0608591bd0266041c085830f06de0dd429981550cca0edc0bd8199100e091c1ac81510e65042e61181330cca0ed48a0853306ea0dbc280810b1c964b540bf817900a245cc8f082c12051))) (q (q (ReplayFast.packedGroup 6 0x182c41343ad8d020eb2413ca431f591f268e092f28e7b1adc54245db904e280a1f1cacb0b5a3202119c0fd1545081659182db05e20c0459b8b3914c60f8c8e085c5040a2b345878a09129a2c9c580856704661cf439d87c90fbe43342ed838d081231bc6598b1896732cdc591830105b60bc41f191c1124a16b4102893d13e21a0493889f712fe085411982930e761d8c9ce43e3966e2c8c18082f123822c8c18082db05e224f450489f712fe0f8c1ba4b3785b62c8c9444553853e154c80e83490d0244940d249438d6e250a597c297165e41a40e18b028f8717bc3e14b2f852e41bc596cae120e12cae14b9069020e04042f89070964719f49344b058d2a2c0e0f78f3120e12bf648a8395122d2826938868314112b4e1518e22821304241d88ed6959f13ec8334a2b869a0dba4b3c4ed176231bc4b34a29a6460bf242ac6750b5645fc802927687a716ac1e9460198c62f220b0c0cf0c0205823b0ca29262516d65158c0102762e3a1f1c26315690b6e24e82db0aee3e9c9779209203a4bcc837800d052e199417883e30b6a2ba41ba8bb106de14cc279834d20e232e43248855076d16d624e86ed1f4d0f8e97781d5036e4bcc55f82f1001a0a5c332869b0ec23234340909309f22ba47a583e2881b14f491a43ada4e6039c83842db85b60bc424e91c108190b6e2da82f1050e0b6c2f3849d1cfe4e4c36442db959e16d4178849d001a0b6c2798bb107a2277a16dd06923820eb407d868705b6313c9688f4e959f16d417881c320d2013414e8aa5801a12720b8c69b02e129ae43386b515fd296e2448d6e8b6b0bc42da91c115a50c0e48f8303129513362668354946f14cc1ba836f1426296c8958245210605ea518c297004602e45c1904893bf1a0c14b8c13215518460808b048aa70d247604493817a18420f4c35503d10d4660c81a990d6053c249800d0cca08440b18b070a66450438784b90cd245f45fd868f01261fec5c883510f9a06a487882bb1e6a34ac04f8b0b13bd06a6006861307ca19941ad84270bbe2ef416f878f216a1cfc3798d59058206a42a98472942714cc332869b03322a6412393552361277e2bb89de941f02642f38b4710ba4032249c14f09252816230917c92f7201460e48eb8c92441a402c02d246d124e24988eb0d662012475c493165921ce54c8b78909b45a48fb81788cdf195c1a24633833645f2249c68718a208fe2bb81d284231acc4268c19029e08fc24982110c662c1a322c531274d18ce00686650bbe2ef416f86331d0e2e3420286c88c672e9c36444938422124c29a86630c8a1acc34386330bce3ff4550819910e62f1c33185e71ffa213c0cc853515422d14509866f16d921ce4278687141e2c0c591866f82760c5469246338c66124c32286b304221ae4337929b178e2dda337cbc719be2d12319c211092619143598687159e2cac2ef929b1606085455a928b0f85124e2498d270c8a1acc5b0936d1549124e69386450d66124c4398a1289271acc4b682910cde159c97486330eae1d443e884930d9521ce9b68a048eab140453842f78eee4312108c57704221acc4de42119832053c359884d04221bb417b4211847e0bdc55f897b0d662d74337800d127e21cc6268a371e6a02143ea87d10e861ffc11b868f0422085426e84e1172a36843aa48738cde2f1427083d1072a48a4933893f124e27cc483808503be3a5217bc14f10e60bdc475887314620a443598e71186528c63598b5e91d721cc3598b1690e7053c60c86b311d61acc4398a3114d6201635c8687100a2ddc9b68f4e94d7074c14084850bc22a2c3298bf50fde0d120eccb8703b128c65188b61154a4db4626487383a61a1c16a8b2a8a0f14f4283449d8d6621ca17ec39509390bde17e830305ee29aa56cc5eb25192b4e5968303100929864d989c3071e268228fca490a3d0bf617e8a6095770bc48e044ad895a3e5c99784aa94db29b40e94a9b8b5a2a6a55cc52916910ece1d9800c94eb00ac87148cb8902232a093c2a3024d29b615c8c7683b7076c607472781a61c9a533c2a119b5046e9c2811a94bb1acc4334a5b8d4e09240bd817f01d23bf2525c2910526299a518c2ab072a160c3ea875b146108fe16a8b06828f051c1a4823f203928f65798370946731bc2714a3190ce0ad2514c39507222ff23dcc2550f71287e39691d501412876095889886630a7c7a383308d8b032436243bb817e28648be854914390e9e1dd83a71741138e27189aa943b3bf455c8cb8943314cc8bb4a09853e0d2480e91f9034927be297855d0ac213b47f349679b22327c23e84ed25463a8408749299452248a319c0fd0c6646b434742fd85fa2bf2312c62505fa0c0c4a048eb8d0e47fa045c0c90115229600690d4913f4494972488d8d6621f2442d2810c5521f651e89aa90e72dac4cb470d8aca1c32435c6b3109b24a449347358d6e2b2a376cc6f0019131e1348f92860b2474182898c84df1bb4137438187021cd20b8c171098d20f682d86a8907731bc8c048338cca2e02413c5bf1495201e85a85fb04991f3e4f1840b13750bee17d8bae847f08fc1b8470394062a740428a5a8ddb1c0c5f587030dd91f0e77d8f348ebb4a742c28a108eab0a6419a888d1d991cd68108d028e67319c2df8aae876f01241db470f990e0032386c67703be16b495e87288e17) (ReplayFast.packedGroup 6 0x2cf42e68ae106de00ac06f80ed01ce03a41a693932032189c1ac85eb079a154c0ff82091c0237cc70980d30d7d154e7108dfa879b2af45618569079907be59182f1014204fc0e581c715c2182c112939325ea200c7328f4e834b0a5c1a481ef034915161828c8f014204fc1828b23154a0bc40e382971606192400681cb0a8a151e2ee8a8a8a8b0a2413789fb104e361c5f945138a2604fc18280a105e20a5c58286491d05144e09f85e3060a02840e382f1052e14d44758b0286c70f848798884860b1cf4050413f814204fc16ec10505e209ec16bc30513d509ee33e8b2e827f0284967800d052e04141788e6715c20dbc9c98349027e2ba434a91c10c1608ac97a8f5b156e071673289f6827f0bc434b80a081f307142a2888681430ee405080f91cce0bc48e08fa7251103e6050810505e204fc8ae8513060219842f2819901f214cc1ba8a2b230e3d3207cc10505e204fc8ae8513014209ec0e681c50cc215ac07c811307ae175a07cc1cd1b2203e4266810e827f028408282f11daa144c18086610bca154c0cc813f06ea28ac7a6413f820a0bc476a851304f61a0405085e50ad6162c87481cd0602439c33080f90aa2140409f874b19ce0b5c1b740f98bca07342b5858b0cc206640e2852f1ffa31642e08545255a1954427802f00ca0b7407c826b0ac104fe2f286610a62073409f86a884f7028417885470bca09ec0e281ef039a13342ba802f06f6162a13dc0a10a8e179433082f121ce3b5418091c10bb614045d882f11daa1544280827b0c160d8c1438fe88bb73ff413d860b0ee1151e0828b4f237a144a181c54722d909ee5218929060617cc13d45d7982a00bc2cc884f083115d633086570ca215b42ba45b594ba342a2bac683182a2874017454783de13322a2c1cd1fd9144e83989ea89a31a6c2958c08899b1a0c56940a19f4e02841dc44c1a15e4a042aa43b985e23b5418040a185e202841ba8a2b1ebe45f41dc85470a9a32e406c80be87730bc40508a2b06de3d7c8de83b9099a130414e8b3d077513364ff806f2089028605084cd07a2133405091bd0772167c68581130982477483f8051077e14c42f18661227e4c72266c0a10d020ee417884c1040a47748938737210245b21e6caa915962a7455785071585028617883cd12ce130426691bd014202d405b87e0899b483c2a7854d0fc113068de928888330a8c52d43cda37a0bc41dc83cd251210641ba82850141106614e8754879b0ee433082f10a5e10642ee86a911d619541e6441998de106496083e088330bc41ba43cda24e2cb21dcc3b9020a2d3a1dcc105237a27aa1d2d02d25ea0f7c1c2851c86c71404685855102260d8a050c0a112790e86082848c86c7290c3058f0a814326ec0898d0b0142294448242db95da0f342eb429d8bba477c1d588d31146194408d90c2840b1a048ee90e900a24b5a0fbc6431106162a0eac01d005604ac2668bf682e342c497b4107948a041c592412d874a0ee460a410781fa3122082c577020a009400d82db1646237c0ea4105840a15dc17881f7020a05c408383d70231041e834868d020e040434082970cca2afc2f8927305ce04b414e909b0a661a042608c1c853b12e40064171820a07dc102829716460b6c2bb82f102e241a42cf8c1324e6365c00b83d1001a144c14e869d0e4a1fa490783a082e3041410282970aee0bc42cf8ae8820b07dc340820516460b6c2bb82f1020a4b548348101020e2cac0e180fb02e230f44fb86110a8a272a086d0690aa628da082c1f70d02081414b8b2305b60bc4268810d20d20eb400b810518260ba41b1869d0d361fa4710876e86c70bc4102829d8d0241a40e48574820b081408682f103920a5c0fb9069075a005c0f584d116460b6c33285770bd2041414e8fed0c0e49140b881a3265a0d8c4dd837b0e4a0e442da4363874632cc743841922a60d8c899410d840a0a5c2bb82f1021a2ba22a2ca29137504360fb8205052e15dc1789069075a04342f844d183ee081414b8b2305b615dc17892ef001a4b3c9c983ad03d61f2414e855309a21a6c364932d0bb61ccc09d86ae89a31a042ba40a38cca0a5c32e92ef01464b3a0fbc205052e2c8c33282db05e207dc34183e309a24b5483485330202041c07d8545038618044f890d523e607bc36482e714a641e2300cacb0d6a2b1c95481ef140115163418205052e2c8c33282db0aee0bc441d85f105ce1cd44f889f71396151434e906d217a44ca2a2c57717020b7c23a854513751346178820503ee18044ef44c18982134241dc5a7160118062cf81f687c71a0c14b800d15c213cc1758bb1267e304a0fbcb23040a199416d857705e22a8c0fb92d520d22cbc07d864907c6435416f89f713762f04559860083ef2a8c59182db159a0f8c59182db040a03ec14b866505e207dc0e18b030c9243542f08b0b05be2a2c61e89f7137615145e041f796460b6c10282970cca15dc1788b0115d201348378abf107617c490490710c920b7c39a89f703ee4a04853841f14692c061378289104d2b36102873d852e0bc415e43e387c627c439e4a0194020bb41728a85833e157239ac73515092a8e102857705e24b3c1b783490d2e2a8c51b917d157e332a551c2f1040a0a5c59182db0aee2ba4501c2d525111a5e006939309f21a5a4f8c5ad13e1170e08285c2904f)) (q (ReplayFast.packedGroup 6 0x14263d2863689c70c248e044c98a6643c43e24171a45a43c4264817103ad132643981d2898f46341a88d0a895f3ab47dd8e2d1f7e383c01984510115127618c8ef0891b3b144cd446d806600e46f844579f7643b47dc86c51d59111e22884551fb5108635a894e882f22ec28b425f8c2e11b210cd0f103a10026010802b004e00b434e869b0012105c10c861303da1bf402b874700ca1cc48e7835315ea442c1158efd00ee1c241ad800d1c3641fc1169133194632fc3b78d1521be11543a642199a024d9c01084170e72008420b93670dfa1dc412f80570d3a00b4384910900ca1cc41a9822b08ae003438086f321be06bc2e9907f058208b410c44178d3a09c403380b715e610821e6c3cd001a25141f1c835014225621e6c79901421bdc53c42b38ace03f415987510d9611dc397899c879715ac33c8e0287930c2c09a431f86860c7a1ddc29307762ab489643bb842a382489c43b9a2961fea198c29f113e0cc21d0c94107331d3c485438b89c63c5c43e4311862219f418c437f83fe082470643679c4e3dbc1008fae86c71774330862708be0e2c8e2819923450d764ff834312fd0d6632e902101ea1daa1a6c0cb00c10c1e2148bef06f20e6217dc0a105f63032134c17f02f603a497c410584d204120cec19d1d090c168d4862686070eac03742e79dc60f6a093c661024d0b7649e821512fd0b5e2d685650b290ade22784290ff90a3603a916684df00dc02e937501963d52134c26f125609cc134893a84df09b41348992834b276c35a89d6827302d41464135801a04d434e83530f12019209ac00d062e04d409c856b034904e60068317026a04e40d282dd0cae19e4299866523e643c45c041e98ade132471883e91c5d04e60068317057604d40d2856b1cbe04e20d2c2b70cf22b8c137413983d20adc873800d062e137415d81350cf219943698cf5256a02dc05e8ae3051214c4293905b24ae105c16b92e102720694173830285af149c00690c105ad0c0e491891712322474634892085cf14dc30688f511fa292447d8bb912010b7600687aa85af0d4c0548e7b107d0a266e786d284df199432e8385256d089697e835683d3003418b8845026b003409a90e70d3a0d4c6d841a5834a07a209ac225026a0034137902d0ab909be3538362844b04d42f0855883d329e435b8a94826b220c09a4133803a04ca09ac00d062e199409a8691056e0f5209ad0e702aa04d20ead231095d07163268c6c834b14dc479413f8b0a056c94e4135801a1e82093c5e31fe504363328ea6820b244435e8922820300741518c948147149c28e40a18142028c0bb80b30036018c36440eda2f601f442d88a711ce227443b80ed067a131a076c35d11ad028e05081010172028c0768105052e0bc43408a31211a367426981e8820b0a5c05080bb017202cc01182f123122e0c1764101877203b605091bd1739028e05081051045028617880a1052e028c34180ed021a1a7435082bd0202072c82f81c707a2003409f812723ba0f64037924f26ba42f445141278142028c086868305e20a5c15e80ed020201341e8800d20be072c00b82890e1209bc14386c8821b03b405180a1042e04060828101021a0b5a080c0ed014602841e8800c81db0bc405080a301da41a40e58683052e040434e865120f601340e38127002e04d40d283032389069607682f10142072c051906902020a5c341869d20f6049c0268017026a3b540e386a103aa01bc5b8813f8b2213b42844135851204d200bc063002e294c17341358c161c043848771026a0d9c37941358d3a111c56d85f317bd049e0068ae1099a0f22080c2f1014203b40519069009a0402086c2f101461a0c82f4101838e15d443240ed81da028c341810505e2417c16b40ed8146028417883e28147028407680a3020204340e591dd024e1a74674935d217a0f1a093c0ed0d0204342b580a1052e199408091dd00a2071c16582f1211a0dfc15e410d820a0284051931105ad040605182f101da1a0482f90d481470284967800d25de03b414b82f1075a028c3e485cd167a0f3c7948126814703b417880a1052e4b3c1d681eb001a028c1e58da6814703b417880a1052e4b3c1d681eb002e0034977835b0d020afc080813501461a7c364929321d6304c06f86f10de6356435f4101820a4d2c08282f101da457c24640ed81420a5c17880ed20d201340808b2d0cfa043409f81c505b904fe08682f1014203b414b906902022cb43248a2b06de0d243f991c105e20692086cb0705e20284076829720d20404596867d009a043416e813f038b1734037413f814203b4178829720d20404596867d21aa043617880a101da043417880ed01420a5c8348101165a0034324804d0cca04fc2e68ae114564824176901d05be06961ba8285077504fe05080ed05e241a4026829702022cb4324867d027e071c74181a5001a089487586a70c1641ec570939314560bc41ba83b722fa32e40bd8519038a2492112c2f1027e071c1ad829720d20404596867d05560afc5709393044a182c5218e491f223e8472a8306827f0bc414b906902022cb433e83a081db03b424e80ed050e028409f81c705e2072c57081a5272608a43598981124e24fc4fc821519c903b659180ed02d107be332819881db07bc1ad85450a260c14050813f039e2c8c17882bf0bba) (q (ReplayFast.packedGroup 6 0x1b943738d810f5e1c645d484e70eea3cf424881631a32359a066c0950c9e3dd46aa88b11a1a058c0b3822d045e3cf47b38a172405000e25a8f75000602b42278f7309ae3c6c06682e502423dbc1bd809507e602cc06d804508020dcc962858e824304847a8417383b63d9a090ce0b01ba1b5436d90dd0e321fb45d488cd01be122c79e40dd9c160fcc657834d1d26036443f40cd89ae3c6c4238f771ef612d41f980c101ba382c0028f510e0e36043d9871709d2474414381208007000c2618f768007000c06680dd812a02cc022837b258a305457940cd8006025470580dd019a3c6a06ecf751ea203040c280050e0e36043cd87170c823192002cf51030a12d404a83f3018233343f68ba9057e001479e90b306b64afa066c2d901e232c2001cf511ede033470580db06e6033470580db1ed60d84129818700063a4c0388815191103360c380031d2601c425a809507e603040298033257e344c36a86db21ba1e1c38c825d067e302c46681231e7a058c78d832d1a3d000e1f98f750182035c06c8e0b1ed63d441b0818709863ddc19d92bf0006033204acf75012a097c74985db1ee2180406e8d551aae114c2278f7d1ee6133c26a84372339037612f8e9301ba3ddc17b8e0b1eea03647b5835f02e622ba1afc0050c0212d412f8e931ea2036417b8e0b012a0fcc06084d71e3621fc0c2835e819b014c0c38a770199180606e809521263f9a2edc0dd05ee382c12f8e931ea23dd406c8f6b012a0fcc1c6826f0db61b7c38c879b056e3dcc30080ad1c9e0d6c1b08f6f176e485c203878884bf3d4417b8e0b006602541f98f751a261b5c36d86df0dc61c643cd8c0b1e7a176c7b88607084e10ac12f460787e63dd406080b510e202242358edf089e181a2edc2f71c1600cc1f98d130dbe1e6c36b86e31eea025405a842f11620adc438860c88cf176c76f42f7812a0fcc7ba80c1016a035c7498f510c1e3dc4217864302c605ac0b38edf1e7a176c2338f730a06113c17b88808c87035c7498f750c1e3dc421780db1ed60fcc06088b10dd21e6c0b984728c1f036c7b5809507e63dd405b8d551aae0dec2008fd907b6133c7bd8d070c42183a31bc4671e79183e31689a68ba33cf412fd3451ee5063e0b98f7481bb02541f98f75108e130c7b88f7b01ba3a4c06b80d91c1621fc7b58d2f0c421b740c787dd1ee64bd42c6814f0ba1037605b80951ef6211c7b884c307e63dd4060842f01ba3dac06d8e0b0c6e097c7be864325ea3dcc5f786130c1d097e229825e8c873dc47ba842f012a0fcc0608d551aae341c67b859d9d963dca06ec0951eea02046ab8d55016e3dec26183f304c618842ce840301b9167681686d3134e167431646378f2a17de1f985cda23632ba28dc6171ef505ce3108f7a815712d489040959ef205cc2e68f73070602ac74980d91ed609541278f7d1ece393404a903881573de47ba845107e602ac37286e922361e6c3008f6b01b618da055cf7902e617347b98383016602ac70580db1ed63d4412a824f1efa3d9c7268427206221c42958edf1e7606cc57240ab8b9a3dcc0558f7508a20fcc0608d551aae3d4432186d50db61b7c3e087190f3611ac23884272066140c2a08543096a17dc97a8f7d1a0e146c73581671e79190e1f98cae8b9b3dd422883f307121e543c9911b17ca1b8c2e68f6b01b2036c7498637995e382a2e6c3f31eea35546ab825304aa093c7b78f7d1ece18dc749842b03661a347b880510c86382c34085cd1ea11a3644088b10a0614140b18ac51e791a0605b80b306f6100401783dd204e165c5ff4643972e32a231bcf67048240e21c4c3f31eea0304235842b1d2603641c48f6a82e73dd47bc845107e605cc74980d701b23dac1c48e0b1ea23dd41f980c10c23014c3ca879122360294001805c8c030fcc1c48f7482e73dd47bc845107e6030405b807102e63c6c02a81930f0e1bd43c887c708d6109c217842b1ee23dcc81985030a8217ce25a84b71a863dda0b9c1731ea10e266908f7a82e701c47ba8f7908a20fcc0b984b50be6029402980011c16036c7b583891ee61b142e9c22d045e174a1c4c0531c160e243c445f387e63dd406086d50f2211ac217842b1ee23dcc3c48401264a382a0b9cf79031201c47ba845107e603040b98787253e1e44281846b084e10ac300417387e6014c705838902e622aa1f9cf750be63ddc1f98f7a8c1b3b7c303c5db1ee517ce1f28f75016e02cc6aa8d571ef60fdc1f48e0b1ee2036c06b804506f6350c4238f6b1d263d441ee84b5099612fc7bc862103123c6c02a860704a609541278f6f1efa3d9c2cb8d07064e2d4c2f946079eea114403880c10da24a7c213842b0a0618068198f728be7094c5798f6e8be305ac85b926e87f30fe47bd45db82c6059c79e80e923c9174e81c8f668b9b21c476f40cd8f221c4c06681ab04e631922e0ccfd19f61aa22c8c2931e6a085455a8e710f96098c178876326d20db22bac30f11d6417a2b7d1df00dd0eae00b8720824f19e433f8500815f049c3288537109e1a6c34e85e521b2162c0e5838d075615bc88080af04e20f1c384873f0d9218844d383f30e96211c3f58c41173228fc5268b1e8adf15bc41590d08adf1a6c818855380ca41745718a830a8b028439045378bca198404c93a30ca221742c545178d3a48ec83a45138b02) (ReplayFast.packedGroup 6 0x5be7ba822d0002439470581671d2600cc04a86c482cf000400884450a624aac0b384f909da129c1b441678002004422285312556355c751811281bb35546ab8a988077004407893750bea1ff2008c16300763a4c023816f1ea23cf40c180dd1ee23dd406981a70e2e446c9ba80111c15057621384370b3900ee01d80dd1ee1050e0618caf02861b6c7bc87191cad03762998561108e45f2056cf751c160fd42658f76814f062c01980c307ee0564657842708561b5436f8f7302ba1e6c9a385032346332422690031ef900ee01d80c51ea100ee000803b1eee037478d80a702c6382c7a880ad0ee9037601d8f7702c60004073916f1ef243947058f510312069c056c0dd0e2d00ee000803b015a3cf41f78caf0db61c640adcc0b1ea102b68728e0a80773d440ad8f1b0076058c056842701121b9c38c81a70312061c7bc8f6f09ae0672056cf5100f600ec0b1800102ce022437086e70eee1c640d380ad0312061c7bc8f6f08c21c7c5d28ca31ee63b1c209415b8076058c0ad86e70112109c0b3c42d24863dca0adc1630e321dd47a84159995e030c65b414381a600cc65786d70db61b8c38c8089082a302c21385d0826f062406987950f2e184488d8719195e01847278e9304ce44047b541219c16046e020801081eb092c08d40f18002109c21784451d25037688d918f1ef5036e2ee928f08ca457c8f340d7896a12dc1ed84611ef103069ba86df0f361b6c3d884e7056e12d43c48f72815746644bd409587ee3dea046c42f0dca174c1b240118002018a002c42f0f01000e201806b0003000474980d71c1603647b580031ef23d447ba83f3018200447b3824100090046029818908a201d41278cc7149e1c9c38c911b035609cc1a6400580023a4c06b8e0b00a603647b580031ef23d440c48f7508a2025432c864f0cb603046aa81bf0452076c1938f3d1ede01cc8a2400180063de47a88f7508a20fcc0608071002211ac3c987910f2e1b8c38c800514d202240008033014a382c2fd8f6b04ca0232002c0ab1dbe3d4400280b502c6059c31b40119eea10bc0088f7081573dd40018f791ea211441f980c1007205ac0558f7100224c9c0444011800a3dd405b84270856468c7b94007a29a3432002c503000a001c79e80111d2603360b38f508023000c04a8503000e481c79e800502c63d440b28edf01d60ae44494007800a058c7ba80031ef2114404a80b501ea0ca40ac8f6f065a06547b380071d26035c06c8e0b1ed63d4466383610e32393a003c095000a058c1948f6f01ea02d40ac832d1ece000c7bc81951eea114406080071ed6036c70580530bee1c72003c095000a058c07a80b502b20cb47b383291ede09740018f79032a08bc0038e0b1ea205ac0908ede800f3dd40018f7908a2025432c864f0cb603046aa8d5700a600cc68e88091ee610bc1ac8f70800b3d440028e931eea000c7bc8451012a0fcc06080b5031200447b780071e3602ac7b880cd0a821f1c38d81a6819b000c7bc80b70be502ae2179327116100460018f79031203040d380031ef206247ba845107e61c4c38d87c10f36150c3fc86b10c26346c7be40059eea000c7bc8451012a030405a80d701b2382c7b58f5100a6062400280071ede0d841298a690e261f04540854101563cf2003c0f1220900167a880d701823c6c3ba871722360372001c09507e603040018f5105b200147b880071c1609bc36d8719034e000c7f381371d263d440668f3d02ca3b7c023809501d600147b8800707e6382c13786d50eee00447ba80b30a0622047b983831ab6043a066c0051ee20fcc0038e0b04de1b543bb8011012a3dd405a80f502b621e40664137800a3dc41f980071c1609bc36a877700223d4404a8f75016a059c1728f3d1ee603d40ad85031101001e0088f51012a02d406b8e93000e059c0b58f3d1dbe2184090c041054d001e0028f711eea035c7498011012a000c7a882d911621b840ae8007026e0ca47f38f1b02863cf2003cf7501ae3a4c0028f7111621b9c38c80db1ed602540018f5105b203040034011800a3dc404a80031ea20b641f98f750182058c0088163000a3dc404a80031ea20b641f980c11c161b1c137401181b6035c7b58e93085e22c437386e90e321e6c65e8f7d082e001e6a98f6e800b004470580d71d26036c7b5809500063d4416c83f31eea030405a812102c6059c1728f3d1ee60014430844f0d8a0c6c1968001000e1fc47b341218022382c090837b02e504867ba8f51012a000c16c93030e2a1b8c0088e0b01ae3a4c06d8f6b01822b54044812108560df47b942d9830e06147b781371e3505ce06b8e93012a193c32d80b31aaa355c01c8edf01d64962008cf51012a02d402c81731e36061406e86db0dbe1c643cd88cd05b23dcc1728e93036a0042172c16b08cd0b667ba844f0711004604a83f3016e00448d280eb01ea140c76f825f98523cf20b9c003012a03c469f4121812a02cc116822f1ece06d402892c504510336281825e800b025432c864f0cb63554116822f02e5000e04a8f75096a000c7b880cd1c164dd436a86db0dbe437438c879b09ae3c6c0028ba91ede3cf40c880f502423d4212fc8811ee5048646682b702c621e47b940cd80063dc425a809507e6030405a80db01ae3dac7498f510986135c7bb8f1b030a17c476f8041019a))))) (q (q (q (ReplayFast.packedGroup 6 0x69c0d581631a46382c1f581372251011601c8f71002a1c5c389911b008a4dd470584030f11011600a90dd098603c47bc403980223b7c01c805d1d2500e600a804b000210dc04e8a9706fa355c29981e526c90056008806d1d26005401f80391ee210dc2008044807302240368e93002a00fc01c8f3d1eee004476f8001013a10dc73c8f751ee20f9c24a809509ce12d4001409580223b7c07187ad0846026c5aa4015812a3de420480151ee9026e0b28f50812b02540368e93013610e406e409b80da3a4c04a84371ee200040248089013502560088edf25da3dc422e80391e7a01b47498f77012a008401f841d1c16140c1f78c291ea102569768f7100da3a4c000809d0113058c7a880111dbe3ddc01c8f3d01c6060c2bf8f74807300e47bc808902c621e40158ba281133dd47bb806d1d2600e47bc845d0a3246947b880111dbe125401e80891e362b447a8408980723de40cd851908ba01fc00080ef193232c414f905505d900e67ba806d1d263ddc20480111dbe02247a881890706034c0d387170e3636043cd8e731e36065c04a8f71086e02b43fc8039083d02560698189034e1c6c3cd807f081200041f387f9007202fa044c06d1d2610247ba8015007e3ddc228807f00223b7c00081631a46109c21b8f71007a12541f3808908d61e546c0877d0f5e39cc1cb839b09d63c6c1bb821108b6136460a903681133dd40698f50802b382c067801480db004476f805d800a3d42023c0111dbe00160b58004802b3ddc7b980111dbe382c01a8f7507ea11444578039002a3dc424a804680733dcc22f80de802b3ddc7ba8e0b07ea11440088edf006a017436f879b08d6109c8d185031c163ddc7ba83f500223b7c01a805d0daa43747398f1b002a1b7c3cd845101823dea00ac0111dbe065c12f8f50800b004476f8039000a0054056806d1c1604940ac406d800a0004675404586fa367c8194015802a3ddc0028f7500223b7c01c80011ee610ac0228e0b01120f94036408980223b7c01c8f751ee610ac06480890dd21e6c765404587ea056200acf7500223b7c01c8095213200167ba80111dbe00e47b8888b1162382c37286f9000a0f9c7bb8045002a03fc2488002800b3dd47b8888b1c16004476f80eb1eee00142488045000500560088edf01c2038c78d88691e79001645886e50df2032401c8005002a03fa075c8b10dca1be4064849516aa005400240458192004476f80390806130c2658f791e3603c407086ff0dc6108c458808901fe3dc42138491008a2e2204ace0b11163dc404a815908563dcc07583ff0f1102567ba80951c1503c60088edf096a132c9c68f1a81d703c41f284051c1603ac7ba40f1896a004476f80ad0a2a132c7bc8f1b0326052481286db195e426470540eb9ea2004476f816b028502b61f28001015a03c407540ad9ef2490c1f28789096a000421384371d2603d478d806d015903d60088edf0326052437f86e310e23d42078c3e50a2a0fe47bb40d781a2354a053c773078d000e000800319d6000c1bd8f7500223b7c7058035019e029c1ed80bd089a3dec1fb88a901810336213842b077e012c74940a79eea382c06780111dbe00d400083e507fe01747bd86db0dbe05dc38c879b014e030422680be818305dc00084710c2e2bc47be40a78abe00ee0088edf033e066c78d8f511e7a05943ba40039eea004476f8f710076000c0c080a71c164dd406786db0e3203042288f7903363d445a08f3c81833dd470593750dbe1e6c0468f730ffa109c4009032814f02f40008a58800700ec7b88f750002000c705808d1ee601fc170408da6ea17d415b403b80223b7c7b88f7500023ddc01d8f1b01c23d442af81850afe05ac0b28e931e7a066c4568560808f101c060403b97623d447b88f7700223b7c24a80111dbe448447b81651e790046008808d014e3dc401d8f1b01ce3dd4078933f2416382c06b85891d2500ee7ba811b1c16011c0748f3d014e3dc46aa8d5700764dd422986d51efa437446384b51751011e0538f71011a3ddc000804707ca0fbc9248e0a808f033479e81211ea2029c7b8808d0022000401b86db0e32302c7498079008e4aac2228111021e232c2f440cd819a02342af40cd814e023400888251fde223a01bc0371a25029e06685310952013c008837b014e0f147bd81771ff2045a06fc51b1ef9035e0468f7707ea32bc36f879b0db61c64061801108d611442278f791ee621e40ad8f3c819b02342b040a786f602347bb80110002037c07380e91e363cf40c580a71d2611147ba806101ae047c383879b019a03ae0368e0a819b00447ba8001088a02347bb80cf07ea0572030c0011aae0f942008e0b1ef6033c0ae87952236018407a8b28814f039c78d80e91e7a0dec07584011c163dec7ba80cd014d03ae0738f1b01d23cf40c580df011a3ddc06b811f1b021c5c0ad408d802235546ab8167011a05bc7b8804f094e0dec6db8ac1244a03ac29885e3184a4e6c2b5918482df3dd4046800121ca382c01d8451089e3de428a8f72811b05bc000801121ca382c0b38e930066030c1f283ff00ba3dd47b886df223603c43cd808d08e63dac309828a82df059c749800121ca382c1168f7502de0f941ff88a1085e3dc20b7c16f1ee63dd4000801121ca382c3c4851509da3de4089845100763dc402781cb1581) (ReplayFast.packedGroup 6 0x14f42bd88fb014a23f2025c2f1013603043978699201221bc82f867909ba19343258667009626644da89bd135e26b406680a3071a47140a240a3935a1ad482989b90a7614f42ee89b11b52028a066c9b30b562a22025c0c105e2417c324853118120304178905f2012137433c886f0e5e0184066804b0522033c85289c919ae275a067c0c1019a012c178886f201213743978c61193630d2025c95300961082066c0c105e2417c33c869900c2003485287aa8183026c04a806105e20bec4dd853100da00341d980c1019a191457486550d6a39bc4fd40cda382411204dc09b019a025417882fb238227ec35a80c0819b026c06685e10e5e0bc482f86790d321562066c09b01920bc482f86672012137433c886f0d321cbc21383cd034a0ef406680cf13c2149c1d240cf819a2724162909f13f903362138469190629242628fd081930bc482f86790d321cbc2f281f68137109c04a82f1013624f43978699201221bc82f8679127e24cc49684dd12621934325866712724b741c787a320a61ad43e8853b0a7a24ec2bd8935126e029629385dd1b52147204dc085012a0bc406086b701362494488872f0d3240244378919001a137448b8c9b1215026e06086b70d6a109c04a806105e20bd406482fb12a220b44fd800d014a196c14d868b01361d044f589cb072a03343968374819b03345368eb2819b0bc40ff820927263742052c00d00c2028417882bd24ce4e4c57180a51b960b0c73640c9884e018405082f10e5e1a64437905f0cf20334006898f0dee261c06487aa819b109c4a58947128a253c064c38f0b72287c4418eb28183025449382f905ea27fc178869912a600344cb40ad9a163352052c0a105e2039c6098cb10c35026e05081ec812b0284435408d87d237aa030c08d00c20bea01bc0a1006d0236502853301420bc41b78375176245048be81a1017e03640bd84c3011306843fb406d814218945ab895080c30bc43978699184d0176138826880ab03140638f58809702844a083990142012c3128950809714c41788abb047e252406d855c808f15ac6a1858a808b17748e28387208d00fe8ee85530802029a01dcb8301d900e632b8587096100de17983a0802b45d40288b8880270ffc8ba40118ad217e410a8295063d002e1458374800b3f5c75e842d1fbd00060008f5080070cac11540019eea011c74980131ee2000400184271a82012c04f800b000a3dcc6ab837b019a33fc1e04003808e3a4c005800300a600e2001c0031eea034c0028f7308aa062403b8011014a1b4438986408023011c74980131ee2012c0058079000614ec0008d551aae004478d80151efa095401f8f6a802b0dec5168463256a19fc2cb80bf197e132c26983470cba2cc409492c5036a0aa2008c0031eea034c0c480371ed600ec01f8f7d0022360438b86408023004476f80131ee2002c00a403f808e3a4c0098f71009635546ab825b1ece10f411e403b80223b7c07080131ee2000c7ba80d3000a3dcc22a818908de1e543cb8d810e3249bc08e8e73035612d415f8f7706b60cfc6a18c531edd00de0088edf00263dc400580031eea034c0028f7308aa062403b87b91efa063c23787951b02005693784b51f99004e00580471d263dd40028f73011a00e2005c0031eea034c0028f7308aa004476f83e500163dc401e8379085202342358e0b0f2a100c3be8d351eed002e1f280471d26000c7ba818900223b7c00084011c16002c03081631a81002e01a8d13223a2332001c0051ee6000c2278f748007000c7bb800b07f2382c023803b1d25002e0098f7d008a3dbc0c38f79000a3dcc03b80111dbe00040058e0b006a032c68980890db6097438c80148017004476f8f7900263df400080451ede00fc005809504ba38d40cd8f3d02ca038c0c380031eee3dd4023857f00ba3a4a005c0031eee00147b980111dbe01540058f1b1eea011c74980371ee21254214806c812b3de40098f7d08ca01147b780111dbe00040238e9300f202540b28f3d033602fa04ac187000a3dcc03b90ba8027004c0238e928113014c044401380063ddc00983f90076382a009c0451ede09840c380051ee601dc0088edf0026382c0298035019602268448d128027004c02ecf71006f10041384013808a3dbc130818700063ddc0028f7300ee004476f8495006e382c009805500163c6c02e8e93007601b42148f7480db00147b9837900223b7c01e83970ef21dfc3bb86fb082203fc281816302ca46cc79e405d885a3242009c0051ee601dc0018f77008a3dbc0c38261006e382c0088edf002600ec74980c5085a4ddc8b0401380063ddc0228f6f002600fe0698f74802700147b98077030e098401b8e0b06f2004476f8495007a43dc8b08d450df21df487f8713072e109c2168e93007e348c6688163045a035c5aa8f6b002608f410e8f66806f014c1f780cb211200da022cf79008e3a4c000807903422bba01dc3e504e1000e0018f78807309c47054015807638d2001c0051ee6211c7b88f750006100c0468e0a80070044261884708c20f6c1c28345000500160088edf1ea200540028e92802b005421d84391aaa355c354401588b6011400a80110072382c69185570e3e05e201ccf7500723dc49ba86db0e3201147a880d300fe000401d80be808b3d447ba80d300723dc47bc8189008a)) (q (ReplayFast.packedGroup 6 0x2a3c83f85e518b20052067c36706fe38cc0fe8f7e818b003c4d040c388fa36442768c9f15f640bc26d40c18b5a1ca4802859281730d240f18a0881670a4c89787570ea21f8c3b18ebf0d5a453a056cf0907d63bfa002cf0f1d7a3d9479680050425029e33e906a811711fc2948523086a2ae2043cdbf09f60ce2042c0c3010e3942041d1db0935019e9bf800f00ce0b540e9406f89f629c2033c94312a500ce2988aa0801f19842ee81990bba00cc06e800f00ce211427d801480cf00cc397800f0bba156202bc99f134a102c4cc4045930e1adc4e6403f924e245448d8507124100ce00785dd006647742c5856d060900ce06e8033007e45f40338057008a1574297855f09ba003c2ee862f00960e3481e92d9010601bc58a8603183d020e4a68603189501be2058b2118862ac40f0828f173604fc1408bd480cf037402285dd0c4e00fc8be80330aba14bc2af84dd0bd6003c0258d0b135227dc4dd89e3120a25444e59061071e1e8c93a8ab080af291c520840b145d00e63e789f6806716dc022800f00de019c02b808316e6003c022804b007e00e478a8685006500e6446814f0d1e07043fd875324ca349a019c033029e1b2401f85dd0a5e00e42ad858b10c61282041c03f254a17742b58d4923ba0374007804520f9015e007806f0066053c36480dd008a177433080830ad647741028d49187e043c02b4083801e01142ee907f0609019e026934e80af36440594045808a003c023c00d18310116007800d02d100ce053800f8c26037401f83e5078e012c007917d18de157c27f80330e5a011402380cd1d55011e30980dd007e0f941e3804b001e45f4637855f09fe00cc396804509e63882022c14f0bf63eec7168f5d1d5a3efc3fc85cd0f2900ce1f28613045a0a0c0e581130066053c1db85fb08ae4ab425740338396044c11686131a163bcc7778ef508a205dc6b0801d005602740319001015a37a477680330856022a007c03f0abe13fc00782d503960c62007c03f0aba1a842ee855f09e613fc26e804b22fa0f1c1318c6f0c4e0f9406e872d0106003c18b90af214e0a5c2b591dd211a440c0e382bb01b60e3423a875d142230645138e7b1782030424b924b04721e8a007c5dd007e157c27f80dd07ca31bc1e3917d00961374279855d01061cb4350862706d60c24408836315c61a2c00791030bf60cbc02280cd13ee011c7108eb51d3237741008d88808f388475d404589ba0f94309814f0cd21a3c3fd879f008a3aec75b8eaf1d1a3a7c74d84470ff2034c0ca8057051a1e42022c14f09ba01141ff91dc808b198402284930d0a161c860865d0b662d0c47b400f81ba0f1c1b58363007e0f94637917d0096157c26e84ff09e6020c3968613001e440c15d869300cd003e06e803f07ca31bc1e3917d0096157c26e84ff09e6020c1848ae306c60aec396800f008e17ec05c80851bde080477040838e5a15dc3098113063235ac1b585b5001e01c403380851db23c1c78180c508562c545738a2f183e020c1838de0810b28ec5758085040502e67868f091e0a10ac1014067829e440c2fd8edb1be23c347848ee51dee014c12c8726808f1cb40078703029e17ec6f88f0d1e123c1423684471a1100fe01f80670bba02e402380e1007e019c06e92f10bba198405a80bd033606840cf8d6d00ca47cc1e3862723ce47740e581cd076e08ec19980df0d522a2c2ab80cf14ce330206fc30118320c4c3358ea5144d033e1138b3302fa033a023c03f00ce037497885dd017202f40d08065008e124c06f40478bba011c42240e1807e038426083c681c34a3c01f80e11cb2066c24980dd25e2019c7f38ca300ca28642a385dd20720ccc3308ed10aae0dbc42280e3061227fc4bf812f068625aa071c863224e41fc2478d0681c300fc2ee862f09821774070862f20b6119406e90390a66499c2ab852f029e00fc0338285209a328c0cd83330d66138475c8c5f090d038606e803f00ce4bc42ee80b90342019476840b99fce406201fc0dd25e2019c01f854d274100fe33f91dd0ad6153c06e85dd203218bc06c803f07a202cc6c88c59094902ce028911480cf037497885dd004a006c011802700f202cc05c80e100ce154c54583bf23ba46aa070c5dd0c4e0f4470c40b9817602e42aa40df8cc220f206ed20f01ba1cbc87a928f151e11941ed40dd81ba01bc181856f16d2011206ed20f0bba19840cc878f220218ba06dc66106aa0b241688e530669035e34e912a819f123490c8551093903364dd930f120903261a5837081832b5c57c833d15b9029601481568147198445f409b8d6e27b204ac67108ee44d2030c00d0a5e13e483b912a800709340bd82230005012e05082f1012a012c4b5872f0d324024437905f0cf225b44af895909ba2574326864b0cce259423b806120a6410435a853b0a7a14fc3d1879d12d225843c287d90f5212ec04d89630b56159453983fb07fa05842ca409b8a4e14742ee8da90836479a030c38d07260e3c4b1939712b5012e04a806105e2012c482872f0d3221bc82f8679120e23e447988f711fe026c47e88551201026e030809500962414178905f0136032433c89070d6a4294481409b80c2012c1788095120a1a64479905f0cf223fc39788f90cce192c326886f11ee402426e890711ea4b741c787a30d6a414c3e889030a76) (ReplayFast.packedGroup 6 0x167c08941098576439c24482a30142133439085a28207198409685870b3101ee0bb807f00fa01ec11088971f7103fe8ab837481df33c467986a8818f06c4780409da67e2ec44229009061e044c0818a71002203bc25a82f120ce47bc3c483e1018e220c1ef80b700420274084806700ae11640ef88ed01fd0426302806700ae26d44b289c505220e3c26f8f108207158407784b50206149c553855f1fce018c0108cca820703bc25a855f154e16ba07ac72300b103be008884520120c3c03381112012042c18781d317621fbc084810301ea419c47c80ef01fa1f144df83b103a90446088906720120bc418781030216257c0e98e690eae1f644e880ef15b22a6a088c10313a5042e00781030349042608180f5176242d408490570c9630dc87792568213040c5d890672202042492b80b71a5a03ba084c10320ce228c077c95f13a6274407789d6820717f407ac83101e903fe1da8443090503d680482f1061e019c833895f01ea39a43ab87d913a626742dc89db0b26275207ad009176223e407d830f00ce03f472f89be81e30e5415887570eb21f4428940ef83be19dc2b291470f961f5c16b40c787be00b40f840098012431a062c6b31466282a059c0511065029e4a6814f1e69021e0d4934a80df34dc06a80c71bb50166043805912de1adc4c040598022029c4bb80b312f201bc27f87bb0bfa157c2d7895500960164106406f814e25dc05989790b5a015c006806700de25cc8038bdb0faa25d43ad915d250a0c344aa40b3814e25dc5d98aa700de015c39789730b8a2f6c4ba406f80de25dc053c00f12fa1ad44c0406f80de021e4bf86b3130101be03389810d6e25bc27d8acf108a25544bc80110aca4a142d68ece806f00dc2bb82ab03a500de155806f05e2470401b406f8cbe15dc15580a70a5e13ec037808723e612cc32984ab100a4a62043c52f0aee01bc27d82ab010d029e32f85770556029c8f985330166030604c886d0e0a05fa059c57700ae29241de8b3b0e49029e2bb8057014e0ef452485e1055607d43b987250e5e20145bf92b520b5029e00885c50cbe14c455080a7052639c44e383930e45029e4b988ef0726024e07e82b504fa14243ac4057934a176402b85eb0126178431340958d3642547b64093818a24b402b92d30aee26ac2fc89a30cf2457c1788839001a46f4033895905224c849358767037225c434e809280af26ac41b80950bc2003c4d589a125a6197c006806700ae25c434e91bd18d62a2c4ac88f313360a4433982b280af4b4c32f80950bc2066400789a1001a019c1f182930baa4c842048057071a32ca04ac00f1342159c4d5801125a624b441c800d00ce0f8c8ca89710d3a46f44ac829101824c844d186790127197c16f8c6d0a3d022e8c683e50a3d021e0e284ac8023208404389170126137407a89150022019c045891d20ae199c33c867b0cfa247c48c890d0aca0a443c18bb111d1021e410809309ba03d448a801100ce022c48e8845123e02542fe906b014e2464804864d121a021c17892c302120a4408191af071a4c8449040958116247404984dd108a247c07a8915122616ac2bd87cb0fae025448c89211842249a04ac08b0126137407a85ba810f004404580871239024e410809501f600440498e5f1169024e059891921ae208432f809501f603d448a801100ce022c48e804b1cbe024c48b890f248e1e9c3ad912e81671cbc41040959042012c07a808b123a025457e8917093e1e9c3ad801100ce39a448691bd1051025604a8e5f1041025600880b305e201b407780f10116247400880b300da0bc4077915f123e159427b891900ce0284486829101ea245c57e8095124d03be00880b300da0bc407a915f1226004403380a1121a0a4448a808b123a247c92a857a816702cc008808b0fdd02ce80a89250cbe0044033808b123a03bc48489270d6a248c04980b3121d03be80a892501ea2454008806701162474916813d056a1d5c3e88921219a0e4448984fd1b6a03ba07ac829124e405449280f50d6a248c08580ff1211042e32f85df0a62461c48788e909a20c748e9891b24da213c09d90e70dd503fe80a89250cbe1ad449185df0a62461c487801100ce022c48e804b016702cc49040f58116247407a82af121e004448489210ace14e4033859100960eec2f586151f3a248a07ac08b0022026426490d68023004486b403f852e02843f9830925de0eaa008c82101ea1994045891d0a6624842b380ff0c9a192432786790cf623ac98a91f3123e246449380110bf2243c01f8d7d116e15245f6802d14c903fe936905f01f31cbc1e440db81b6457a07ac82121ae03d40458829061e417c8e0818c81eb03d4006882881eb03d480a8925061e20a207ac82101e313e480440ef967e435a076c53303c9022e493800f2171021e04389270116109c33a80670aee197c35b891109f614bc5678c6f230e292c48984ad08ea3382045c42700ce245c57e88b524a232aa043c427124e019c47486750aca24842fc927b07a600fc48b8913010e13fc0458dc2802324842f089090022019c493804b016500462f08909124215dc2c684b501da2434008892681db0c2c13d40eb8d36145a073c3af01f1038e03d810a81c310fc1ba40dfa4ba0d240a3837113de0a2a06ec30f0d32003206dc30b154e1cbc09a40d38796))) (q (q (ReplayFast.packedGroup 6 0xa5c0068665057e1d7c1ee83db0b1a12d425f84c30162042c6428d0700f2288406a81051e560fc46fa410582420fc408281930221048600689e71c3a06bc66191111bf904161f88f9b241a09d206ac1171fa102c608f800d000a1d7c1ed84c3097e12d41ee858d01e20b3c166830b052e199415f8055188a18a46838a21020a02c48fa840e8163000c3168579016204447cc8fa91c763e1c0c98451035e03548da410587d60fa40588e1704ae387c0d78cc3222237fa02ac72507d21b22002c12123de055409083db017a1e2403280f1061648743328501000a375c742866e800b03c418581210a020f6c22680bb0f1201948f783df256a487414b800d0cca0afc17785a303d607a47f684a300ea073c940862d0af202c4024800303220154002810504c22f0c7734121a43a0a5c08f84cb097e0bbc09083d9218e0472090c6651b7201940de411fa1ce055208ec2970cca132c622859b26dd046e26b84cb0ab5045e14380388217163415f869d140e025486381410dfa0b3c38486f104a2445c3758cc3035a06bc115870081e3439c0508bbe819b0e5402580f10c7218ec2c0920505f903260d48f5a81871adc4f2409985224ce203dc4ff013901de27d809c80eb07247f6407384864822038c23314c501861a5814b019205e40bd905121f60cca01fc53302f618cc65c4039813201ec0e989ff270200e401f89bb00f627ac501807100ea272c06689f7127a0b749858f38807f27fc822800d007201644ff85df177a278c03989eb0186018429c8077139623ac23c89f7007e159c16e896b0ce636cc79940c3801a01cc5de89e3120a030c1d4810b01d625aa085c3a9139611e401c805902760d74190853b09e649fa075c29706121a0c3e4901681872ef44f1803900b2241409d89ff0cca2764710904b0f7e1db452b896b06124e4c99682de80e70b6c14e4039a5123b2403d89eb013201c44e589bb072a27fc35b899500ea03344fb85671e7245c43e9840900721e94688852700e5026694489ff0d6e0b544ca407b801e4a2203bc0990cca0b7c42e8e8680eb00344dd89f700e214cc4e58f390fa61e9425c807393b22fec923407193fe1adc376899480c327fc387938080ab01ec02a8e8c8007000c03880610006053c91986b311b101c600780030d661ae447040618d662342001c0610006205a030c6b7105d000e001809d09fe13ec00680710a66017403b807500c21a7442887010e6248f407540718006027427f800d00e2019c04e84ff001a137432f84310332202c6bb881e80e3000c04e84fb103501862188c028007000c467866100e201cc03b81991192045c3de810b0a1a142c460847b0a7614bc03088c311d6030a08bc003119e003c46e88d500ee01d43f28120800701c446a8d650fce1f943b6811d10ea000c085889b15562302038c6a70d3e235403b807100ea21644728117119e0794007887511ba360c136922e822f239446a8d650fce1d0c08b88750bc2047a08bc07100ea08da001c00300e601c403a831b0c3a0c8c1928889066e0a54332889103320c24967815f06da440411d8e768217000c420807300ee01c438887bd02da353c44481ef1191000e46a811b1112049408b85330216233c6b287e70eda187444d88e50d6a23742f08281000602448be87450c55042e007810b11b9046e092807700e219943878a0f11ca230445c88d502521e2c08d412591aa049443a412980e601dc03a87b50fbe353c6c18d651192237446785dd033104960388075024a1cec11b4125823a233c00788dd00ee01d43ef81219b06239208ec07100ea212a08bc37104c6045c43a88d511ca0474467800f023f1ad446e411d80e201d49178d64822f045c444870f1182239403b807100ea35b450788dd117223546c187e50f1a046e0e58433072a233a08bc53300ea239408b889b0d3a046c6b681e511ba216446785bf0f86235208dc11711360dbc178837104c601cc03b807100ea21d411881bb0e7618ec14787b5266623245f8850e822f0dc4131807100ea18743b485ff022e08d443a41178c3a1da43f1807511ca01dc6b688dd1b062352085c6b511c9042614c822481970a1c050868f0c6a18c4767407f80ce44e402c40799f1a3e0c1f88e12805f09fc1ba401788fa1a0c017810b00f20ea42778f17073e01fc328869b20c6400403283d10d062b8400b82eb17624d4200bc0510d060284095810f059e005a03fc663005e042c03c8f170d0611f41e8838080f7032c0688e2480f3198c23e8683005e042c03c810900f60e0478b407b951a439c36440798a5e00bc08b86630d0611f4810810b01424a440eb800d023612c42e18d3b00f201fc4098ca51706112403d411b822e198c341847d2042042c94881d7005e424475183c0822f0f5c78b847d0d424a4408583c109da29c2088cfd51fc60fac723410f8d3640c439090a300c9042e29781e509da3ffa084c4f10d06415a017cf17193e0a84151810900f200bc1cf83a30caa0e9c14b847d09da14bc5d884ac8213327c151829f052e11f42768d731b222cd465c810e820713cc9b883d1020610644278c79020600ac00e8023005219842c385d68207122409582a30d06040c1e884010216028433282bb0e422262081c01d004600a405081090afa129c135810302260aec54f410994ea00749b981090217) (ReplayFast.packedGroup 6 0x36bc6718da31a2e10bc0c8800280d3018400d8d8480c3006c35286610d4619940348d7f036201b406381d31af6112c66780611f4901a603486190c4216846de406d80a23312034c069040e248a034ccad00361a9433086a30cca06c466280c703a601442258c8b1f4a329c030d2fd085e0a1c039405b803608040fd8c9c809f006c33086a30cca06c416992fd007b3e940e9402583f209440f391968037009400d86610cbe19943b98cb500f215e2012c04f00361e2435286a3007a0094612403d8036198433183bd0036015c027865f0cc615442808dad07e23702012c8950881006e01e801b004a34c201ec03d0cbe1994036805b029e364a02dc061007a016c32f866500da0f94027863f06320c541b58287003a351c3fd87ff0ea61cac0348075017e01fc1e7833080d319940278661245a04c2030c663007a197c33283e50d4a1a8c03e8069062a0dac143801d1a8e1ffc39580610226170454280758cbe199418a82bf00da098c31f86471a2e0bbc91381dd041e0042030c65f0cca0c5400e87ff0e561fec3a982871a8e0afc03e836b00da098c352863f0c8e198c03088e325ee065c68b82ef03ba004403f9227041d01a632f866500da364c1b78287034245f4034405b816a02dc02d865f0cca01b433083191b263fd401c40738cc2197c57b404f80ea013a02dc6610cca466413f81d2809f013c352811a809f025402d804f00e618fc32382eb06d64dba04ac05b03ba0afc027835b096a098c32f809506d60b4c0518da31a8e345c0c380390022048c00e8d810ffe1c5c3958e4f041d028e02d865f022d025602d865f022e364a034c6a50cc2197c33186a30cca044c034405b809e016c33080c9007901e63fa81d2809f013c3fa86650cbe0c0403c407d9f6204e203cc0730cc2197c33283d10af24e0a039c05b0cc2197c2d3807300b6197c3058a431b8901d632f866500d901ce02d814f0c16371463f866100e617e42f68c7506a200743fd87cd0e52248a039c65f1e9d01a626380ee80b71fd4027c6650cc2074a01ec65f007100ee05783b706e100a62988f4480471adc4c5401984a2006200ecc19160e0b540078023003a13cc00281d2803b0284359801d00b2008c014800f0d0600ec5d88d8f03a64bbc075847d106500ee007880e805313745388bb10b922794014884311b621ec40688bc80531374538800f176200a46b8800f07da186c07581d2805300140ec838a8047031401480a1050e008c359868f0cda138c0658b1c805302841438023001e1acc062868f0cce19b40658b1d052e0c24979906f20e1008e007934a803b306435c86b313fa02e4184800f069235b40e940038006087a00cc0030e990016002800d26221dea002c03d0052001489f801906f6487414b800d0cca013c00e802317063792011c00506f6003414b921d003200a401e802300e60f7400e913f009e199417782e9023a166c93c85a306162064267810d219601f407181cb0076139440e4023803a0dec00c913f009e487414b866500a239d200ec37b003244fc027921d052e00343328023003a01a48678883256a02dc3af82ef05d2166c1858bff20b20f0c0e5805b21c101a600c837b243a0a5c006806900e71d7c1ec884880d30dec00c913f009e199461f8023052e0f742b589830265013e90e8297001a0284390809505de1d7c1ee83db096a042a01ec00500320dec90e8297001a199401e804f025603cc86787890cba1d7c032404fa27e028402784d3021e321201ec6510cae001400c837b243a0a5c0068665007a433c44192b5009e1d7c2d1856b17f2422c1858f9d21a900f60028029025600f41bd83dd0ad64874034856b0ca2195c00b80b280d3194414b8665219500f6328837b243a0a5c33280bb1bc900a600281b7005244fc1bd921d052e1994050803d009e134c087865c809f433c05e8130807b009400f837b243a0a5c0068665009e0f741ed81eb096a0bac177810b007a3692027c029004a00641bd921d052e0034332845b0ebe019413c82ee807b00a4012801f06f60a5c1ee83db0a9629f41e140198d3a0dec90e82970cca00f402780190b0a4a7405280f7029a19742c38ecc809f013c2318d9d0d3a0dec14b857307be01a40db88b280d300a400f92d916a20f0a027c01f1b3a1a741bd866507ba0f6c63e847d042e0f0a01ec37b243a013c05b83dd07b6070c00b869d052e199400c803d01460402027c37b243a013c05e834f23fa054c1118018809f0dec6ce869d243a0a5c034804f057a072c0e18051021a04cc30483c0809f0a5c19a837b1b3a013c0748e3c80d3367405f837b243a0a5c1118019007a007434e837b0cca072c65d8073070204cc1e083d90a6a309201ecd9d0d3a199403a81cb020100666ce869d052e1492002c005005a00ac14b8027070a00843328383003201945be83870b320f8405b806b205a33d433e8155254a140200cc005004202840348bbf00060e0c1bb802b005a0a5c33282d1059a0b3c67a869d04361c9437886fd0d9a473c11586eb0e121c0407281af05761bbc01e86f321be00640b2892e800b439c08f80f1000a003414b866500f202dc5e883dd07b61a7425f84c31a0e003418585cf21a901e6002800d170601e482a846301e20c2c34e800d0cca2294316905b23ea1aa203cc11f01e2001416782cd0616)) (q (ReplayFast.packedGroup 6 0x6c01040298d0e0084011802916163d3a014c023008e14c401086450d0e0d44014802f0076025c2f3802d14aa1102016c007008e00743fd879f00420e3401680c523d2497a01dc02106a2179c806801d0ff61f341438856805f04641848be6805300842f38028805b040c71e402386a200743ff828725062532010c6b3004230640d4801d0ff61f3414385770046011c96792f3200e31ec1e8804e804730640d48021050e028400e87fb10a62532010cc19035200743fd87cd050e3cd200cc7db014d00261c78056800714cc00185e503ca2dd40288009007e00ec04882710de60b04122837500321c22004c0032282039c29981e503962de485a82450041000e2998003001242d43448d2b02f6158402084f309f240d4031811522fa0dc41ba80b706120222004d17d08c20024564800309720dc48be81a1228215547948009000601ec1ba8a13062900861ba83710de60b04586870901220066360874522f90026004801922fa1a6c34e92f100ca0dac2a285a8803314cc123805a8007000c04e85331676015c0048077077a0082001c533167600340258003004602448a0822d06b60c54016837101fe2134794844d00ba068c37982c10e121bf410d861301a20062016c0030a662cec1408249034601d2011c53306ea1c84124805a800714cc006817b0c66000c016802300ee00e2016c5330d1205ec83a84c91a56450406f919b17c23d2c017827f06e20b4403e4003801a14cc0014009941e0022013c5e70a62016a010c0210aba1a9c27a83e500962efc1e48027070e162c402402789ea0f941ef92b50042157435391750a6245f427d80db0c4e044c0468867229246340458aff0b7a17bc7eb402189ea13ec1f2855700962efc1e486912086145450d8461070a48e4016802700420234033806100aa021403f809510ce4e4403981e906822c6c1b8805b03a207b42f0827f202615c2039c1a106523a4202ac0550e7d01861f284f500962efc1e484fb1436019c0108027005a0e1c1c284610a2a410c34891bd00c20164051807300ca201407681d080e733640d080730aa9028e1f28a1b24720234015838508c2219c58d8b65067a15540d081e8812b0a645f692390d5605e2046c095274a02346f64095815a37c2043c4ff0042286a001c00302e10216001828880ff000c173407d800602aa03cc00307a901d600191e080e7000c165407180061b4a037c00305bd01b60018c6a80d3000c95440618006491202fc00319e901760018a9880b7000c35440538d7a27f2028c003230d013e14b83090759010e2958006806b1d8402b4023810e3062004c0030a66179c80d93a316b2297c85881d6800f008c0038035013a010c006804f00ae13d427d896100ce270400889cf25ba1e9c3ad9284800f26c401a809d09f601440018035000e010c027800915264ac44ee40098012027427a805d00b6014a02ec09d09f614cc00680c080b7442c5bd8f6280a70dc454392c11ec5002604e84fb001a14cc02e91cd0a6e03845dd836b25820022028c0030086003400780070a7205c2027c035237a008a021c0352686001a01ec67901b6217a019c5b100ad00c60018a92804b001409a4007800e008a00fc39300ad001e00380348037000c0194007a37a001c01c801b00ce2f5c04e84f509f601ec02b84dd003e2d8c51c8c3b18ae0a44025800f15620e4c62a401f813a137400f88fb1936258200fc09d09f6270200dc01f006200d401e801b061e027427e8ae90c9e4c6200dc031006a2a9c00f89e50036010c01280c3169a1c345e74043a62200d201ec035006213fc04e8bd3007a00d401885fd0bc213fc0fa855f0b5e411c0109034807b00d45538030806b001c01c4031801a008e01189e4803f001c4f2800f18ba007c0078e6317a500964f286b714f5007e007800d17a5006e35b8bcc800f1acc4f240038006198435186650086074c69881b3100d000e001801b2055000e001801b0cc2197c01e858d000e0094491801f193a35a46a8938921fa421436a80310b8e3612018c01b0cc2198c332805f006200d4916811519dd007e32f80251246001c01e858d0006006c33086a30cca074c916822d1f4a007c0d6804f2712014c6ae825126f2447c84287490daa09dc1ad80510b8e36ea029c01b27121994351866103a63e940d6801f045a48b4491858d0d4a198c3108a6f00a60d6c02d805f006a04542e0405b8daa1b7484286cf26f209dc1278d4c80a729bc32f86650d46006c33081d31f4a06b400f922d0b1a0c0402886d5210a4de418c800080a3198c332805f006a0454462404f804a013c491402580060144029802480a3006c001805a800f000c00d800700a2016e6a8805b1b090146003800300a2014e10381f91ac501460038003004b325c02d8cb4800f19948b281b31a62014402680310cc2074c116803d0006006c491800700de013c35186a508961634330865f0cc619940298d5d19ba36ac67c82510c3e0f9402f8025010a1b7415f816300e21b3c10882770d6e041a029c6211b5e05d436b86e31a1a338a003c01b1afe32746678d7b000e05d2027ccad0c4232d201ec0030036198432f85a7196a36146dd8d6303f2188c49140038006449400d86610d4619940d8803c800701a403086610cca168465a8dbb1b8a014c0258d9314de01b40638a83009e) (q (ReplayFast.packedGroup 6 0x4407d919f005e24fc02882ff003a01642f0806c805f01442d6856505c60204695401980ce004402d801900621adc39487d50eb600bc31d87d30f4a01941ca82a5092d00660088d950031016e033805701fa1adc030405780221ca403387d500ab1d6c02b40238b5a1594011405380022c42003c0070003016c637800080131a9c004404b83e63dfa012c6b70bf2017a009c04b0025000601280008007012c00140478096024a017c04b0559003600d800c802b003c03d4013806203d2000c01300ba01e40178015008e012c02e80150002014c02a886700ce1adc04140558002017400a805302260154774802f00f202141f040558002017400a8053022600bc03c80750096015203ac86727220d04041806680a7017400a802f00f2011c7f8402580ea0094043401d80a60142001c0030039005e9a180168113036c00b4037806e005a043c003062102160018c528107000c58d407f800602a203ec003097901ee00187aa80f313fc00b4077a0ae005a03ac67b002d01ce33c801680e3000c511406f80062622035c003130d0196001898480c7000c4c64061800623c202fc0031321014600189968093000c51240458006263a01ec00312ad00ee0018a7e8073000c50a4033802e17f42d74027954e005a010c5fd002d005627d801680273b5400b400b908a005a004d341002d001e0228003802e01ec003800305aa017a001c00705aa001c00580af002e00ec005809d000e1794010803d00a2000c00a8aff0226004418682f10072137400981f30c0600245ad8c2f00663b72005c0170042005401d82f10072027426e800b004e0a445588009003e30aa013c017007a0144001801500762bfc18680490071002e003800b004d008600180151205001e00b803d0076001c186872f20fe034c1ef4007807a074a001c017000e008403d809d00761cbc00a830d05e200e426e800312d227f44eb82911cd219cc23b875b010618f41c68009003e158c4dc939713d1000e001803d001e074a010c0170076002c03d8007061a00e4028805f001e4c54010895d138602644e3405f802a01444e44015802a014461a4015800e005c01d86b5013a0bc401c84dd056a1d643d2849908ee1cbc4ed401380a2005400b8013013900ee00b807b002e457c00b905f0cf600ec01e8051000e012c089805480932d6c0668b6e8077005c024915f1fe2027201cc03d00cd00be8ae80168017005c04e84ff002e1a8434f85750d3a46f401d802f00a2044c01c86ef001e002a01dc773147a01aa01cc05100721bba017c0170d3e1a842ba802f167600ea017c017005e1a8404e913f108e281c3b784090a0a1fac99690b10006086201dc6c90e4a00ec39f400d801a00141a94001802e1a64000804d807a006c00280a88003000401ec0dd002d000600b801b00020d4c34c80048003006c0008ae30bf6033c008401ba622005a000c011002e012c7d1803d2452006c000402b8e5e005a002c01701f2005c8ae801705323d24026800d000a04246ce805f0cf20f841ef80bd00560d5c970903904864d7c06b405f8d3a017c03c8071256a02f421285a480bb402400b405b98da005a014c70b0051015e02582b48043008453040559dea01544418eea80ab00ec77740078092001c16a8007001e00340e9400780a200340038a6a809301ec00b4039801a22d48c6803f0d91002e0068aff116a00e436440078a66157407d853302f234ac02a8007016e03641b88375002e13d41868088800f03ec0038057002e34ac299807b1676012c02487210015012603d800d0a662cec0018d2b06d60c34070807503a601242f1809e80af001c001828b06e1015604e8016800f03ec695917d00aa0dc48a08bb1000e023c843400781f634ac001853302f245f402b806f013e02dc02d819b000e005c27a8d0480b703ec69580030a6605e48be805506ea0dc402b806f013e2bcc186801680af066c007906f20e90156299817903364504826846513ea2ec48a083ed050a000c695806f013e021c00b400b86ea016c06c82490015014603b8016806700cc0208922809f1adc4f940478a02049c82f40418b72015a01fc5c500ad00ee1f480568073172c02b400782a2001a017c69b000d00b60258cde8053012c163402380961442010c5770a3d00765848bd9170a337c5ee4017802e00e200dc1fb1f5d00660258059225e019a00bc017001e2c1a00bd34b002e02841a84017802e0d44143801d0ff61f3479a86c2802f0d44143801d0ff61f3479a8023002e120401080190a5a0c242f4401986a20a1c00e87fb0f9a006200bc351003a1fec3e68287002e160c1c680230722221c02b40198ea6006200bc6b90046008400b869d003600a41088287003a1fec3e68f35180a30c2014c0210d76006c01440178d76006c01080170053000c56f401780360844143801d0ff61f3479a8c310422006c01180210d762b7c24284e3002e1acc5c94017800e084400e87fb0f6e008c0108017003600a458b8b13081a2832014c21107720072011c351003a1fec3e682871e6a497c00d8287003a1fec91f83950f9a3cd44db401b80360d4400e87fb0ea6008c8978351050e00743fd87cd1e6a1acc5d5402386a200743fd87cd050e00843438023008e19140148f35073a3a249678be680530d4400e87fb0f9a0a1c79a80288037) (ReplayFast.packedGroup 4 0x1ec00080090c5e17ec00080790002002c019855e8003000403d8003000a006c007800d00260044031804500b20144003803c80270134001400180020036044800280030004027807b0022000c002801b00fe003c35b89ed0bbe000c006800521ce006c36c91cb00b2241c4b6820b0eca24fc09d80431b8d001e01280228003013c0038053001e004400180050036008435b80170032004c0008028800f013c03d8003000a006c03f800f003a000c00680110082001c00f8fc4800f0104001800d0036001c0ef804a800f000c00d896280070054001800700f5000600080348043000403e401d80020ef200cc00116c1005e0008c48802700045ca4007806e019a001c09b0002019c035806300320044001807300f601dc26e80070026007c01f80470092159c01690cd0a4200e43e580430fbe01a45f14013800201ac010806f010611dc24c80550f4d001e0018027000200640318067002201ac00f803f0025000e0318019003a001c0318011003200c400b803f0005007600e807914e1006600c8007004e011200cc00700321374005804480330064031401d800201ac00f800700ce00ec038803f008d006603280190ace017a00cc00100d600ac0378a91007e0042003c007003201ec00789ec80331adc00a8063000f001c00c806700ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33398 : (runProg 6 (evenMask 217) (s33398,get4 s33398 0) p33398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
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
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h82 h84 h87 h94 h99 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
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
  have u18 := (R u82 Z864 82)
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
  have good : Claims4 f s33398 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,(R Z4904 u84 84),Z980,Z980⟩,⟨(R u99 Z1848 99),Z5685,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2843,(R Z6780 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z247,Z4291,Z247,Z247⟩,⟨Z1223,(R (R Z5123 u84 84) u117 117),Z1223,Z1223⟩,⟨(R u121 Z2117 121),(R Z5868 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R Z6933 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z472,(R (R (R Z4747 u12 12) u76 76) u117 117),Z472,Z472⟩,⟨Z1407,Z5338,Z1407,Z1407⟩,⟨(R Z2292 u76 76),Z6172,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3425,(R Z7158 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z705,(R (R (R Z4825 u12 12) u76 76) u127 127),Z705,Z705⟩,⟨(R u65 Z1695 65),Z5513,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),(R Z6516 u104 104),(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3641,Z7606,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4020 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,Z4983,Z1049,Z1049⟩,⟨(R Z1921 u117 117),(R Z5716 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2897,Z6828,Z2897,Z2897⟩⟩,⟨⟨Z297,Z4448,Z297,Z297⟩,⟨(R u121 Z1276 121),(R Z5151 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,Z5990,Z2164,Z2164⟩,⟨(R u126 Z3198 126),(R Z6987 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5395,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2345,Z6248,Z2345,Z2345⟩,⟨Z3501,Z7226,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4843 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,(R Z5576 u127 127),Z1741,Z1741⟩,⟨(R u99 Z2658 99),Z6592,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3710,(R Z7687 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4115,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1108 82),Z5034,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1971 u104 104),Z5765,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2950 121),(R Z6874 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z334,Z4583,Z334,Z334⟩,⟨Z1347,(R (R Z5187 u84 84) u117 117),Z1347,Z1347⟩,⟨Z2219,Z6038,Z2219,Z2219⟩,⟨Z3318,Z7055,Z3318,Z3318⟩⟩,⟨⟨Z620,(R (R Z4784 u12 12) u76 76),Z620,Z620⟩,⟨Z1560,Z5428,Z1560,Z1560⟩,⟨(R Z2423 u48 48),(R Z6328 u80 80),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3533,Z7326,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4860 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,Z5615,Z1761,Z1761⟩,⟨Z2680,(R Z6694 u116 116),Z2680,Z2680⟩,⟨Z3750,(R Z7768 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4200,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1149 7),(R Z5077 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5815 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6897,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4727 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,Z5255,Z1386,Z1386⟩,⟨Z2245,Z6092,Z2245,Z2245⟩,⟨Z3372,Z7104,Z3372,Z3372⟩⟩,⟨⟨Z651,(R (R Z4805 u12 12) u76 76),Z651,Z651⟩,⟨Z1614,(R Z5472 u127 127),Z1614,Z1614⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6440,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3585,(R (R Z7466 u80 80) u116 116),Z3585,Z3585⟩⟩,⟨⟨Z938,(R (R Z4880 u12 12) u76 76),Z938,Z938⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5645,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u126 Z2813 126),Z6732,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3805,(R (R Z7844 u104 104) u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z990,Z4935,Z990,Z990⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨Z2857,Z6807,Z2857,Z2857⟩⟩,⟨⟨Z269,Z4307,Z269,Z269⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5127 u84 84),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u121 Z2125 121),(R Z5872 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3088 64),(R Z6940 u80 80),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z484,(R (R (R Z4751 u12 12) u76 76) u84 84),Z484,Z484⟩,⟨Z1421,Z5347,Z1421,Z1421⟩,⟨(R (R Z2318 u46 46) u61 61),Z6192,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R (R Z7165 u104 104) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4829 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5518,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u82 Z2605 82),Z6534,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3663,(R Z7621 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u117 117),(R Z4990 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1925,(R Z5731 u127 127),Z1925,Z1925⟩,⟨(R (R Z2926 u116 116) u128 128),Z6840,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4468 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1282,(R Z5163 u84 84),Z1282,Z1282⟩,⟨Z2180,Z6000,Z2180,Z2180⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6995,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z532,(R (R Z4769 u12 12) u76 76),Z532,Z532⟩,⟨Z1485,(R (R Z5414 u117 117) u127 127),Z1485,Z1485⟩,⟨(R u126 Z2380 126),Z6272,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3509,(R Z7278 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4847 u12 12) u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1749,(R Z5581 u117 117),Z1749,Z1749⟩,⟨Z2668,Z6608,Z2668,Z2668⟩,⟨Z3716,(R Z7710 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4124 u84 84),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1118,(R (R Z5053 u117 117) u127 127),Z1118,Z1118⟩,⟨Z1975,(R Z5778 u127 127),Z1975,Z1975⟩,⟨(R u121 Z2954 121),(R Z6883 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4643,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1368,(R (R Z5191 u84 84) u127 127),Z1368,Z1368⟩,⟨(R u99 Z2223 99),Z6050,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3322,Z7062,Z3322,Z3322⟩⟩,⟨⟨Z626,(R (R Z4793 u12 12) u76 76),Z626,Z626⟩,⟨Z1580,Z5432,Z1580,Z1580⟩,⟨(R u112 Z2429 112),(R (R Z6344 u80 80) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3547,Z7373,Z3547,Z3547⟩⟩,⟨⟨(R u82 Z907 82),(R (R Z4865 u12 12) u76 76),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u99 Z1793 99),Z5623,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2684,Z6713,Z2684,Z2684⟩,⟨Z3763,(R Z7792 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4231,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1193,(R Z5089 u84 84),Z1193,Z1193⟩,⟨Z2042,(R Z5836 u127 127),Z2042,Z2042⟩,⟨(R u57 Z3019 57),Z6901,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R Z5276 u127 127),Z1390,Z1390⟩,⟨(R (R Z2267 u12 12) u48 48),Z6108,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3380,Z7128,Z3380,Z3380⟩⟩,⟨⟨Z657,(R (R Z4810 u12 12) u76 76),Z657,Z657⟩,⟨(R u64 Z1626 64),Z5485,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2518 57),Z6450,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,(R Z7576 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z943,(R (R Z4891 u12 12) u76 76),Z943,Z943⟩,⟨Z1830,(R (R Z5649 u117 117) u127 127),Z1830,Z1830⟩,⟨(R Z2821 u117 117),Z6738,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3823,(R Z7851 u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3992 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z4955,Z1023,Z1023⟩,⟨Z1893,(R Z5701 u127 127),Z1893,Z1893⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6812,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z287,Z4363,Z287,Z287⟩,⟨(R u57 Z1239 57),(R Z5135 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z5964,Z2136,Z2136⟩,⟨Z3107,Z6960,Z3107,Z3107⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5362 u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2325,Z6212,Z2325,Z2325⟩,⟨Z3456,(R Z7173 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,(R Z5531 u127 127),Z1724,Z1724⟩,⟨(R Z2634 u35 35),Z6560,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3689,(R Z7632 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4048 u12 12) u76 76) u127 127),Z35,Z35⟩,⟨(R (R Z1097 u18 18) u30 30),Z5012,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5747 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R Z6851 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4531,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1312 u18 18) u58 58),(R (R Z5171 u84 84) u127 127),(R (R Z1312 u18 18) u58 58),(R (R Z1312 u18 18) u58 58)⟩,⟨Z2187,Z6016,Z2187,Z2187⟩,⟨Z3231,(R Z7011 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4774 u12 12) u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1496 u94 94),Z5418,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6292,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3519,(R Z7295 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4851 u12 12) u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1753,Z5596,Z1753,Z1753⟩,⟨Z2672,(R Z6656 u104 104),Z2672,Z2672⟩,⟨Z3729,Z7742,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4167 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1135 7),(R Z5060 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R Z5787 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z6888,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4691 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1374,(R Z5221 u127 127),Z1374,Z1374⟩,⟨Z2228,Z6060,Z2228,Z2228⟩,⟨Z3328,(R Z7072 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z635,(R (R Z4797 u12 12) u76 76),Z635,Z635⟩,⟨(R Z1600 u87 87),(R Z5439 u117 117),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2438,Z6406,Z2438,Z2438⟩,⟨Z3563,(R Z7413 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R (R u82 Z911 82) u84 84),(R (R Z4870 u12 12) u76 76),(R (R u82 Z911 82) u84 84),(R (R u82 Z911 82) u84 84)⟩,⟨(R u99 Z1799 99),(R Z5628 u117 117),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2691,Z6718,Z2691,Z2691⟩,⟨Z3780,(R (R Z7810 u104 104) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4243,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1198,(R Z5110 u84 84),Z1198,Z1198⟩,⟨(R Z2055 u48 48),(R Z5856 u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3030 57),(R Z6912 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4738 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,Z5290,Z1394,Z1394⟩,⟨Z2271,Z6130,Z2271,Z2271⟩,⟨Z3386,Z7133,Z3386,Z3386⟩⟩,⟨⟨Z685,(R (R Z4814 u12 12) u76 76),Z685,Z685⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5498 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6476 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,Z7589,Z3610,Z3610⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z4896 u12 12) u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1834,Z5655,Z1834,Z1834⟩,⟨Z2828,(R Z6746 u116 116),Z2828,Z2828⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4008 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1041,Z4971,Z1041,Z1041⟩,⟨Z1898,(R Z5706 u127 127),Z1898,Z1898⟩,⟨Z2885,Z6817,Z2885,Z2885⟩⟩,⟨⟨Z293,(R Z4408 u117 117),Z293,Z293⟩,⟨(R u121 Z1268 121),(R Z5140 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5980,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6968,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5380,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2336,(R Z6228 u116 116),Z2336,Z2336⟩,⟨Z3472,Z7215,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4838 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,Z5563,Z1735,Z1735⟩,⟨Z2652,Z6572,Z2652,Z2652⟩,⟨Z3694,(R Z7665 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4072,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z5021,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z1959,(R Z5752 u127 127),Z1959,Z1959⟩,⟨(R u57 Z2946 57),Z6859,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4547,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u82 Z1322 82),(R (R Z5182 u84 84) u127 127),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R Z2210 u35 35),Z6028,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7032 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z599,(R (R Z4779 u12 12) u76 76),Z599,Z599⟩,⟨Z1554,Z5423,Z1554,Z1554⟩,⟨(R u126 Z2394 126),(R Z6310 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3525,(R Z7303 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4856 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z5606,Z1757,Z1757⟩,⟨Z2676,Z6672,Z2676,Z2676⟩,⟨Z3737,(R Z7757 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,(R Z4183 u84 84),Z141,Z141⟩,⟨(R u7 Z1143 7),(R (R Z5069 u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z5794,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6892,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4719 u117 117) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,(R Z5234 u127 127),Z1379,Z1379⟩,⟨(R u99 Z2235 99),Z6078,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3353,(R Z7079 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z646,(R (R Z4801 u12 12) u76 76),Z646,Z646⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5453 u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6416,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3569,(R (R Z7442 u80 80) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u82 Z915 82),(R (R Z4874 u12 12) u76 76),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u99 Z1808 99),Z5638,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6725,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3789,(R Z7833 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4251 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1205,(R Z5115 u84 84),Z1205,Z1205⟩,⟨(R u57 Z2089 57),(R Z5864 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z6922,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R (R Z4742 u12 12) u76 76),Z436,Z436⟩,⟨Z1399,(R Z5312 u127 127),Z1399,Z1399⟩,⟨(R u112 Z2279 112),(R Z6150 u104 104),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3415,Z7146,Z3415,Z3415⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4821 u12 12) u76 76),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5508 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2563,Z6500,Z2563,Z2563⟩,⟨Z3632,Z7594,Z3632,Z3632⟩⟩,⟨⟨Z976,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),Z976,Z976⟩,⟨Z1838,Z5663,Z1838,Z1838⟩,⟨Z2836,(R Z6764 u80 80),Z2836,Z2836⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z987,(R Z4919 u84 84),Z987,Z987⟩,⟨(R u99 Z1853 99),(R Z5686 u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2848,(R Z6782 u80 80),Z2848,Z2848⟩⟩,⟨⟨Z264,(R Z4299 u117 117),Z264,Z264⟩,⟨Z1224,(R Z5124 u84 84),Z1224,Z1224⟩,⟨(R u121 Z2119 121),(R Z5869 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),(R Z6934 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z473,(R (R Z4748 u12 12) u76 76),Z473,Z473⟩,⟨Z1409,(R Z5339 u127 127),Z1409,Z1409⟩,⟨Z2295,(R Z6176 u80 80),Z2295,Z2295⟩,⟨Z3427,Z7160,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4826 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5515,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),Z6524,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,⟨Z3653,(R Z7607 u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4028 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1054,Z4986,Z1054,Z1054⟩,⟨(R Z1922 u117 117),Z5723,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u64 Z2898 64),Z6829,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z298,(R Z4455 u117 117),Z298,Z298⟩,⟨(R u121 Z1277 121),(R Z5155 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,Z5992,Z2166,Z2166⟩,⟨(R u126 Z3204 126),(R Z6990 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4765 u12 12) u76 76) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5396 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2346,Z6252,Z2346,Z2346⟩,⟨Z3503,Z7266,Z3503,Z3503⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4844 u12 12) u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1743,(R Z5577 u117 117),Z1743,Z1743⟩,⟨(R u99 Z2659 99),(R Z6594 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3712,Z7688,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4120 u127 127),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1109 82),(R Z5035 u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1972 u104 104),Z5766,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2951 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4615,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1349,(R (R Z5188 u84 84) u117 117),Z1349,Z1349⟩,⟨(R u99 Z2220 99),Z6040,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3319,Z7056,Z3319,Z3319⟩⟩,⟨⟨Z621,(R (R Z4786 u12 12) u76 76),Z621,Z621⟩,⟨Z1566,Z5429,Z1566,Z1566⟩,⟨(R Z2425 u48 48),(R (R Z6332 u80 80) u104 104),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3534,(R Z7327 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u82 Z895 82),(R (R Z4862 u12 12) u76 76),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1762,(R Z5616 u127 127),Z1762,Z1762⟩,⟨Z2681,Z6708,Z2681,Z2681⟩,⟨Z3754,(R Z7771 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4204,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1182,(R Z5086 u84 84),Z1182,Z1182⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5816 u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6898,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4728 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,Z5256,Z1387,Z1387⟩,⟨Z2250,(R Z6094 u116 116),Z2250,Z2250⟩,⟨Z3373,(R Z7105 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z652,(R (R Z4807 u12 12) u76 76),Z652,Z652⟩,⟨(R u64 Z1615 64),Z5473,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2507,(R Z6442 u116 116),Z2507,Z2507⟩,⟨Z3589,(R (R Z7477 u80 80) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z940,(R (R Z4881 u12 12) u76 76),Z940,Z940⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5646 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u126 Z2815 126),(R Z6733 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3806,(R (R Z7846 u104 104) u116 116),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3975 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z992 u18 18),(R Z4936 u127 127),(R Z992 u18 18),(R Z992 u18 18)⟩,⟨Z1879,(R Z5697 u127 127),Z1879,Z1879⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6808,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z270,(R Z4311 u127 127),Z270,Z270⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5128 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 Z2126 121),Z5954,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3089 64),(R Z6942 u80 80),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z485,(R (R (R Z4752 u12 12) u76 76) u84 84),Z485,Z485⟩,⟨Z1424,Z5350,Z1424,Z1424⟩,⟨(R (R Z2319 u46 46) u61 61),Z6194,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,Z7169,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4830 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5519,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u116 116),Z6536,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3671,(R Z7623 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4040 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5000,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1928,Z5740,Z1928,Z1928⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6843 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4477,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1288,(R (R Z5164 u84 84) u127 127),Z1288,Z1288⟩,⟨Z2183,Z6008,Z2183,Z2183⟩,⟨(R u64 Z3219 64),Z6998,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z535,(R (R Z4771 u12 12) u76 76),Z535,Z535⟩,⟨Z1487,Z5415,Z1487,Z1487⟩,⟨(R u126 Z2382 126),(R Z6276 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3512,(R (R Z7285 u104 104) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R (R Z4848 u12 12) u76 76) u127 127),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1750,(R (R Z5583 u117 117) u127 127),Z1750,Z1750⟩,⟨Z2669,(R Z6610 u104 104),Z2669,Z2669⟩,⟨Z3719,(R (R Z7725 u104 104) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4131 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1121 82),Z5054,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z1976 u104 104),(R Z5784 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2955 121),Z6884,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4679 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,(R (R Z5192 u84 84) u127 127),Z1369,Z1369⟩,⟨(R u99 Z2224 99),Z6052,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3323,Z7064,Z3323,Z3323⟩⟩,⟨⟨Z628,(R (R Z4794 u12 12) u76 76),Z628,Z628⟩,⟨Z1582,Z5433,Z1582,Z1582⟩,⟨(R u112 Z2431 112),(R Z6348 u80 80),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3548,(R Z7375 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u82 Z908 82),(R (R Z4866 u12 12) u76 76),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u99 Z1794 99),(R Z5624 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2685,Z6714,Z2685,Z2685⟩,⟨Z3775,(R Z7803 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4232,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1194,(R Z5091 u84 84),Z1194,Z1194⟩,⟨(R Z2052 u48 48),(R Z5837 u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3020 57),Z6904,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4734 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,Z5283,Z1391,Z1391⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z6112 u80 80),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3382,Z7129,Z3382,Z3382⟩⟩,⟨⟨Z663,(R (R Z4811 u12 12) u76 76),Z663,Z663⟩,⟨Z1637,Z5486,Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z6452,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,Z7578,Z3595,Z3595⟩⟩,⟨⟨Z958,(R (R Z4892 u12 12) u76 76),Z958,Z958⟩,⟨Z1831,Z5650,Z1831,Z1831⟩,⟨Z2825,Z6740,Z2825,Z2825⟩,⟨Z3824,(R Z7852 u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3996 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,(R Z4965 u127 127),Z1025,Z1025⟩,⟨Z1894,(R Z5703 u117 117),Z1894,Z1894⟩,⟨Z2878,(R Z6813 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z288,Z4372,Z288,Z288⟩,⟨(R u57 Z1242 57),(R Z5136 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2138,Z5968,Z2138,Z2138⟩,⟨(R (R Z3118 u116 116) u128 128),Z6961,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1442 u84 84),Z5364,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2330,(R Z6216 u104 104),Z2330,Z2330⟩,⟨Z3469,Z7175,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4835 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R Z5541 u127 127),Z1726,Z1726⟩,⟨Z2635,(R Z6562 u116 116),Z2635,Z2635⟩,⟨Z3690,Z7634,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4056,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z5013,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5749 u117 117) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z6854 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4539 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),(R Z5178 u84 84),(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2188,Z6020,Z2188,Z2188⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7014 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4775 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1497 u94 94),Z5419,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6300 u80 80),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3521,(R Z7297 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4853 u12 12) u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1754,(R Z5597 u127 127),Z1754,Z1754⟩,⟨Z2673,Z6660,Z2673,Z2673⟩,⟨Z3732,(R Z7743 u104 104),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4177 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5061 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R Z5788 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6889,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4711 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,Z5222,Z1375,Z1375⟩,⟨(R u99 Z2230 99),Z6062,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3339,(R Z7073 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z637,(R (R (R Z4798 u12 12) u76 76) u127 127),Z637,Z637⟩,⟨(R (R Z1601 u87 87) u127 127),Z5441,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2440,Z6408,Z2440,Z2440⟩,⟨Z3564,(R Z7415 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R (R u82 Z912 82) u84 84),(R (R Z4871 u12 12) u76 76),(R (R u82 Z912 82) u84 84),(R (R u82 Z912 82) u84 84)⟩,⟨(R u99 Z1802 99),Z5629,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2735,Z6719,Z2735,Z2735⟩,⟨Z3782,(R Z7813 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4244,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1200,(R Z5112 u84 84),Z1200,Z1200⟩,⟨(R Z2056 u48 48),Z5860,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3031 57),(R Z6915 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4739 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1395,(R Z5307 u117 117),Z1395,Z1395⟩,⟨(R u112 Z2273 112),Z6132,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3388,Z7134,Z3388,Z3388⟩⟩,⟨⟨Z687,(R (R Z4816 u12 12) u76 76),Z687,Z687⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5502 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2548 121),Z6484,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,Z7591,Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1835,(R Z5659 u117 117),Z1835,Z1835⟩,⟨Z2830,Z6751,Z2830,Z2830⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4011 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R Z4975 u117 117),Z1044,Z1044⟩,⟨Z1899,(R Z5707 u127 127),Z1899,Z1899⟩,⟨(R u64 Z2886 64),Z6818,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z294,Z4415,Z294,Z294⟩,⟨(R u121 Z1270 121),(R Z5142 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2160 u58 58),Z5984,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6969 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,(R (R (R Z4760 u12 12) u76 76) u84 84),Z493,Z493⟩,⟨Z1447,(R Z5381 u127 127),Z1447,Z1447⟩,⟨Z2339,Z6232,Z2339,Z2339⟩,⟨Z3475,Z7217,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4839 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1738,Z5564,Z1738,Z1738⟩,⟨(R u99 Z2655 99),Z6580,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3696,(R (R Z7680 u104 104) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4080,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1103 82),Z5027,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1960,Z5753,Z1960,Z1960⟩,⟨(R u57 Z2947 57),(R Z6861 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4551 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u82 Z1328 82),(R Z5184 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R Z2213 u35 35),Z6030,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7034 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z609,(R (R Z4781 u12 12) u76 76),Z609,Z609⟩,⟨Z1555,Z5425,Z1555,Z1555⟩,⟨Z2401,(R Z6312 u80 80),Z2401,Z2401⟩,⟨Z3527,(R (R Z7305 u80 80) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4857 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,(R Z5607 u127 127),Z1758,Z1758⟩,⟨Z2677,(R (R Z6682 u104 104) u116 116),Z2677,Z2677⟩,⟨Z3738,(R (R Z7761 u104 104) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4184 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5071 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5795 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4720 u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,Z5242,Z1381,Z1381⟩,⟨Z2238,Z6080,Z2238,Z2238⟩,⟨Z3355,(R (R Z7080 u80 80) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z647,(R (R Z4802 u12 12) u76 76),Z647,Z647⟩,⟨Z1606,Z5461,Z1606,Z1606⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6428,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3570,(R Z7444 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R (R u82 Z916 82) u84 84),(R (R (R Z4875 u12 12) u76 76) u127 127),(R (R u82 Z916 82) u84 84),(R (R u82 Z916 82) u84 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5642 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6726 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3792,(R (R Z7835 u104 104) u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4252 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1206,(R Z5119 u84 84),Z1206,Z1206⟩,⟨(R u57 Z2095 57),(R (R Z5865 u117 117) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z6923,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z440,(R (R Z4743 u12 12) u76 76),Z440,Z440⟩,⟨Z1401,Z5314,Z1401,Z1401⟩,⟨(R u112 Z2280 112),(R Z6162 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3417,(R Z7147 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z4822 u12 12) u76 76) u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5509,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6502,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3633,(R Z7595 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z977,(R (R Z4901 u12 12) u76 76),Z977,Z977⟩,⟨(R Z1839 u35 35),Z5670,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2837,Z6766,Z2837,Z2837⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z988,(R (R Z4920 u84 84) u127 127),Z988,Z988⟩,⟨Z1859,Z5693,Z1859,Z1859⟩,⟨Z2849,(R (R Z6791 u80 80) u116 116),Z2849,Z2849⟩⟩,⟨⟨Z267,(R Z4300 u117 117),Z267,Z267⟩,⟨Z1228,(R Z5125 u84 84),Z1228,Z1228⟩,⟨(R u121 Z2121 121),(R (R Z5870 u117 117) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3069 u127 127),(R Z6936 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z476,(R (R Z4749 u12 12) u76 76),Z476,Z476⟩,⟨Z1412,Z5341,Z1412,Z1412⟩,⟨Z2310,Z6184,Z2310,Z2310⟩,⟨Z3428,(R Z7161 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4827 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5516,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u82 Z2593 82),(R Z6526 u116 116),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3656,Z7608,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4031 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z4987 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1923 u117 117),(R Z5724 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2908,(R Z6837 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z306 7),(R Z4456 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1279 121),(R (R Z5156 u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,Z5996,Z2171,Z2171⟩,⟨(R u126 Z3205 126),Z6992,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z519,(R (R (R Z4766 u12 12) u76 76) u84 84),Z519,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5407 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2347,Z6256,Z2347,Z2347⟩,⟨Z3505,(R Z7267 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4845 u12 12) u76 76) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1744,Z5578,Z1744,Z1744⟩,⟨(R Z2661 u116 116),(R Z6596 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3713,(R Z7695 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4121 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1114 82),(R Z5046 u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1973 u104 104),(R Z5767 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2952 121),(R Z6879 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4636 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1358,Z1358⟩,⟨Z2221,(R Z6042 u80 80),Z2221,Z2221⟩,⟨Z3320,Z7058,Z3320,Z3320⟩⟩,⟨⟨Z623,(R (R Z4787 u12 12) u76 76),Z623,Z623⟩,⟨Z1574,(R Z5430 u127 127),Z1574,Z1574⟩,⟨(R Z2426 u48 48),(R Z6340 u80 80),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3545,Z7353,Z3545,Z3545⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z4863 u12 12) u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1763,Z5617,Z1763,Z1763⟩,⟨Z2682,(R Z6710 u116 116),Z2682,Z2682⟩,⟨Z3756,(R Z7774 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4211,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1184,(R (R Z5087 u84 84) u127 127),Z1184,Z1184⟩,⟨(R u71 Z2023 71),(R (R Z5834 u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6899 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4731 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,Z5265,Z1388,Z1388⟩,⟨Z2256,Z6098,Z2256,Z2256⟩,⟨Z3375,(R Z7116 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z653,(R (R Z4808 u12 12) u76 76),Z653,Z653⟩,⟨(R u64 Z1616 64),(R Z5480 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 Z2509 57),(R Z6444 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R (R Z7488 u80 80) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z941,(R (R (R Z4882 u12 12) u76 76) u127 127),Z941,Z941⟩,⟨Z1818,(R Z5647 u117 117),Z1818,Z1818⟩,⟨(R u126 Z2816 126),Z6735,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3808,(R (R Z7848 u104 104) u116 116),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3976 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z994 u18 18),Z4941,(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z1885,Z5699,Z1885,Z1885⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6809,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z271,(R Z4312 u127 127),Z271,Z271⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5132 u84 84),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u121 Z2128 121),Z5956,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3091,(R (R Z6944 u80 80) u116 116),Z3091,Z3091⟩⟩,⟨⟨Z486,(R (R (R Z4753 u12 12) u76 76) u84 84),Z486,Z486⟩,⟨Z1427,(R Z5351 u127 127),Z1427,Z1427⟩,⟨(R (R Z2320 u46 46) u61 61),Z6196,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,(R Z7170 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4832 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5520 u127 127),Z1712,Z1712⟩,⟨Z2613,Z6548,Z2613,Z2613⟩,⟨Z3677,(R (R Z7625 u104 104) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4044 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5008 u117 117),Z1076,Z1076⟩,⟨Z1931,Z5741,Z1931,Z1931⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6846 u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4503,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R Z5168 u84 84) u117 117),(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z1310 u18 18) u30 30) u58 58)⟩,⟨Z2185,(R Z6010 u104 104),Z2185,Z2185⟩,⟨(R u64 Z3220 64),(R Z6999 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z538,(R (R Z4772 u12 12) u76 76),Z538,Z538⟩,⟨Z1490,(R Z5416 u127 127),Z1490,Z1490⟩,⟨(R u126 Z2384 126),Z6284,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3515,(R Z7292 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z811,(R (R Z4849 u12 12) u76 76),Z811,Z811⟩,⟨Z1751,Z5584,Z1751,Z1751⟩,⟨Z2670,Z6614,Z2670,Z2670⟩,⟨Z3726,(R Z7732 u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4140 u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1126 u94 94),(R Z5056 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,(R (R Z5785 u117 117) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z6885,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4683,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,Z5206,Z1372,Z1372⟩,⟨Z2225,Z6056,Z2225,Z2225⟩,⟨Z3324,(R Z7069 u80 80),Z3324,Z3324⟩⟩,⟨⟨Z631,(R (R (R Z4795 u12 12) u76 76) u117 117),Z631,Z631⟩,⟨Z1585,Z5435,Z1585,Z1585⟩,⟨(R u112 Z2432 112),Z6402,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3550,(R Z7393 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u82 Z909 82),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u99 Z1796 99),Z5626,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2686,Z6715,Z2686,Z2686⟩,⟨Z3776,(R Z7806 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4239 u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1195,(R (R Z5101 u84 84) u127 127),Z1195,Z1195⟩,⟨Z2053,Z5854,Z2053,Z2053⟩,⟨(R u57 Z3021 57),Z6909,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4736 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R Z5288 u117 117),Z1392,Z1392⟩,⟨(R u112 Z2269 112),Z6120,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3384,Z7131,Z3384,Z3384⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4812 u12 12) u76 76) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5487 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z6460,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z7586 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z4893 u12 12) u76 76) u127 127),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1832,(R Z5651 u127 127),Z1832,Z1832⟩,⟨Z2826,(R Z6743 u104 104),Z2826,Z2826⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3997 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z4966,Z1032,Z1032⟩,⟨Z1895,(R (R Z5704 u117 117) u127 127),Z1895,Z1895⟩,⟨(R u64 Z2883 64),Z6814,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z289,Z4380,Z289,Z289⟩,⟨(R u57 Z1248 57),(R (R Z5137 u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z5972 u80 80),Z2151,Z2151⟩,⟨(R (R Z3119 u116 116) u128 128),Z6963,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5371,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2332,Z6224,Z2332,Z2332⟩,⟨Z3470,(R Z7189 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4836 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5550 u127 127),Z1729,Z1729⟩,⟨(R Z2637 u35 35),(R Z6564 u116 116),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3691,(R Z7647 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4060,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5019,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1956,Z5750,Z1956,Z1956⟩,⟨(R u57 Z2941 57),Z6857,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4540 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1314 u18 18) u30 30) u58 58),(R Z5180 u84 84),(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R (R Z1314 u18 18) u30 30) u58 58)⟩,⟨Z2189,(R Z6022 u116 116),Z2189,Z2189⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7024,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4776 u12 12) u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R Z1498 u94 94),Z5420,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2391 126),(R Z6304 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,(R Z7298 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z4854 u12 12) u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1755,Z5599,Z1755,Z1755⟩,⟨Z2674,Z6664,Z2674,Z2674⟩,⟨Z3733,(R Z7746 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4179 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5065 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z5790,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6890,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4715 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,Z5227,Z1376,Z1376⟩,⟨(R u99 Z2232 99),Z6068,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3351,(R Z7076 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z638,(R (R Z4799 u12 12) u76 76),Z638,Z638⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5442 u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2453 u127 127),Z6410,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3566,(R (R Z7418 u80 80) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z4872 u12 12) u76 76) u117 117),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u99 Z1803 99),Z5630,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6720,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3783,(R Z7815 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4247,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1201,(R Z5113 u84 84),Z1201,Z1201⟩,⟨Z2083,(R Z5861 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z6919,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4740 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1396,(R Z5308 u117 117),Z1396,Z1396⟩,⟨(R u112 Z2274 112),Z6136,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3390,(R Z7135 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z696,(R (R Z4817 u12 12) u76 76),Z696,Z696⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5505 u117 117) u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2556 u117 117),(R Z6488 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,(R Z7592 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R (R Z4898 u12 12) u76 76) u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1836,Z5661,Z1836,Z1836⟩,⟨Z2833,(R Z6759 u104 104),Z2833,Z2833⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4012 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,Z4977,Z1046,Z1046⟩,⟨Z1919,Z5708,Z1919,Z1919⟩,⟨(R u64 Z2887 64),(R Z6824 u104 104),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z295,Z4416,Z295,Z295⟩,⟨(R u121 Z1271 121),(R Z5146 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5986,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6976,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,(R Z5389 u127 127),Z1461,Z1461⟩,⟨Z2342,(R Z6236 u80 80),Z2342,Z2342⟩,⟨Z3498,Z7221,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4840 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1739,(R Z5565 u127 127),Z1739,Z1739⟩,⟨(R u99 Z2656 99),(R Z6584 u104 104),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3707,(R Z7683 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R Z5028 u127 127),Z1105,Z1105⟩,⟨Z1968,Z5759,Z1968,Z1968⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6869 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4552 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1337 u94 94),(R Z5185 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2216,Z6032,Z2216,Z2216⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7036 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z615,(R (R Z4782 u12 12) u76 76),Z615,Z615⟩,⟨Z1557,Z5426,Z1557,Z1557⟩,⟨Z2413,(R Z6316 u80 80),Z2413,Z2413⟩,⟨Z3530,Z7322,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,Z5608,Z1759,Z1759⟩,⟨Z2678,(R Z6686 u104 104),Z2678,Z2678⟩,⟨Z3739,(R Z7762 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4187 u84 84) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1146 7),(R (R Z5072 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z5811 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),Z6895,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4723,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1384,Z5245,Z1384,Z1384⟩,⟨Z2242,(R Z6082 u104 104),Z2242,Z2242⟩,⟨Z3357,Z7096,Z3357,Z3357⟩⟩,⟨⟨Z649,(R (R Z4803 u12 12) u76 76),Z649,Z649⟩,⟨Z1611,Z5462,Z1611,Z1611⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R Z6430 u104 104),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3574,(R (R Z7451 u80 80) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z917,(R (R Z4877 u12 12) u76 76),Z917,Z917⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5643 u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u126 Z2809 126),Z6728,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3799,(R Z7840 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4272,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1207,(R Z5121 u84 84),Z1207,Z1207⟩,⟨(R u121 Z2112 121),Z5866,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z6926,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z459,(R (R Z4745 u12 12) u76 76),Z459,Z459⟩,⟨Z1403,Z5316,Z1403,Z1403⟩,⟨Z2282,(R Z6164 u116 116),Z2282,Z2282⟩,⟨Z3422,Z7148,Z3422,Z3422⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4823 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),Z5511,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z6512,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,⟨Z3635,Z7596,Z3635,Z3635⟩⟩,⟨⟨Z978,(R (R (R Z4902 u12 12) u76 76) u127 127),Z978,Z978⟩,⟨(R Z1842 u35 35),(R Z5671 u127 127),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2839,(R Z6774 u104 104),Z2839,Z2839⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,Z4924,Z989,Z989⟩,⟨(R (R Z1870 u104 104) u116 116),Z5695,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2850,Z6806,Z2850,Z2850⟩⟩,⟨⟨Z268,Z4303,Z268,Z268⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5126 u84 84) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 Z2123 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,(R Z6937 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z483,(R (R (R Z4750 u12 12) u76 76) u127 127),Z483,Z483⟩,⟨(R Z1415 u12 12),Z5344,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6188,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,(R Z7164 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4828 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5517 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u82 Z2596 82),Z6532,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3661,(R Z7610 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4035 u12 12) u76 76) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1073 u87 87) u117 117),Z4989,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1924,Z5730,Z1924,Z1924⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6839,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z4464,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1280 121),(R Z5162 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z5998,Z2177,Z2177⟩,⟨(R u126 Z3207 126),Z6993,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z531,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z531,Z531⟩,⟨Z1484,(R Z5413 u117 117),Z1484,Z1484⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6260,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3506,(R Z7270 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z4846 u12 12) u76 76),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1746,(R Z5580 u127 127),Z1746,Z1746⟩,⟨Z2667,Z6600,Z2667,Z2667⟩,⟨Z3715,Z7708,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4123 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1115 82),(R Z5052 u117 117),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1974 u104 104),Z5777,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2953 121),(R Z6881 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4639,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1363,(R Z5190 u84 84),Z1363,Z1363⟩,⟨Z2222,(R Z6044 u80 80),Z2222,Z2222⟩,⟨Z3321,Z7059,Z3321,Z3321⟩⟩,⟨⟨Z625,(R (R Z4789 u12 12) u76 76),Z625,Z625⟩,⟨Z1578,Z5431,Z1578,Z1578⟩,⟨(R u112 Z2428 112),(R (R Z6342 u80 80) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3546,(R Z7360 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u82 Z899 82),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1764,(R Z5621 u117 117),Z1764,Z1764⟩,⟨Z2683,(R Z6712 u116 116),Z2683,Z2683⟩,⟨Z3757,(R (R Z7789 u104 104) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4224,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1187,(R Z5088 u84 84),Z1187,Z1187⟩,⟨Z2036,Z5835,Z2036,Z2036⟩,⟨Z3018,Z6900,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4732 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,Z5266,Z1389,Z1389⟩,⟨(R (R Z2264 u12 12) u48 48),Z6100,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3376,(R Z7126 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z654,(R (R (R Z4809 u12 12) u76 76) u117 117),Z654,Z654⟩,⟨Z1623,(R Z5484 u117 117),Z1623,Z1623⟩,⟨(R u57 Z2512 57),Z6448,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,Z7568,Z3593,Z3593⟩⟩,⟨⟨Z942,(R (R (R Z4890 u12 12) u76 76) u117 117),Z942,Z942⟩,⟨Z1829,(R Z5648 u117 117),Z1829,Z1829⟩,⟨(R u126 Z2818 126),Z6737,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3809,(R Z7849 u116 116),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z995,(R Z4951 u127 127),Z995,Z995⟩,⟨Z1888,Z5700,Z1888,Z1888⟩,⟨(R (R Z2876 u87 87) u127 127),Z6810,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z284,(R Z4356 u117 117),Z284,Z284⟩,⟨Z1235,(R Z5133 u84 84),Z1235,Z1235⟩,⟨Z2131,Z5960,Z2131,Z2131⟩,⟨(R Z3095 u58 58),Z6959,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4754 u12 12) u76 76) u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1433,Z5361,Z1433,Z1433⟩,⟨(R Z2321 u61 61),Z6200,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,(R Z7172 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4833 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z5530,Z1723,Z1723⟩,⟨Z2620,Z6556,Z2620,Z2620⟩,⟨Z3679,(R Z7630 u116 116),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1079,Z5010,Z1079,Z1079⟩,⟨Z1937,Z5744,Z1937,Z1937⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6848,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4524,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5170 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2186,(R Z6012 u104 104),Z2186,Z2186⟩,⟨(R u64 Z3221 64),(R Z7007 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4773 u12 12) u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1495 u94 94),(R Z5417 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6288 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3517,(R Z7294 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4850 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,(R Z5586 u127 127),Z1752,Z1752⟩,⟨Z2671,(R Z6622 u116 116),Z2671,Z2671⟩,⟨Z3727,(R Z7739 u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4147 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5059 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z5786,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z6886 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4687,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R Z5207 u127 127),Z1373,Z1373⟩,⟨(R u99 Z2226 99),Z6058,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3326,(R Z7070 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z632,(R (R Z4796 u12 12) u76 76),Z632,Z632⟩,⟨Z1591,Z5437,Z1591,Z1591⟩,⟨(R u112 Z2434 112),Z6404,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3551,(R Z7412 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R u82 Z910 82),(R (R Z4868 u12 12) u76 76),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u99 Z1797 99),Z5627,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2689,(R Z6716 u80 80),Z2689,Z2689⟩,⟨Z3778,(R Z7808 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z194,(R Z4240 u117 117),Z194,Z194⟩,⟨Z1197,(R Z5102 u84 84),Z1197,Z1197⟩,⟨(R Z2054 u48 48),Z5855,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z3022 57),Z6911,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4737 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,Z5289,Z1393,Z1393⟩,⟨Z2270,Z6126,Z2270,Z2270⟩,⟨Z3385,(R Z7132 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z683,(R (R Z4813 u12 12) u76 76),Z683,Z683⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5496,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z6472,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,Z7588,Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z4895 u12 12) u76 76),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1833,(R Z5652 u127 127),Z1833,Z1833⟩,⟨Z2827,Z6745,Z2827,Z2827⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3999 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1038,Z4968,Z1038,Z1038⟩,⟨Z1897,Z5705,Z1897,Z1897⟩,⟨Z2884,(R Z6816 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z292,Z4392,Z292,Z292⟩,⟨(R u121 Z1265 121),(R Z5138 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5978,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R Z6966 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z491,(R (R (R Z4758 u12 12) u76 76) u84 84),Z491,Z491⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5372 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2334,(R Z6226 u116 116),Z2334,Z2334⟩,⟨Z3471,(R (R Z7200 u80 80) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R Z5562 u117 117),Z1734,Z1734⟩,⟨(R u99 Z2651 99),Z6568,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3692,(R Z7650 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4068,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R Z5020 u127 127),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z1957,(R Z5751 u127 127),Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z6858 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4543,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u82 Z1316 82),(R Z5181 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2196,(R Z6024 u116 116),Z2196,Z2196⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7029 u104 104) u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4778 u12 12) u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1553,Z5421,Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z6308 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,(R Z7301 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1756,Z5600,Z1756,Z1756⟩,⟨Z2675,(R Z6668 u116 116),Z2675,Z2675⟩,⟨Z3735,(R Z7754 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4180 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5068 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z5793,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6891,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4716 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,Z5233,Z1378,Z1378⟩,⟨(R u99 Z2233 99),Z6070,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3352,(R Z7078 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z644,(R (R Z4800 u12 12) u76 76),Z644,Z644⟩,⟨(R (R Z1604 u87 87) u127 127),Z5452,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u112 Z2481 112),Z6412,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3568,(R (R Z7421 u80 80) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R (R u82 Z914 82) u84 84),(R (R Z4873 u12 12) u76 76),(R (R u82 Z914 82) u84 84),(R (R u82 Z914 82) u84 84)⟩,⟨(R u99 Z1805 99),(R Z5631 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6723,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3784,(R Z7817 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4248,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,(R (R Z5114 u84 84) u127 127),Z1203,Z1203⟩,⟨(R u57 Z2086 57),(R Z5862 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z6920,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4741 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1398,Z5310,Z1398,Z1398⟩,⟨Z2276,Z6138,Z2276,Z2276⟩,⟨Z3413,(R Z7143 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4820 u12 12) u76 76),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1659,(R Z5507 u127 127),Z1659,Z1659⟩,⟨Z2560,Z6492,Z2560,Z2560⟩,⟨Z3620,Z7593,Z3620,Z3620⟩⟩,⟨⟨Z975,(R (R (R Z4899 u12 12) u76 76) u117 117),Z975,Z975⟩,⟨Z1837,(R Z5662 u127 127),Z1837,Z1837⟩,⟨Z2834,(R Z6762 u116 116),Z2834,Z2834⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4019 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,(R Z4978 u127 127),Z1047,Z1047⟩,⟨(R Z1920 u117 117),Z5715,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2888,(R Z6827 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z296,(R Z4420 u127 127),Z296,Z296⟩,⟨(R u121 Z1274 121),(R (R Z5147 u84 84) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5988,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),(R Z6980 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5394,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2344,Z6244,Z2344,Z2344⟩,⟨Z3500,(R Z7222 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4841 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,Z5575,Z1740,Z1740⟩,⟨Z2657,Z6588,Z2657,Z2657⟩,⟨Z3708,(R Z7685 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4108 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,Z5033,Z1106,Z1106⟩,⟨Z1969,(R Z5760 u127 127),Z1969,Z1969⟩,⟨(R u121 Z2949 121),(R Z6872 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z4579,(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1341,(R (R Z5186 u84 84) u127 127),Z1341,Z1341⟩,⟨(R u99 Z2217 99),Z6036,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3317,Z7037,Z3317,Z3317⟩⟩,⟨⟨Z618,(R (R (R Z4783 u12 12) u76 76) u127 127),Z618,Z618⟩,⟨Z1558,(R Z5427 u117 117),Z1558,Z1558⟩,⟨Z2420,(R Z6318 u80 80),Z2420,Z2420⟩,⟨Z3531,Z7324,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4859 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,Z5609,Z1760,Z1760⟩,⟨Z2679,(R Z6688 u104 104),Z2679,Z2679⟩,⟨Z3741,(R Z7766 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z164,Z4191,Z164,Z164⟩,⟨(R u7 Z1148 7),(R Z5073 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R (R Z5813 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6896 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,Z4724,Z387,Z387⟩,⟨Z1385,(R Z5246 u127 127),Z1385,Z1385⟩,⟨Z2244,Z6090,Z2244,Z2244⟩,⟨Z3359,Z7097,Z3359,Z3359⟩⟩,⟨⟨Z650,(R (R Z4804 u12 12) u76 76),Z650,Z650⟩,⟨Z1612,(R Z5463 u127 127),Z1612,Z1612⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R Z6432 u104 104),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3579,(R Z7464 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z926,(R (R (R Z4879 u12 12) u76 76) u117 117),Z926,Z926⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5644,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u126 Z2812 126),(R Z6729 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3801,(R Z7842 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4284,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R Z5122 u84 84),Z1222,Z1222⟩,⟨(R u121 Z2115 121),(R Z5867 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),Z6928,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4746 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1405,(R Z5326 u127 127),Z1405,Z1405⟩,⟨(R u112 Z2285 112),Z6168,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3424,(R Z7150 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4824 u12 12) u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),Z5512,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2584 u18 18) u58 58),(R Z6514 u104 104),(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3637,(R Z7603 u116 116),Z3637,Z3637⟩⟩,⟨⟨Z979,(R (R (R Z4903 u12 12) u76 76) u127 127),Z979,Z979⟩,⟨(R u99 Z1846 99),(R Z5679 u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2842,(R Z6777 u116 116),Z2842,Z2842⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33398 ok33398)
