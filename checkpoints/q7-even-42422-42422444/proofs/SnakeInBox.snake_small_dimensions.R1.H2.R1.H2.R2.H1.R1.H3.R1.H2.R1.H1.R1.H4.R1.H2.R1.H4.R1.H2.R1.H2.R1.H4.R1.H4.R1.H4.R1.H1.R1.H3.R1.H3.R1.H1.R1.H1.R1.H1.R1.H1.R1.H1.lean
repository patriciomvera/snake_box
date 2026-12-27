import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35902 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 81369766690836) (lf 90117)) (node (lf 15100813457) (lf 810742498980167724) (lf 15100813457) (lf 15100813457)) (node (lf 117111478853827) (lf 1035937873511891016) (lf 117111478853827) (lf 117111478853827)) (node (lf 1630363545428901930) (lf 134701180600356) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1269899) (lf 109960491892808) (lf 8560027925209495666714) (lf 1269899)) (node (lf 57728185999369) (lf 7822320306140008218676) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758972100) (lf 1053962168028708954) (lf 13758972100) (lf 13758972100)) (node (lf 9224480056518695862450) (lf 1103503966308384816) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 8265042150715703230492) (lf 828752497295687716) (lf 14161207443)) (node (lf 3691421747) (lf 1008906380142968886) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 1103463281961631756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 1130534363252768862) (lf 3244303) (lf 3244303))) (node (node (lf 120407060603027) (lf 100064014286888) (lf 130853695766576) (lf 120407060603027)) (node (lf 66524279119913) (lf 1026932871938015296) (lf 66524279119913) (lf 66524279119913)) (node (lf 1603338648727339076) (lf 1130507970141470742) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3506491) (lf 7010510422517748121612) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 85771235622940) (lf 6125057705276382412822) (lf 1597575)) (node (lf 55528894341157) (lf 963864884029161516) (lf 55528894341157) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 8634040113371674230868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 110620845065368920025317422) (lf 1103509463061299236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980775231620) (lf 126452897874022) (lf 127553684439066) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 1026919679140855860) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487368) (lf 1035953267077333092) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16577650871) (lf 1130511271360757822) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 8412724189696705167388) (lf 8781442903887011250214) (lf 14295474325)) (node (lf 1387137825643986964) (lf 1035930175722225722) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224371956382669815962) (lf 1130514566540247052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 7453232278088559411208) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635340) (lf 128649974513704) (lf 130854232637496) (lf 1279039888305635340)) (node (lf 1126004372998078618) (lf 1080981565829988416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108203214782563847118798886) (lf 1103469879971020826) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 828739303156154380) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 819749693805658123) (lf 8781478923887937257494) (lf 4630683653)) (node (lf 1368103) (lf 8634103141776224976940) (lf 1368103) (lf 1368103)) (node (lf 127556839309448) (lf 1035944470984310868) (lf 127556839309448) (lf 127556839309448)) (node (lf 62129856716849) (lf 137999850012710) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433759) (lf 85769960357916) (lf 104464342564896) (lf 1433759)) (node (lf 4228259887) (lf 8486340043499488362550) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1130484879457419272) (lf 14430134419) (lf 14430134419)) (node (lf 1040505) (lf 134703328460868) (lf 1040505) (lf 1040505))) (node (node (lf 12282224791) (lf 954857684640038952) (lf 882809985133166634) (lf 12282224791)) (node (lf 34638441930775) (lf 963872583295090746) (lf 34638441930775) (lf 34638441930775)) (node (lf 8265145767599913156766) (lf 1130494775867523092) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260711) (lf 8781478916191355863048) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 1026937269984591912) (lf 909831584239665214) (lf 2214846487)) (node (lf 96114251527134608588390430) (lf 125352782102592) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 62129454243941) (lf 134700509823002) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391835) (lf 8781695091172493295628) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 102263910498362) (lf 1071939182068891670) (lf 1368199)) (node (lf 22542605918217) (lf 819754096281436212) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206375243971) (lf 1026938370838528086) (lf 129206375243971) (lf 129206375243971)) (node (lf 1666396739890462770) (lf 16844980266) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715085) (lf 819740902141902876) (lf 1044923081460219936) (lf 10805715085)) (node (lf 35737416605737) (lf 7822320307239519846454) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775720983) (lf 1103486371437723656) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 1130531063375659082) (lf 3318163) (lf 3318163))) (node (node (lf 87970997764232) (lf 1008905279020367912) (lf 828759093828583472) (lf 87970997764232)) (node (lf 135801968320663) (lf 1053944575842664506) (lf 135801968320663) (lf 135801968320663)) (node (lf 1859683) (lf 1130525562193559572) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 693631311247785996) (lf 3244337) (lf 3244337))) (node (node (lf 12819095703) (lf 125352782102568) (lf 14898937936) (lf 12819095703)) (node (lf 35737953509409) (lf 8634031099575349706824) (lf 35737953509409) (lf 35737953509409)) (node (lf 66528037642281) (lf 1130507970812559392) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408231) (lf 90169885884436) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548871) (lf 3473785) (lf 7010456384819777716246) (lf 548871)) (node (lf 2885984291) (lf 8412535047308448284716) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 1080973870188331080) (lf 125908377182403) (lf 125908377182403)) (node (lf 137454927306954) (lf 1103483074781839396) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 80999653353768227677749252) (lf 1026937272601968724) (lf 999883785980166170) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 918833288083767348) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758922892) (lf 8855464099248444571744) (lf 13758922892) (lf 13758922892)) (node (lf 8523817079) (lf 1130507972423172152) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 918820093944234012) (lf 7453367401470543560740) (lf 1220629)) (node (lf 12550840499) (lf 1035927977907241014) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 1130491476795719692) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 630578720528236552) (lf 3178773) (lf 3178773))) (node (node (lf 120409073868947) (lf 1035930175722176552) (lf 1071953475720052784) (lf 120409073868947)) (node (lf 12416630964) (lf 963886874261880896) (lf 12416630964) (lf 12416630964)) (node (lf 1603338648727093284) (lf 16845553686) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309887) (lf 855760899175432204) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 98965106622504) (lf 82468741136406) (lf 1335443)) (node (lf 125905692565667) (lf 1035922479140831276) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167501956) (lf 981901275053113428) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132507192090831) (lf 134701314818086) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647215) (lf 9060728952) (lf 6789140497428692369440) (lf 647215)) (node (lf 103915728511141) (lf 1053941276905127988) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553901350691461298454544) (lf 125352782266468) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 66527500640313) (lf 138001460625470) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117110136348821) (lf 1026906485001322524) (lf 8560118003799113007142) (lf 117110136348821)) (node (lf 99517816152213) (lf 102263037624378) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701911) (lf 1130525561656688652) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440925) (lf 792708304429465608) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638235) (lf 954873077803057192) (lf 1044936275599687736) (lf 103914654638235)) (node (lf 12685058221) (lf 1035947767908483136) (lf 12685058221) (lf 12685058221)) (node (lf 135805726957799) (lf 1103473178505953306) (lf 135805726957799) (lf 135805726957799)) (node (lf 3293521) (lf 855760900920426508) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221568645) (lf 94567329103916) (lf 8191210135125922136086) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 8855473077860397006892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 1080980466855444564) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192074417) (lf 1130531060959739942) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187857) (lf 7822194192156302082076) (lf 107762877497376) (lf 1187857)) (node (lf 7449468971) (lf 900819985864589366) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 1103469878763061256) (lf 1744981) (lf 1744981)) (node (lf 991345) (lf 2056272) (lf 991345) (lf 991345))) (node (node (lf 7896026205551422750854) (lf 1026915279751708712) (lf 104459510726698) (lf 7896026205551422750854)) (node (lf 93696104730989123407855654) (lf 8855419042361449857082) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1004422578034032798) (lf 1103483073708097556) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162411) (lf 9127526408) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 116556688949288) (lf 999903577189843006) (lf 4228112411)) (node (lf 860289795624386718) (lf 126452293746752) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66528037642343) (lf 1130531060154433562) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244383) (lf 8781325800401094754324) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9740205138888510980100) (lf 119856096297024) (lf 8781650060673777647638) (lf 9740205138888510980100)) (node (lf 31338833174537) (lf 900818886352961588) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634004080183119200394) (lf 1053959968602800214) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007251) (lf 138004279394346) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 8043618171436002656284) (lf 747687704002871332) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 7822338321638029361206) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122060220809366) (lf 16442785800) (lf 122060220809366) (lf 122060220809366)) (node (lf 3211529) (lf 134705073340496) (lf 3211529) (lf 3211529))) (node (node (lf 101165808386184) (lf 1080962874132037672) (lf 7231979457584931782704) (lf 101165808386184)) (node (lf 9076626847213796245654) (lf 918844280247222336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 1103469879702585366) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 693631314334793740) (lf 3391797) (lf 3391797))) (node (node (lf 1318945) (lf 126452293746728) (lf 15972810840) (lf 1318945)) (node (lf 13624713411) (lf 8265105225299742343240) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 1130514567882424352) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359083) (lf 7010555462912068419604) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 6493974572352735019030) (lf 548883)) (node (lf 15235063971) (lf 7527109346167288709164) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 981896877409255500) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826572574827) (lf 16443015204) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112709673787525) (lf 1026938371845161046) (lf 104463939911706) (lf 112709673787525)) (node (lf 90067113590792198824411146) (lf 954862085505450036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 1035951068054077536) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 1130514569493037112) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981059645083369476) (lf 954848890963263516) (lf 792724797103882278) (lf 10182981059645083369476)) (node (lf 12282388643) (lf 1080963974181027894) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 134699569987596) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 6051225685288554807304) (lf 3162391) (lf 3162391))) (node (node (lf 8043618171440365453450) (lf 109955995140136) (lf 7453340390867895566392) (lf 8043618171440365453450)) (node (lf 1414164371814629418) (lf 1035944469373550656) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 128108474179749) (lf 134700241453078) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195211) (lf 76971719868428) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 116557561364520) (lf 792716003158392854) (lf 1089541)) (node (lf 125905692565637) (lf 918828890037256236) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 1008922872817385556) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317913796814) (lf 1103483074916057126) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1433745) (lf 810733698323644444) (lf 6789194540624220913696) (lf 1433745)) (node (lf 103365905588388) (lf 98964503199796) (lf 103365905588388) (lf 103365905588388)) (node (lf 6107603027) (lf 126452293894246) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 1130525565012131902) (lf 2056379) (lf 2056379))) (node (node (lf 10256632915856606773254) (lf 1053928083168247836) (lf 828759092217905194) (lf 10256632915856606773254)) (node (lf 103915996881045) (lf 918836586618650682) (lf 103915996881045) (lf 103915996881045)) (node (lf 105785658228184424664121374) (lf 1130485979774369812) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 7453277314084833198088) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638221) (lf 1035937872303685672) (lf 107764890763326) (lf 103914654638221)) (node (lf 1564735) (lf 119855223881792) (lf 1564735) (lf 1564735)) (node (lf 135805726941351) (lf 1130500273828397082) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424597) (lf 9395961868) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 100059853537291) (lf 10066984982) (lf 11074183301)) (node (lf 100617059360931) (lf 1080958476622889004) (lf 100617059360931) (lf 100617059360931)) (node (lf 99739700883462732043010058) (lf 981902374564741206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507124957360) (lf 138000520839210) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5435957261) (lf 774704906270769180) (lf 122056528871456) (lf 5435957261)) (node (lf 11879702695) (lf 981884780365217846) (lf 11879702695) (lf 11879702695)) (node (lf 1531270608053633044) (lf 1103473177297993736) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 925761) (lf 16846143582) (lf 925761) (lf 925761))) (node (node (lf 10805764233) (lf 94566456066088) (lf 15570108458) (lf 10805764233)) (node (lf 135802505339063) (lf 1008908579568877626) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510338129) (lf 1103489670777962516) (lf 6510338129) (lf 6510338129)) (node (lf 3309867) (lf 6789068428839538032652) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 117655797940264) (lf 13153992772) (lf 6375858207)) (node (lf 105015575691422) (lf 131949449314368) (lf 105015575691422) (lf 105015575691422)) (node (lf 57731273269289) (lf 1103473178908606496) (lf 57731273269289) (lf 57731273269289)) (node (lf 3514795) (lf 693635711844433940) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490069641) (lf 9060679744) (lf 87971265249306) (lf 13490069641)) (node (lf 26940786647049) (lf 981883680853590068) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 8634085152666482901082) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 1130507971886301232) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 963856087936139292) (lf 90165859401764) (lf 1812127763)) (node (lf 132503030849709) (lf 8265096208204882935862) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 137997836746760) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 138004682096720) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 100059853537320) (lf 8560145030894435418160) (lf 50031738740763)) (node (lf 35737953558581) (lf 1008916274136809536) (lf 35737953558581) (lf 35737953558581)) (node (lf 15772475619) (lf 1103473178237517846) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 720652911562194956) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972919820304) (lf 131949449314344) (lf 111056580640842) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 8265123239698251857992) (lf 15235375299) (lf 15235375299)) (node (lf 131957033582820) (lf 137999447425056) (lf 131957033582820) (lf 131957033582820)) (node (lf 3285391) (lf 104463537258516) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 102263909990407) (lf 720658409120333846) (lf 1204357)) (node (lf 1351717) (lf 837764097147093036) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1053954471044661324) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324327) (lf 137999715794980) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6346382602072256233604) (lf 119856096542810) (lf 111061009776666) (lf 6346382602072256233604)) (node (lf 1417261) (lf 8412724202890844700724) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1080987064327864416) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 1103503966845255736) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626131) (lf 963856090620674076) (lf 96768163708966) (lf 99516339626131)) (node (lf 1482805) (lf 963872580610555962) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868874) (lf 1103483073171226636) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293463) (lf 747672307753074696) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 119852807749672) (lf 107764488110136) (lf 18143888236557)) (node (lf 1126004373065261234) (lf 981902372551442496) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1099005867796758692) (lf 1103509462121775126) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3391821) (lf 8560081960708442816524) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630585349) (lf 125353654517800) (lf 101165136543766) (lf 4630585349)) (node (lf 1026915284114751620) (lf 981879284820557868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1026937271326900308) (lf 57729796874249) (lf 57729796874249)) (node (lf 1076488969238724782) (lf 16443031590) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695883) (lf 1008892084880736284) (lf 8191147090228696973344) (lf 1695883)) (node (lf 846773498580074636) (lf 7822257256844736544822) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916739) (lf 131949852033136) (lf 14295916739) (lf 14295916739)) (node (lf 8523735103) (lf 16845930564) (lf 8523735103) (lf 8523735103))) (node (node (lf 84023517546408279781031942) (lf 810742494416699432) (lf 1044931877552914474) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 8043744288718243676218) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025162959) (lf 1130491477332590612) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260709) (lf 7010591485112017682440) (lf 3260709) (lf 3260709))) (node (node (lf 846763051944411276) (lf 112158239719464) (lf 12751405118) (lf 846763051944411276)) (node (lf 69823216705591) (lf 123153758814272) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108013067185963174) (lf 1130507970409906202) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3359063) (lf 76971720179724) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 981886982677020730) (lf 130851950936086) (lf 188423)) (node (lf 1035923583015338118) (lf 819754092523339828) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813212455107) (lf 8855446079352376918102) (lf 113813212455107) (lf 113813212455107)) (node (lf 974899) (lf 2007082) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 6863008536317934354460) (lf 999887084515360800) (lf 3288604689)) (node (lf 16040452263) (lf 1053942375476887606) (lf 16040452263) (lf 16040452263)) (node (lf 134154714497172) (lf 1103478674856214536) (lf 134154714497172) (lf 134154714497172)) (node (lf 3219847) (lf 16846274670) (lf 3219847) (lf 3219847))) (node (node (lf 12416458901) (lf 918833285130780712) (lf 127550328799274) (lf 12416458901)) (node (lf 100617327796375) (lf 1035930176930496570) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101313184) (lf 134700107169812) (lf 15101313184) (lf 15101313184)) (node (lf 3457325) (lf 82472767504396) (lf 3457325) (lf 3457325))) (node (node (lf 14966595743) (lf 123153356161064) (lf 13556711498) (lf 14966595743)) (node (lf 4362592313) (lf 918844283200045128) (lf 4362592313) (lf 4362592313)) (node (lf 66527500738633) (lf 1130500274231050272) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457381) (lf 87970862596116) (lf 3457381) (lf 3457381)))) (node (node (node (lf 221195) (lf 8456241163) (lf 8781370839695903424538) (lf 221195)) (node (lf 57727112224777) (lf 1053941275965259828) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 1026940569861783642) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 134701986218032) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 1035913683047809052) (lf 792723700276658212) (lf 10403094675)) (node (lf 1080961229026328720) (lf 963870383869182006) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348809) (lf 1130525561388253192) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 138004279394392) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897477251082) (lf 1008906378532012072) (lf 11811815472) (lf 85232590957989897477251082)) (node (lf 66524816023607) (lf 109959216431168) (lf 66524816023607) (lf 66524816023607)) (node (lf 15772442787) (lf 1130500273559961622) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 7010501415318493364236) (lf 3359035) (lf 3359035))) (node (node (lf 15100813471) (lf 810742495222071340) (lf 1044957166320730200) (lf 15100813471)) (node (lf 55530505183301) (lf 1008916276150272072) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925227) (lf 1130531060557086752) (lf 1925227) (lf 1925227)) (node (lf 3359091) (lf 9932767252) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 1044916484390453268) (lf 155653)) (node (lf 1008894837821505680) (lf 810742499382820908) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907571876035) (lf 1035937873914544200) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630361895557480490) (lf 137999715483684) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1663115) (lf 981896878281670732) (lf 828746997589950490) (lf 1663115)) (node (lf 89464347826477860678582308) (lf 8265042163909842763828) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 112713499443340) (lf 1080983765390327898) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007269) (lf 1130525564072607792) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 8412616103305648078876) (lf 8560118002699601379364) (lf 12013756563)) (node (lf 3959857203) (lf 1008906380545622070) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 1130484879725854732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 1103512766159634536) (lf 3260687) (lf 3260687))) (node (node (lf 120409073885339) (lf 102258876825640) (lf 96762929479728) (lf 120409073885339)) (node (lf 66524816023593) (lf 1035940071326974016) (lf 66524816023593) (lf 66524816023593)) (node (lf 1603338648727339044) (lf 1103489670912180246) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211583) (lf 7231871351402665394188) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1204363) (lf 85771236081692) (lf 6789140491931134230550) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 981879282807078956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 8855401042256591503444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 110621361578709332567638062) (lf 1130531060825522212) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 253969) (lf 126453166309478) (lf 130852219371546) (lf 253969)) (node (lf 1351106279510458404) (lf 1026919679543509044) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553310987325458780586000) (lf 1053967665184194660) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 135805122822326) (lf 16845881406) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 12147925125) (lf 8486511165991677591580) (lf 7010591501604692099110) (lf 12147925125)) (node (lf 1387139475112755220) (lf 1053944574500143162) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1826911) (lf 134699570298892) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 747672310840082440) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305586188) (lf 131948912050216) (lf 909828285704781880) (lf 1279039888305586188)) (node (lf 12685107381) (lf 117655797940288) (lf 12685107381) (lf 12685107381)) (node (lf 13208400238713586335782) (lf 1130491477735243802) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3211601) (lf 8560117989505461846028) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 94562295316487) (lf 104463671476246) (lf 9463472261)) (node (lf 30239724216359) (lf 8855464070661142249516) (lf 30239724216359) (lf 30239724216359)) (node (lf 15570903176) (lf 8855491114249139077204) (lf 15570903176) (lf 15570903176)) (node (lf 7584161873) (lf 134701315194918) (lf 7584161873) (lf 7584161873))) (node (node (lf 1695903) (lf 85770363011100) (lf 855771895499833376) (lf 1695903)) (node (lf 7449485359) (lf 8633913996089433210934) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 1103464381204840456) (lf 14698569923) (lf 14698569923)) (node (lf 1040497) (lf 1103509465208782916) (lf 1040497) (lf 1040497))) (node (node (lf 14429708439) (lf 963864884028997672) (lf 12751192106) (lf 14429708439)) (node (lf 31339772698647) (lf 8265123232001670463546) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008928926708973726) (lf 134700106858516) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3309863) (lf 104462731952136) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 1035944469373550632) (lf 104459510874174) (lf 4228128799)) (node (lf 96114251522628260181950494) (lf 1053968763756265536) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66527500755045) (lf 137999044706330) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 6493929535256949604372) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 102263642112058) (lf 999881586957287446) (lf 1122313)) (node (lf 31339370061863) (lf 819754096684089396) (lf 31339370061863) (lf 31339370061863)) (node (lf 129207314784459) (lf 8855473100950141190230) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023669) (lf 16442392618) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 819740902544556060) (lf 6789149506826970382372) (lf 11879456909)) (node (lf 62125695672361) (lf 8265042165009354391606) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104422856315822162) (lf 1130507969201946632) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3514795) (lf 1130534361910591562) (lf 3514795) (lf 3514795))) (node (node (lf 101165808402580) (lf 1026919677798285352) (lf 828759094365454384) (lf 101165808402580)) (node (lf 7010591510958326464662) (lf 1080966173204283450) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913040483) (lf 1130534358286712852) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 6789095450437302304780) (lf 3260721) (lf 3260721))) (node (node (lf 14966579351) (lf 1053968763756265512) (lf 15570108496) (lf 14966579351)) (node (lf 4362543153) (lf 954873080219074632) (lf 4362543153) (lf 4362543153)) (node (lf 62129453998121) (lf 1103489671583268896) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424615) (lf 738671708118220820) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 693636811356061718) (lf 155659)) (node (lf 2886000675) (lf 819749698234925100) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 109959619477576) (lf 117111747322053) (lf 117111747322053)) (node (lf 137454725906634) (lf 1103486373316771876) (lf 137454725906634) (lf 137454725906634))) (node (node (lf 81000833945388945089052676) (lf 116557293224020) (lf 96767358402586) (lf 81000833945388945089052676)) (node (lf 58827026571307) (lf 7896161325630509187124) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 1026943868396666976) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 1103489673193881656) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190509573) (lf 7896161312436369653788) (lf 11006509092) (lf 46731190509573)) (node (lf 12148170915) (lf 1035927978309894198) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 1103472078054785036) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 6051198663690790535176) (lf 3195157) (lf 3195157))) (node (node (lf 6862900449933387776138) (lf 1080966172666970152) (lf 999895880608448560) (lf 6862900449933387776138)) (node (lf 1531963) (lf 981901273039798336) (lf 1531963) (lf 1531963)) (node (lf 128108474425541) (lf 1130514567211335702) (lf 128108474425541) (lf 128108474425541)) (node (lf 3350935) (lf 882782497342308364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 98965375057960) (lf 1071939182068580374) (lf 1597587)) (node (lf 125906229436579) (lf 94566053576748) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 8412724220483030745172) (lf 1646665) (lf 1646665)) (node (lf 132507192090799) (lf 137999849701414) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81605370723245044590002182) (lf 8456699915) (lf 8560027928508030550048) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 1053941277307781172) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461164236816) (lf 1053968764695822438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13872496543862660726840) (lf 134702925807678) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 117110136283269) (lf 1035913684256079900) (lf 8781478932684030279718) (lf 117110136283269)) (node (lf 103916265447589) (lf 900822188109135930) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364451415) (lf 1130531059214909452) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490077) (lf 828737101985300488) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 963880277192015912) (lf 999900278654959672) (lf 86322065875085)) (node (lf 12685058205) (lf 1053962166686400576) (lf 12685058205) (lf 12685058205)) (node (lf 131407277777063) (lf 1130494776270176282) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 107761535320076) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 98965375156276) (lf 8781505945485701529622) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 1035922480349102124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979623499) (lf 1080980467258097748) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175186152) (lf 1103512761730449446) (lf 16175186152) (lf 16175186152))) (node (node (lf 1140957193) (lf 8043555121041219354652) (lf 882793493264105504) (lf 1140957193)) (node (lf 4228243495) (lf 918834384642506806) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 1130491476527284232) (lf 48933972254741) (lf 48933972254741)) (node (lf 991329) (lf 2007128) (lf 991329) (lf 991329))) (node (node (lf 10805764245) (lf 1035922479140667432) (lf 13153894442) (lf 10805764245)) (node (lf 101717107957927) (lf 981886981401952314) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 1130504671472320532) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 122054918258696) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 1008923970718318632) (lf 1044939574134636606) (lf 6375596059)) (node (lf 105015844192430) (lf 1080992560946430016) (lf 105015844192430) (lf 105015844192430)) (node (lf 62129454243881) (lf 1130534358689366042) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277151) (lf 6051225691885624573972) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760605864921497911300) (lf 125353654517824) (lf 6051252716781923729434) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 918833285130879028) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478226456714) (lf 1080981566367072342) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007219) (lf 134706147213354) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 837755300651417628) (lf 828752495148089380) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 8043699250522946633782) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108007568553951382) (lf 16845438984) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227913) (lf 138003608223824) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 98964099989544) (lf 104465416306736) (lf 1269787)) (node (lf 9076653869361651826838) (lf 954873077803057216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772459235) (lf 1130491477466808342) (lf 15772459235) (lf 15772459235)) (node (lf 3424565) (lf 6051252709085342334988) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293661) (lf 1080992560946429992) (lf 127558247841886) (lf 53330676293661)) (node (lf 14161584323) (lf 8634040106774604464200) (lf 14161584323) (lf 14161584323)) (node (lf 128108608659657) (lf 134700912476192) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391851) (lf 96766955749396) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 6789122477532624715798) (lf 548899)) (node (lf 12013854883) (lf 8043618180232095678508) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853765) (lf 8634085144969901506636) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129856929871) (lf 16845668388) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293082253) (lf 1026938372113596502) (lf 855768596964950042) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 8265105214304626065460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 8855491120846208843872) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 134702523088952) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537312403) (lf 8043744272225569259548) (lf 828753594659717158) (lf 10537312403)) (node (lf 12282388627) (lf 100064014827574) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 137998104870924) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 6789140484234552836104) (lf 3211543) (lf 3211543))) (node (node (lf 8043618172539877081226) (lf 112155286831144) (lf 855785089639366712) (lf 8043618172539877081226)) (node (lf 1414164371814629402) (lf 1080980466318344256) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1099005867797004484) (lf 137998776336406) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3244363) (lf 7010555458514021908492) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 117656804573224) (lf 792716003695263766) (lf 872488965)) (node (lf 125906229436549) (lf 954857687056285740) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166948361) (lf 1008922873220038740) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080995317913796782) (lf 1130504672680280102) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695889) (lf 85766202261532) (lf 96767761055776) (lf 1695889)) (node (lf 96768634421388) (lf 837769590544482358) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107619411) (lf 1080992561483350122) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 1130531062570352702) (lf 2056381) (lf 2056381))) (node (node (lf 10256777031044682629126) (lf 1080949680529866780) (lf 855780690384781354) (lf 10256777031044682629126)) (node (lf 9002857885867424759972) (lf 918836587021303866) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025195735) (lf 1103466581033435156) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277089) (lf 792708307113869320) (lf 3277089) (lf 3277089))) (node (node (lf 720662262378037388) (lf 1080973869248479272) (lf 882809985938522174) (lf 720662262378037388)) (node (lf 35738356244535) (lf 1026943867054456896) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365787996386) (lf 1103483074110750746) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3473749) (lf 127552744914956) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221666949) (lf 102258876825607) (lf 10067050518) (lf 13221666949)) (node (lf 127005875298467) (lf 1080958477025542188) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 981902374967394390) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175136944) (lf 134702522892330) (lf 16175136944) (lf 16175136944))) (node (node (lf 2214731785) (lf 810733699129049116) (lf 127554087092256) (lf 2214731785)) (node (lf 12819243183) (lf 1008906378532094006) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522401300) (lf 1130494775062216712) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 794689) (lf 16443572328) (lf 794689) (lf 794689))) (node (node (lf 12416458903) (lf 819754091852234792) (lf 15972810794) (lf 12416458903)) (node (lf 101717107859607) (lf 1026922977675739194) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332689952801) (lf 16442884116) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326251) (lf 81373255860236) (lf 3326251) (lf 3326251))) (node (node (lf 10805829787) (lf 119854821228584) (lf 13154058308) (lf 10805829787)) (node (lf 860289795624386718) (lf 131949851967552) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66528037642341) (lf 1130494776672829472) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375461) (lf 693635712381304852) (lf 3375461) (lf 3375461)))) (node (node (node (lf 900799099506311300) (lf 8053587979) (lf 720660608143589402) (lf 900799099506311300)) (node (lf 57727649128485) (lf 1008905279020466228) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 8855446081551400173658) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 16443113520) (lf 2023603) (lf 2023603))) (node (node (lf 3422773267) (lf 981870486714056732) (lf 6789194542823244169252) (lf 3422773267)) (node (lf 132503030833297) (lf 954863184614424630) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 134699301928968) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 134705073340504) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 918834384642424872) (lf 8781505959779352690736) (lf 50031738707987)) (node (lf 31339772813353) (lf 1026930672914726976) (lf 31339772813353) (lf 31339772813353)) (node (lf 15504007363) (lf 1130494776001740822) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 720652912099065868) (lf 3359031) (lf 3359031))) (node (node (lf 10625756967207516225552) (lf 131949851967528) (lf 122052099637328) (lf 10625756967207516225552)) (node (lf 1017928978064244931) (lf 981894678385999944) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 128108541542600) (lf 1103503965234642976) (lf 128108541542600) (lf 128108541542600)) (node (lf 3309935) (lf 855765298430066708) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 9328656391) (lf 720658409657204758) (lf 1335429)) (node (lf 29140078370853) (lf 900814488306450476) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311429) (lf 112158642733132) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076833871) (lf 134701180977188) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7526974222789667537028) (lf 119856096591962) (lf 10335420442) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 1008905280631341108) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 123153759010912) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 1130525564609478712) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283283) (lf 8265123215508996046876) (lf 7453277330577507614758) (lf 117110136283283)) (node (lf 31339638464533) (lf 981886979388473402) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126021967331868826) (lf 1130507969470382092) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326231) (lf 6494001586253917896712) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 123151745286184) (lf 12348686392) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 1008923970718318656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 1130531059885998102) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 8781442889593360089100) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409392645) (lf 131948911853579) (lf 828744800177422358) (lf 1409392645)) (node (lf 1026919682161262724) (lf 981879285223211052) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595131529) (lf 8634112170965712289876) (lf 128106595131529) (lf 128106595131529)) (node (lf 1974385) (lf 16845684774) (lf 1974385) (lf 1974385))) (node (node (lf 1302663) (lf 1026906483658653724) (lf 8781442900588476366880) (lf 1302663)) (node (lf 1433647) (lf 8043618185729653817398) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1103458883646619656) (lf 14295916691) (lf 14295916691)) (node (lf 8523604031) (lf 1103492972534120516) (lf 8523604031) (lf 8523604031))) (node (node (lf 10671546515) (lf 819749693805658152) (lf 1071953475719790634) (lf 10671546515)) (node (lf 9002857885867424645268) (lf 8265105217603160948794) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123710025162911) (lf 1103472078591655956) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309861) (lf 101164197019656) (lf 3309861) (lf 3309861))) (node (node (lf 846764701413179532) (lf 112158642372648) (lf 122058542137406) (lf 846764701413179532)) (node (lf 69823216705583) (lf 1035953265466703936) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108016365787996326) (lf 1103489671180615706) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473751) (lf 1044912086343876620) (lf 3473751) (lf 3473751)))) (node (node (node (lf 319495) (lf 1008908577555300359) (lf 82469278318614) (lf 319495)) (node (lf 1035927981061849222) (lf 8043600170231632674868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 1008923972329013334) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 2056234) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 819740898383806492) (lf 1044923081460154400) (lf 5436088337)) (node (lf 16040583343) (lf 1080963973643763766) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 1130500272620437512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 138002265931850) (lf 3227907) (lf 3227907))) (node (node (lf 12416360585) (lf 954862082686615592) (lf 7010591507102250238000) (lf 12416360585)) (node (lf 105015642742935) (lf 1035930177333149754) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101313184) (lf 137998642053140) (lf 15101313184) (lf 15101313184)) (node (lf 3522861) (lf 675616915288408076) (lf 3522861) (lf 3522861))) (node (node (lf 10671579287) (lf 1035953265466703912) (lf 127556905664586) (lf 10671579287)) (node (lf 35738356162593) (lf 7896161336625625464904) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500738601) (lf 1103483074513403936) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506533) (lf 720657309608706068) (lf 3506533) (lf 3506533)))) (node (node (node (lf 352267) (lf 9329164352) (lf 6125057707475405668378) (lf 352267)) (node (lf 31339370061833) (lf 1080962874132135988) (lf 31339370061833) (lf 31339370061833)) (node (lf 1495237412451287052) (lf 1035947769116541018) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 138000521101360) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 1053928081825726492) (lf 7010591500505180471332) (lf 12013707411)) (node (lf 131953275027600) (lf 963870384271835190) (lf 131953275027600) (lf 131953275027600)) (node (lf 66526963769431) (lf 1130531058946473992) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 134706147213400) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957988797898440714) (lf 1026920777309929512) (lf 11811881008) (lf 85232590957988797898440714)) (node (lf 66524279136297) (lf 109959619084352) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876069) (lf 1103483073842315286) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 7231862344203410636812) (lf 3391803) (lf 3391803))) (node (node (lf 10805813393) (lf 8264952087519248678956) (lf 10805813393) (lf 10805813393)) (node (lf 55531042054213) (lf 8486529204579442917448) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 1130534359092019232) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391859) (lf 9932832788) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 5903651740395191353366) (lf 286725)) (node (lf 1335331) (lf 6863008545114027376684) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 1053952272021405768) (lf 117111747289283) (lf 117111747289283)) (node (lf 1126030764498763978) (lf 1103478676735262756) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1155085) (lf 112159515148364) (lf 10335109146) (lf 1155085)) (node (lf 89464347826474012186542088) (lf 8412616116499787612212) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 13758972044) (lf 1080983765792981082) (lf 13758972044) (lf 13758972044)) (node (lf 2007253) (lf 1130534360165761072) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 900805695434719260) (lf 8781478931584518651940) (lf 14161240211)) (node (lf 3959873587) (lf 1026920778652483638) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 1130485979237498892) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 1130534363923857512) (lf 3293455) (lf 3293455))) (node (node (lf 120407194820755) (lf 954865381221548072) (lf 999895880608383024) (lf 120407194820755)) (node (lf 11511308769138242404392) (lf 112158239719488) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 13134550210374361710628) (lf 1130511268676403222) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244351) (lf 7453232280287582666764) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335435) (lf 85771236130844) (lf 7010501420816051503126) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1008900880973955116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 963886876543598676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 110621361578709332299202606) (lf 1103512761596231716) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 253963) (lf 128652189565034) (lf 84668301574170) (lf 253963)) (node (lf 1351104630041640972) (lf 8855473082258443518004) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901283135817486237712) (lf 1080989262948466788) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121032793) (lf 1130514569895690302) (lf 8121032793) (lf 8121032793))) (node (node (lf 14295408773) (lf 1008892086491807772) (lf 101166210285606) (lf 14295408773)) (node (lf 101716973740197) (lf 1080966172667019322) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332690034775) (lf 137998105182220) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 8560036922513145774088) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 8053588008) (lf 101160975990840) (lf 88521223397525)) (node (lf 12685107373) (lf 117656200593472) (lf 12685107373) (lf 12685107373)) (node (lf 131407277777123) (lf 1103472078994309146) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244369) (lf 7231979437793722482700) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 94567328645164) (lf 855766397941694486) (lf 10000343173)) (node (lf 56628540153895) (lf 1026915281094344748) (lf 56628540153895) (lf 56628540153895)) (node (lf 127556839309448) (lf 1053958869091172436) (lf 127556839309448) (lf 127556839309448)) (node (lf 62129454063665) (lf 137999850078246) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695919) (lf 6641602571436743295004) (lf 855771896036704288) (lf 1695919)) (node (lf 3154468903) (lf 837769594302578742) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1130485978969063432) (lf 14698569875) (lf 14698569875)) (node (lf 1040481) (lf 16845979722) (lf 1040481) (lf 1040481))) (node (node (lf 14429905047) (lf 981879282806915112) (lf 909831583300042794) (lf 14429905047)) (node (lf 30239992635415) (lf 8486484160886587736122) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008928926708908190) (lf 137998641741844) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408169) (lf 107761266884616) (lf 3408169) (lf 3408169))) (node (node (lf 6375612447) (lf 1080980466318344232) (lf 999903577189777470) (lf 6375612447)) (node (lf 105015911309487) (lf 1080990361923141696) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273498697) (lf 134700509888538) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473755) (lf 675621313334919188) (lf 3473755) (lf 3473755)))) (node (node (node (lf 40134926016521) (lf 102263910547514) (lf 1044917583902081046) (lf 40134926016521)) (node (lf 26940786663433) (lf 837768491032854580) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314768067) (lf 1035945570093285462) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056437) (lf 16845045802) (lf 2056437) (lf 2056437))) (node (node (lf 10805715081) (lf 837755296893321244) (lf 7010510435711887654948) (lf 10805715081)) (node (lf 62126769446957) (lf 900819989085880374) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104419557713788950) (lf 1103489669972656136) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3383707) (lf 16442392656) (lf 3383707) (lf 3383707))) (node (node (lf 101165137297544) (lf 1035926877187244072) (lf 8560118009296671146032) (lf 101165137297544)) (node (lf 9076653869361651925158) (lf 1080966173606936634) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 1103466581167652886) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 84671790792716) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 1080990361923141672) (lf 15972810832) (lf 14966841503)) (node (lf 4362543137) (lf 954873080621727816) (lf 4362543137) (lf 4362543137)) (node (lf 66527500509225) (lf 16442982432) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457383) (lf 8560027921910960783380) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3539321) (lf 693636811892932630) (lf 286731)) (node (lf 11208532131) (lf 819749698637578284) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 954875279242330188) (lf 125907840344261) (lf 125907840344261)) (node (lf 1957999) (lf 1130507971080994852) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 116557561659476) (lf 8560081968405024210970) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 8265096207105371308084) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 1026943868799320160) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 16443179064) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 8265096193911231774748) (lf 11006574628) (lf 46732801187861)) (node (lf 12148170899) (lf 1053942376416755766) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275530) (lf 1130493675819008012) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227925) (lf 666607517547266056) (lf 3227925) (lf 3227925))) (node (node (lf 8043492070650799079562) (lf 102262634922024) (lf 8781695110963702595632) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 1008922871206674496) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474425509) (lf 134700241387542) (lf 128108474425509) (lf 128108474425509)) (node (lf 3547567) (lf 9395585036) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 9328656424) (lf 7010555464011580047382) (lf 1597603)) (node (lf 99517413499013) (lf 94566456229932) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 8634085149367948017748) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192058063) (lf 1103478676869480486) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187979) (lf 9329164408) (lf 828750296124833824) (lf 1187979)) (node (lf 103915728511117) (lf 1080962874669400116) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1080990362460094566) (lf 1728595) (lf 1728595)) (node (lf 2056427) (lf 138001460691006) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957683957892) (lf 8855491083462813499420) (lf 8560172046994641551398) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 900822188511789114) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825364451359) (lf 1130534357749841932) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178785) (lf 6789194527430081380360) (lf 3178785) (lf 3178785))) (node (node (lf 103914386186389) (lf 1008916274136809512) (lf 1044936275599753272) (lf 103914386186389)) (node (lf 12684992669) (lf 1080983764853276736) (lf 12684992669) (lf 12684992669)) (node (lf 135805324288167) (lf 134700509511706) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375445) (lf 8560172032700990390284) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 98965375615028) (lf 107762206408726) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 8855491092258906521644) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979639883) (lf 116556689244244) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124957360) (lf 1130534359494672422) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 2214731789) (lf 8412490002516081475612) (lf 10738073632) (lf 2214731789)) (node (lf 7449468967) (lf 954863182198341686) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522516036) (lf 1103472077786349576) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 991297) (lf 2056280) (lf 991297) (lf 991297))) (node (node (lf 10134659209) (lf 1053936877918584872) (lf 655402) (lf 10134659209)) (node (lf 105015777091751) (lf 981886981804605498) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690018385) (lf 1103486372243030036) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 130851011411976) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 1026938369496236072) (lf 1071961172301512766) (lf 4228112407)) (node (lf 105015844192414) (lf 128650914381888) (lf 105015844192414) (lf 105015844192414)) (node (lf 66527500755017) (lf 1103472079396962336) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 6789095454835348815892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152083120300038) (lf 128652189450304) (lf 6789122479731647971354) (lf 9740205152083120300038)) (node (lf 57727112241161) (lf 954862082686713908) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058123378647646346) (lf 1080981566769725526) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2056439) (lf 138004682096682) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 837755301054070812) (lf 855774093314965540) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 918834387595395126) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135254360342678) (lf 1130514566271811592) (lf 135254360342678) (lf 135254360342678)) (node (lf 3260681) (lf 134705744511056) (lf 3260681) (lf 3260681))) (node (node (lf 50029725442067) (lf 98964502642728) (lf 855780692129726512) (lf 50029725442067)) (node (lf 9076653868811560468630) (lf 963880277192015936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 1103472078725873686) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 6789122472035066576908) (lf 3473717) (lf 3473717))) (node (node (lf 10625612834976808796176) (lf 128650914381864) (lf 130856782774366) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 963880279473832008) (lf 15235326147) (lf 15235326147)) (node (lf 132506789404873) (lf 137999447359520) (lf 132506789404873) (lf 132506789404873)) (node (lf 3441003) (lf 792714903646765076) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 7010483406417541988374) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 8633913990591875072044) (lf 15235080355) (lf 15235080355)) (node (lf 125907571875973) (lf 1026932873280389196) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574823) (lf 1130514568150859812) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552868493) (lf 117656804851798) (lf 855768597501820954) (lf 112711552868493)) (node (lf 90068884532267570048622602) (lf 963869284357554228) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 1053965466160939104) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 138001057972280) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147925139) (lf 8265105201110486532124) (lf 855775192826593318) (lf 12147925139)) (node (lf 12550824099) (lf 900822184887844922) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 1103478675124649996) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 90169080578056) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 116553870213160) (lf 855785090176237624) (lf 1286173)) (node (lf 1414162721943142426) (lf 116556286296128) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099005867797004452) (lf 1103503964563554326) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3260747) (lf 96766418878476) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409359877) (lf 117657073008680) (lf 8191147084731138834454) (lf 1409359877)) (node (lf 810742502000967812) (lf 8265105209906579554348) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333810761) (lf 8486529211176512684116) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080995317913600174) (lf 1103486373450989606) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1302667) (lf 900805692213231644) (lf 792721500716531744) (lf 1302667)) (node (lf 103365905588364) (lf 7379535399074901999670) (lf 103365905588364) (lf 103365905588364)) (node (lf 14430150867) (lf 1080992561886003306) (lf 14430150867) (lf 14430150867)) (node (lf 2007229) (lf 1130534361105285182) (lf 2007229) (lf 2007229))) (node (node (lf 10256777044238822162438) (lf 1080949680932519964) (lf 11811553322) (lf 10256777044238822162438)) (node (lf 9002857885867424759956) (lf 954865383637680186) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025195727) (lf 1130488178797658132) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293473) (lf 8560081958509419560968) (lf 3293473) (lf 3293473))) (node (node (lf 846764701413228692) (lf 109959216431144) (lf 111063425695806) (lf 846764701413228692)) (node (lf 69823350956091) (lf 1080987063388209216) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076870068535266394278) (lf 1130504671874973722) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490133) (lf 130851279847436) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 102263910039610) (lf 122055857782806) (lf 13221798021)) (node (lf 127005875364007) (lf 94566456688684) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918090) (lf 8412724221582542372950) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 138001057775658) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 8412526031313100505116) (lf 130852622024736) (lf 3288473609)) (node (lf 16040468655) (lf 1026920777310011446) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 134699301552136) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 16846225512) (lf 3187075) (lf 3187075))) (node (node (lf 12416376969) (lf 98960341893160) (lf 111056580591658) (lf 12416376969)) (node (lf 135802102669479) (lf 1026922978078392378) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287299617) (lf 16845537300) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 666609716570521612) (lf 3375405) (lf 3375405))) (node (node (lf 10805829783) (lf 1026943867054456872) (lf 130855037943876) (lf 10805829783)) (node (lf 35738356228145) (lf 8456699968) (lf 35738356228145) (lf 35738356228145)) (node (lf 62129454227529) (lf 134700912164896) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391845) (lf 6051252713483388846100) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1138699) (lf 9329115200) (lf 720660608680460314) (lf 1138699)) (node (lf 31338833158153) (lf 1026919677798383668) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388921869) (lf 1008926171352268890) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 16845766704) (lf 2056419) (lf 2056419))) (node (node (lf 5570256915) (lf 1008892084880932892) (lf 7010555471708161441828) (lf 5570256915)) (node (lf 97318457409680) (lf 954863185017077814) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106603593) (lf 137997836812296) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 138003608223832) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 963870381587218472) (lf 107763951239216) (lf 85231410240267290920763402)) (node (lf 66524279136309) (lf 1035937872303685696) (lf 66524279136309) (lf 66524279136309)) (node (lf 15504007331) (lf 134700241076246) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 6125057699778824273932) (lf 3408183) (lf 3408183))) (node (node (lf 10805829789) (lf 8456699944) (lf 127550328864848) (lf 10805829789)) (node (lf 1613893) (lf 8412724213885960978504) (lf 1613893) (lf 1613893)) (node (lf 131957033582792) (lf 1130525562998865952) (lf 131957033582792) (lf 131957033582792)) (node (lf 3342703) (lf 855765298966937620) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 85770966990876) (lf 8191075027137100775446) (lf 1597573)) (node (lf 55528357437477) (lf 918828887084367916) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182341) (lf 8265105231896812109908) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324303) (lf 137999715860516) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7527046280383705464964) (lf 1026943869671735392) (lf 10335485978) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 1008905281033994292) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 8855473108646722584676) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 1103509464403476536) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 981870488727535644) (lf 792724799788285990) (lf 10537312389)) (node (lf 1387139475112869924) (lf 1008908577555349562) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1126021967331803290) (lf 16442818572) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162395) (lf 6789149491433807593480) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 125351036977192) (lf 12348751928) (lf 18143888187405)) (node (lf 1126004373065261210) (lf 1026938369496236096) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 61029942616103) (lf 1103512760656707606) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 7010591487311040937996) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 9060679720) (lf 828744800714293270) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 8412724198492798189612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15570903236) (lf 8855473099850629562452) (lf 15570903236) (lf 15570903236)) (node (lf 62129856913489) (lf 1130514568285077542) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433735) (lf 1035913683047612444) (lf 7010591498306157215776) (lf 1433735)) (node (lf 3288719403) (lf 8264979114614571089974) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 1130480481410842632) (lf 14698602707) (lf 14698602707)) (node (lf 69826438225983) (lf 1130514570298343492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12282159251) (lf 837764092583575592) (lf 101160975794218) (lf 12282159251)) (node (lf 1499191) (lf 8855401027962940342330) (lf 1499191) (lf 1499191)) (node (lf 122610245099679) (lf 1130493676355878932) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162407) (lf 7453313342881852227592) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 963886874261880872) (lf 127556100358206) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 1080989262411497536) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108016365720846502) (lf 16845586458) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227993) (lf 1071933684510752780) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122439) (lf 1053944574500093959) (lf 999881586957221910) (lf 1122439)) (node (lf 1035927981531652230) (lf 8264961099116549947444) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509478091) (lf 1008923972731666518) (lf 129206509478091) (lf 129206509478091)) (node (lf 811059) (lf 138002265882666) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 7527091322972686172188) (lf 1071944679627030560) (lf 5436219409)) (node (lf 1071961176731410598) (lf 100063611715638) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 134154714382484) (lf 1103483072902791176) (lf 134154714382484) (lf 134154714382484)) (node (lf 3252619) (lf 138002265997386) (lf 3252619) (lf 3252619))) (node (node (lf 12416458889) (lf 963869282075574312) (lf 101166881374256) (lf 12416458889)) (node (lf 135802505322663) (lf 8855491099955487916090) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101313184) (lf 134700107235348) (lf 15101313184) (lf 15101313184)) (node (lf 3178801) (lf 8781325796003048243212) (lf 3178801) (lf 3178801))) (node (node (lf 12819095707) (lf 1080989262411497512) (lf 130855440597066) (lf 12819095707)) (node (lf 4362592305) (lf 8265096218100487585864) (lf 4362592305) (lf 4362592305)) (node (lf 57731139051561) (lf 1130504672277626912) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539301) (lf 720657310145576980) (lf 3539301) (lf 3539301)))) (node (node (node (lf 614411) (lf 1080973869248479239) (lf 6789140494130157486106) (lf 614411)) (node (lf 57728186064937) (lf 98964100087860) (lf 57728186064937) (lf 57728186064937)) (node (lf 1495239061920055308) (lf 8855491117547673960538) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859763) (lf 134701986283568) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 85769960554524) (lf 101166076067876) (lf 14161191059)) (node (lf 131953275011216) (lf 981884782378696758) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526426882121) (lf 1103512759717183496) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 138004682096728) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 1080963973643681832) (lf 122057602613296) (lf 85232590957989897410068490)) (node (lf 35737953542185) (lf 963882476215304256) (lf 35737953542185) (lf 35737953542185)) (node (lf 57731139264581) (lf 1130504671606538262) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440955) (lf 738667310608580620) (lf 3440955) (lf 3440955))) (node (node (lf 15100813469) (lf 8633886968994110799916) (lf 15100813469) (lf 15100813469)) (node (lf 55531042086981) (lf 8855464086054305038408) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098570) (lf 1103473179177041956) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424627) (lf 127553281785876) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 286727) (lf 3449251) (lf 6493947550754970746902) (lf 286727)) (node (lf 2617548835) (lf 819749694476828716) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 1080973869785677896) (lf 125907840311491) (lf 125907840311491)) (node (lf 137454927306978) (lf 1130500274499485732) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 42334217805837) (lf 1026937272333533268) (lf 84668301262874) (lf 42334217805837)) (node (lf 89464347826477860678565896) (lf 900818889574252596) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 112713499443340) (lf 119855224127578) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007221) (lf 1103486374658949176) (lf 2007221) (lf 2007221))) (node (node (lf 7748434236364146507923) (lf 8633995046589074866204) (lf 7231979450987862016036) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 1026920779055136822) (lf 12282405043) (lf 12282405043)) (node (lf 12691900407449987498056) (lf 1130488178260787212) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326223) (lf 6051162634893771505672) (lf 3326223) (lf 3326223))) (node (node (lf 120409073901723) (lf 981886979388424232) (lf 1044931877553176624) (lf 120409073901723)) (node (lf 12416639157) (lf 112158642372672) (lf 12416639157) (lf 12416639157)) (node (lf 1603336999258325028) (lf 16442900502) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277119) (lf 747674509863337996) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597579) (lf 94560953106443) (lf 10066673686) (lf 1597579)) (node (lf 99517413499043) (lf 1026915279751872556) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 963886876946251860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192090855) (lf 1130534359360454692) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385055) (lf 131950456012912) (lf 1044919782925271066) (lf 385055)) (node (lf 1351106279510409228) (lf 1035926878395613236) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901350691461298487312) (lf 1080989263351119972) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8120901689) (lf 134702925742142) (lf 8120901689) (lf 8120901689))) (node (node (lf 14295670933) (lf 1008892086894460956) (lf 7453313359374526644262) (lf 14295670933)) (node (lf 101716973740181) (lf 102262634971194) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701915) (lf 134699570364428) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375389) (lf 8781397851398063046664) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397517) (lf 8456241192) (lf 999900278654894136) (lf 88521223397517)) (node (lf 12685107357) (lf 1008926169741606976) (lf 12685107357) (lf 12685107357)) (node (lf 128108608643239) (lf 1130493676758532122) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260753) (lf 104463000387596) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074084997) (lf 918828891312324652) (lf 855766398478565398) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 1026915281496997932) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1053958869493825620) (lf 1663051) (lf 1663051)) (node (lf 7583965233) (lf 1130525563401519142) (lf 7583965233) (lf 7583965233))) (node (node (lf 7600842271574581133446) (lf 774704902110019612) (lf 8191210140623480274976) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 837769594705231926) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 1130488177992351752) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040449) (lf 2007120) (lf 1040449) (lf 1040449))) (node (node (lf 118209782145171) (lf 1008900880973791272) (lf 104458973855786) (lf 118209782145171)) (node (lf 34638307581975) (lf 8634058113476532584506) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926440472734) (lf 1130500273425743892) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522857) (lf 9127460872) (lf 3522857) (lf 3522857))) (node (node (lf 2080595991) (lf 116556286296104) (lf 1044939574134571070) (lf 2080595991)) (node (lf 105015911309471) (lf 126451891093568) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273498665) (lf 1130525562596212762) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490139) (lf 675621313871790100) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740061023700435124228) (lf 112159514787904) (lf 1071939182068957206) (lf 9740061023700435124228)) (node (lf 57727649128487) (lf 837768494790950964) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043708269824413548682) (lf 1035945570495938646) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 138003608223786) (lf 2007267) (lf 2007267))) (node (node (lf 11879456905) (lf 7527109337371195686940) (lf 91270471270436) (lf 11879456905)) (node (lf 62126769446953) (lf 900819989488533558) (lf 62126769446953) (lf 62126769446953)) (node (lf 135254830145746) (lf 1130511267736879112) (lf 135254830145746) (lf 135254830145746)) (node (lf 3178761) (lf 16845045840) (lf 3178761) (lf 3178761))) (node (node (lf 101165808402568) (lf 1053941275965161512) (lf 8781478938181588418608) (lf 101165808402568)) (node (lf 9076653869361651925142) (lf 102263038083130) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 1130488178931875862) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 693631313797922828) (lf 3375413) (lf 3375413))) (node (node (lf 8191210140627843104918) (lf 126451891093544) (lf 15570108504) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 8043744296414825070664) (lf 5033730115) (lf 5033730115)) (node (lf 108807751488355205487820872) (lf 16845635616) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3228009) (lf 9932455956) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 8781343815899115896854) (lf 286739)) (node (lf 12013838499) (lf 837764092986343468) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 981896877006602316) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129856929895) (lf 1103489671851704356) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017453136398098442) (lf 116557561708628) (lf 828746999737548826) (lf 81000834017453136398098442)) (node (lf 58827831894059) (lf 954862085102796852) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 8855473106447699329120) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 16845832248) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931262867980292) (lf 8412670146501176623132) (lf 130852890460196) (lf 10182836931262867980292)) (node (lf 12550856883) (lf 1053942376819408950) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275482) (lf 1130494775330652172) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277077) (lf 675614716802023432) (lf 3277077) (lf 3277077))) (node (node (lf 8043618172539944263818) (lf 102263037575208) (lf 104465953177656) (lf 8043618172539944263818)) (node (lf 32439015923739) (lf 1026937269984591936) (lf 32439015923739) (lf 32439015923739)) (node (lf 125909316706469) (lf 137998776270870) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162443) (lf 909804095509184524) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 116557292929064) (lf 96767089967126) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 900814491527741484) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 8855446078252865290324) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192058031) (lf 1130500274633703462) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302673) (lf 774704900767809564) (lf 87966299275296) (lf 1302673)) (node (lf 103915460010125) (lf 1080962875072053300) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 1080990362862747750) (lf 5839167571) (lf 5839167571)) (node (lf 2056411) (lf 1103503967247908926) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 1053928082765594652) (lf 909818390100131878) (lf 1237015)) (node (lf 101716973625493) (lf 8043699252721969889338) (lf 101716973625493) (lf 101716973625493)) (node (lf 105784551419033653416149022) (lf 1103464382010146836) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 96766150443016) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 1026930672914726952) (lf 8781650079365475319864) (lf 88521223348365)) (node (lf 851282596235411612) (lf 119854821228608) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 131407143526567) (lf 137999044395034) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 9395896332) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 98965375664180) (lf 882787995705966614) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1053936879261270060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 8855419057754612645974) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175186096) (lf 134701985955882) (lf 16175186096) (lf 16175186096))) (node (node (lf 3288473613) (lf 774704905868115996) (lf 10738139168) (lf 3288473613)) (node (lf 7449600047) (lf 963870381587300406) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522515988) (lf 1130493675550572552) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 925793) (lf 16443490398) (lf 925793) (lf 925793))) (node (node (lf 12416376981) (lf 94566053412904) (lf 720938) (lf 12416376981)) (node (lf 105015777091735) (lf 1008908579166224442) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690018337) (lf 1130507970007253012) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 6051198665889813790732) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 1080981565829988392) (lf 8781650082664010203198) (lf 6375596055)) (node (lf 105015844126878) (lf 128651317035072) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500754985) (lf 1130493677161185312) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342687) (lf 84672327663636) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13490004101) (lf 131948912050187) (lf 7010483408616565243930) (lf 13490004101)) (node (lf 31339370061861) (lf 963869282075672628) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634058124478159274122) (lf 117656200872022) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023651) (lf 1130504673351368752) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 900805692213428252) (lf 882795691481841700) (lf 1812111379)) (node (lf 91882494649641645491159056) (lf 918834387998048310) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135254830145686) (lf 134699301863432) (lf 135254830145686) (lf 135254830145686)) (node (lf 3293449) (lf 138004279394384) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 837769590141796392) (lf 8191210149419573297200) (lf 50031738724379)) (node (lf 1515577) (lf 981894675969933376) (lf 1515577) (lf 1515577)) (node (lf 15369789603) (lf 1130493676490096662) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 87970325725196) (lf 3506485) (lf 3506485))) (node (node (lf 10625756950164884652048) (lf 128651317035048) (lf 130857453863016) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 963880279876485192) (lf 14161633475) (lf 14161633475)) (node (lf 132506789388489) (lf 134700912541728) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457387) (lf 8560081965106489327636) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 87970996813846) (lf 1138821)) (node (lf 1017911383462019235) (lf 837764096744439852) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 125908377247941) (lf 1035940072535146572) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574799) (lf 134701180911652) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552966797) (lf 117657073287254) (lf 107762474844186) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 981883682867068980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 1080987063925211232) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 134702523154488) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 963856090218020892) (lf 6789194543922755797030) (lf 14295408787)) (node (lf 12550824083) (lf 954865381221597242) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 1130500272888872972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 738665111585325064) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 117653516058664) (lf 8781505964177399201848) (lf 18143888236565)) (node (lf 103916399648923) (lf 116556688949312) (lf 103916399648923) (lf 103916399648923)) (node (lf 1099004218327990436) (lf 1130525562327777302) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342667) (lf 792710506137124876) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 123154362794024) (lf 8781442895090918227990) (lf 2483101701)) (node (lf 1026919682631049378) (lf 8634058105779951190060) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852041) (lf 8855464092651374805076) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317645164718) (lf 1130507971215212582) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433739) (lf 963856087935942684) (lf 792721501253402656) (lf 1433739)) (node (lf 103365704188044) (lf 7527109351664846848054) (lf 103365704188044) (lf 103365704188044)) (node (lf 14698586323) (lf 128651317149802) (lf 14698586323) (lf 14698586323)) (node (lf 16779215036) (lf 16443277380) (lf 16779215036) (lf 16779215036))) (node (node (lf 10256777044239291965446) (lf 85770363666460) (lf 96762929217578) (lf 10256777044239291965446)) (node (lf 9002839869819446395028) (lf 954865384040333370) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025195679) (lf 1103469879568367636) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326241) (lf 8781442887394336833544) (lf 3326241) (lf 3326241))) (node (node (lf 846764701413228684) (lf 109959619084328) (lf 12751339582) (lf 846764701413228684)) (node (lf 69823350956087) (lf 123153356161088) (lf 69823350956087) (lf 69823350956087)) (node (lf 1071984270166999206) (lf 1103486372645683226) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539285) (lf 8560199054298754662412) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 981886982408585274) (lf 127553416003606) (lf 73735)) (node (lf 819750800901554310) (lf 6863008549512073887796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 8634085150467459645526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 138001460477994) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 810733702887145500) (lf 87966836457504) (lf 5435957257)) (node (lf 12819226791) (lf 1035927976698970166) (lf 12819226791) (lf 12819226791)) (node (lf 134154714497220) (lf 137997836435464) (lf 134154714497220) (lf 134154714497220)) (node (lf 3195139) (lf 16443621486) (lf 3195139) (lf 3195139))) (node (node (lf 10805747849) (lf 900818886352863272) (lf 5906235434) (lf 10805747849)) (node (lf 105015642841255) (lf 8855473085556978401338) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843422) (lf 1130514567077117972) (lf 1843422) (lf 1843422)) (node (lf 3440941) (lf 6493929530858903093260) (lf 3440941) (lf 3440941))) (node (node (lf 12819112095) (lf 1035951066443415592) (lf 13556645962) (lf 12819112095)) (node (lf 35738356228129) (lf 8855355999663247949896) (lf 35738356228129) (lf 35738356228129)) (node (lf 62129454227497) (lf 137999447048224) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424613) (lf 6789122476433113088020) (lf 3424613) (lf 3424613)))) (node (node (node (lf 106507) (lf 9060728896) (lf 8191075029336124031002) (lf 106507)) (node (lf 57728185999397) (lf 1035926877187342388) (lf 57728185999397) (lf 57728185999397)) (node (lf 42336231399437) (lf 1008926171754922074) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 1130514568956166192) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 1026906483658850332) (lf 96768029491236) (lf 10134659219)) (node (lf 131953275027628) (lf 8265105215404137693238) (lf 131953275027628) (lf 131953275027628)) (node (lf 66526426882133) (lf 1103503963624030216) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 134705744511064) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 981884780365135912) (lf 882802289357127728) (lf 85232590831888008332066826)) (node (lf 35737953558569) (lf 1080973869248479296) (lf 35737953558569) (lf 35737953558569)) (node (lf 15772442819) (lf 137998775959574) (lf 15772442819) (lf 15772442819)) (node (lf 3227961) (lf 6789140486433576091660) (lf 3227961) (lf 3227961))) (node (node (lf 123705863954589) (lf 6715425585324827770924) (lf 130849266401360) (lf 123705863954589)) (node (lf 46734412161093) (lf 1008916275747618888) (lf 46734412161093) (lf 46734412161093)) (node (lf 131957033566408) (lf 1103509462792863776) (lf 131957033566408) (lf 131957033566408)) (node (lf 3482023) (lf 107762072190996) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 774704907143184412) (lf 8781370837496880168982) (lf 1204359)) (node (lf 55528894308389) (lf 954857684640202796) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172896167502018) (lf 8412679184486756958292) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826438291535) (lf 1130525563267301412) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7527046286980976582794) (lf 125353654681700) (lf 122056126218266) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 8855464075059188760628) (lf 24741897609229) (lf 24741897609229)) (node (lf 130856783569098) (lf 1035953266674679908) (lf 130856783569098) (lf 130856783569098)) (node (lf 16577781943) (lf 1130534360702631992) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147990677) (lf 981870489130188828) (lf 8560081975002093977638) (lf 12147990677)) (node (lf 1387139475112869908) (lf 1026922976333267002) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1126020317460381850) (lf 16845471756) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195163) (lf 91268592222216) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305635348) (lf 126450682822696) (lf 127555697705016) (lf 1279039888305635348)) (node (lf 1126003273486450842) (lf 1035945568885194816) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13208400242012188368994) (lf 1130534358420930582) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3490125) (lf 7453313345080875483148) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 9329115176) (lf 8191183113528157863958) (lf 2483200005)) (node (lf 1026919682631049348) (lf 1008900882584829996) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13490487432) (lf 1035944470581657684) (lf 13490487432) (lf 13490487432)) (node (lf 62129856913457) (lf 134701315129382) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695879) (lf 1080949679992406044) (lf 828750298272432160) (lf 1695879)) (node (lf 3288719399) (lf 8412553067204515938358) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 1103463281693196296) (lf 14430134467) (lf 14430134467)) (node (lf 14093884494345342271550) (lf 134703328395332) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14429642899) (lf 94562295316520) (lf 999900278654697514) (lf 14429642899)) (node (lf 34638441930791) (lf 963872582892437562) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008928926708973774) (lf 1103473178103300116) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227943) (lf 8560117987306438590472) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 1008922871206674472) (lf 130854635290686) (lf 2214846491)) (node (lf 96114251527134608856825886) (lf 125352379449408) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1908841) (lf 1130514567479771162) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 1044912086343942156) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 1053944576715079738) (lf 1044917583902015510) (lf 1237127)) (node (lf 26940786663461) (lf 8412535051706494795828) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 8855464093750886432854) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 16442327082) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 8264961085922410414108) (lf 999887084515426336) (lf 9731940489)) (node (lf 1450033) (lf 100064014368822) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1130504670667014152) (lf 1761367) (lf 1761367)) (node (lf 3285391) (lf 1130525565817438282) (lf 3285391) (lf 3285391))) (node (node (lf 828750302433935496) (lf 981883680853491752) (lf 7453313364872084783152) (lf 828750302433935496)) (node (lf 135802505322647) (lf 1053944575440011322) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843360) (lf 137998642118676) (lf 1843360) (lf 1843360)) (node (lf 3211569) (lf 6051225687487578062860) (lf 3211569) (lf 3211569))) (node (node (lf 14966579355) (lf 125352379449384) (lf 720976) (lf 14966579355)) (node (lf 4362592289) (lf 8412670170690432434248) (lf 4362592289) (lf 4362592289)) (node (lf 66528037642313) (lf 1103486373048336416) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359079) (lf 6125057704176870785044) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1155211) (lf 109960223457352) (lf 738675006653104154) (lf 1155211)) (node (lf 57727649128457) (lf 98964502741044) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713566560397) (lf 1053962167626055770) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 138000521166896) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 85770363207708) (lf 828752496758816804) (lf 10403111059)) (node (lf 1466419) (lf 981884782781349942) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 1130534357481406472) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 1130531064717836382) (lf 3211535) (lf 3211535))) (node (node (lf 87421711769747) (lf 100063611633704) (lf 127555160834096) (lf 87421711769747)) (node (lf 66524816023605) (lf 1008918473160097856) (lf 66524816023605) (lf 66524816023605)) (node (lf 57731139018789) (lf 1103486372377247766) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 8560027917512914272268) (lf 3473723) (lf 3473723))) (node (node (lf 123705863938193) (lf 8855247897879028072492) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713432342723) (lf 1026930674257133640) (lf 112713432342723) (lf 112713432342723)) (node (lf 1630363545429098538) (lf 1130494776941264932) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506547) (lf 130851816718356) (lf 3506547) (lf 3506547)))))))
set_option maxRecDepth 524288 in
private def p35902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2640ca81b5022600bc1ff85970b6617b498189ff05360a2497f8dd893ff1ab4520821f140627f430889fe85130a6c6ec8d791d06125c1444a418d5a2904523861114854c0e6da826f1b614c067038d6f1b4e373c70f80d9092e4abc03f8195032e02640258d3c90873b6403f9263059201ec0eb81dd03c207940de80af0d660ac44218dd91b6235e474184972506336c0218099032a4abc97fc0db1cf54abe02c92aea507016401b80d300ce02ac94186e690873b6416b828b24c608240eb81e103ca06f435982b100c20a6c3ca884325cf036406e8dec9087379c164807b25ce1d7436a86fd0e920a4c97d83e1108628b430e80aaa5f735f474d8059092e02aa973c2c905d20bac1f086411d29498e0eb81dd03c207940de86b11ca236bc6bb8e671bae0b0c03c80f100b2125c06c89e381561c0436e871525ce0f2a4c4c2d700c21e561a6825685171acc03f82b11db21abc356801b005200b4953898925c602bc06181bd03ca075c04e809908de06d42388195051607844f1428b80524a9c10286b3056201ec164926300b21e5497d8db11d0639dc07884970a1617ec22a828b02ed4bf63f88722a5f709c4137829b25f23a440ad8ceca5f30b2403d86af0d5a12542fd8a3705261d2c36c86ff015603646d1850b1be91e567038da71b9e387c70a80f101b21e5297ad2f519b609d473752f584e209bc66f52638d660b5c15886b113de0f4c1a6835b1afa35e41378d6e93df00a4953802d0d5e1ab406181e503c211bc6bc8d6f1ace362c6cb829b0bf6142c51b49e3a5ea35da4c4c01b0d660b5c03f82b11db21ac41e6835b04a6252c4f189891aee4bdc04e847124c627ba97bc6b1015e0f3a4f7c07f005a1abc356846f00524a9c16b8daf038e006c0308099018e06540f281d725e9278e35689e313de185432789ea93131ac4146898f0c3226224a5c6ad129a254430c894aa5eb375c7288daf1cce397406c82c300f203c43cac4970a161e52979c21f18a94bc6358834d07954bbe2658c1ca5034a046fd52ed8e821b7e36f871702614bae15f805b0d6202ac38086dd07961cfc19e8246a5d30cf41e552e7867a04c294fd29f0e794b960a68d62a5c71ac495c52e1838e04c296fc2d706d14b760d392b6a5b700d403352d9901e1cf296bc8110e3d4b5635982b4a5a71ac493752d19dc64b3e2468ef0a59b03141e752cb90221bfa3cac1770e3e1c8c36c86df0dfe1e54055800908a14b260eb92c78d624ab616983ce85171c8c3f88794851303c402c807b0d621abc35692ad01560a241458b6102ea2d1c38e8527258b1b54961c72d03dd4ab6078805925594b0603d82bd07c2036495fc1ed257b02ac941872ca57705340da52b985ae0f3a95bc6b10d5e4ad6040818ea4ff49fc0cc807f1a594ace35892b183ae0f3a957c0f101564ab637e86ff0e021b5436c86dd0e5a1c7c38a81ef02ee149409952ab8d620f3a954c04d00fe1acc06f8235013200a40ad81b5254f077493452a58e2e1fc43a052a38262019c950c711253f203c373529d870e0f3294dc1ed021e1cbc94cc8110e154a5e40b87f8903f066440f52278106489a111c31b007e088a94ac7190416091c949c6e10e851fae40987eaa5231d0c05586e10e094a2635886af251108de11b801b047d4a3e358928d869e0f2a945c20b048d4a2607f8192a50f0ba4942c0ab0eba4a0e40786fca503036c778527f832a065c0cc8d631a5a49f6025809892871abc33b866d12a2251429584eb128549ee3589279815e02c41e9527780c20b5c93ac20d04ad49ce03082d7041a0962938c5230ab549be05780b1079d49b63668a2ca4d700740168234a4d31ac435792678102064a1e6c6b107970f3406083caa4cb1ac435682db0c72498e06183cea4c31a1420584d6a4a7494c3bc480b8426085434046e38dc6202a92fc14506d149760b7819ea4b720143b4c8130ed14966343925889c71a5c2715259860e0cd292bc211005d1dce40b8772a4ab1a1425a812109b1494e40b8766a4a31a1418481270669493e25884ce8ffb1ff433047c78e521ec640387b08f7f1efc40b87268dcb1b943df850c8f031f1c3e88780a49b1eb4925c8170f7d492607482f4a48f08042af52458a1e19843e188070ff9490e27187ad0f73205c3dc439d8d620e72920c7290ed7201c3b5523f88c6120291ec4f5247712bc2665239803200ac2105237a19e10d4866523585d648ce39e880f0eb90e7e35883a5073d48c6358839ea45f1fc438b522d87460c24199522b817202fc0174211841e0844340522981061ab467c9227893211ba912c64b0ca60b54911c49d018d488607e84c6a43f1234253521d94560e94593521b8d5a1ac45b0521980ba039c039521780ba10ec039521581d20bea909c80f0f41484608a8227005d13be277867109d1150e676850b19f114fe2a180c30a7d483e119822b005d1f5640987d4a41b19dc33486b6a41719fc33881db03ba0d9a904c44b0a21205640b8814a40f04140c64c2f8cf619c42dc85b305b2095a611cc23185e13dc62c4c2389f614046115205897212ec0175203845e25a2900c30507660e428ffd1ff09f613f45b851ff96da14145cd4979a3fe0de41c1897909f625d28ffd1ff06f62b3c27d8ad2a3ff265c27d899a92fb0de41c1897ca3fb2e8c5db84f916f147ee12283770505) (ReplayFast.packedGroup 6 0x359c0df8d6a91933b6436f86d5037a090433a866d0dba252c0df88c91995252e12086750cda232466348cb837a375c0df81c11b5e1b746bb46d58dbe02940518ed9251e4acc05b80c5108227fc66b82650da9210612086750cda17ec42088c984ca252a420c1bd0d5e1ab46628ced038e11bc663802b24d11b7e76c82bf00b64a3c936928926b2099436f815d02b2331466b8cc100f6082c07681310e2e1fc4520861e8dbf4d641328ceb26b2097c973928924da3b6494782bf00b6056c4208e031ade34f403d820b01da1b7c30f4841a512232403d80771082344c1c392a891934b9c9448ed9251e0afc02d88c91aee231c09887170fe21c0c46580aa9193011c332867702b613649a0935904ce4b9c944926d1db24a3c15f805b0d661abc358820b07960e1c954823f046a06ec01280290322187c3f8871726ba366c6c98d310b2236142658d05033a23229aec13101e203b469a461f80b61c0c3a080ab0c3e093a9a0d35904be4b9c132928905be4a3c02d86b30d5e1ac46b58dd719964d046e7807b02b634e407683cb02620e1c38892a9046a203c68481bb004a00a4379803b032202240cd8da2a6b703646f653599db209049abc6750cda252e2de894aa6930a4c965c0ab25961d2a3a4c80f0e9149b69368a549a1b4d246868d12a6ab1244764535384164baa9a8d28b1cb54d3e400873ea69b03540678cbca697097c1328ccea6930a8414e8e02a6831acc00c8043008e011495392d51a1206dc6e78d391b46066c150825f115d4b6e398928d90021baa526c05b04ca4b6a4f1c6b1251a0a249a093391db21abc3568d7313c606f40e081c71ba636ac959808124d24b74062802b25aa343c3278e411c5611bc14e86411c7a17ec526534180f638aa99cc0d92682374a4f1c2891ae64ce402c8ed9268a0b0c35889e2a68f06540f65345892239029a1c05901564c2c09c534181aa0574669533981d603c499c533f81ba02aa99ec31d24a60e4a3bcc8170ef14cee1f48488a6734a9c6d5533781b20354665475f979a1b045e746d982ba335a36ac1dd24d203e46a292b7032a016c16186b10d5a4b741e58d13067a00ec04486f30dea1b5436c873d0ebe0934175860f0c2a293a99ac1c1038e368a686c29b1a194cce40886f4a50b4a141755331867a4a2a997c583252f198494b87d2a65b013404c52bba5764c92995c8110e954ca671e8ced262e035491a53278dfa203c379532580fe010c04c52bb8d66054495d5323892a3b12990c70101554c7e02d8e3aa63712642a4531784160922988c6b10cf219b497dc36907954a2635892e894a74b746ec46dd81024a221f1c6ad1492293430c8a5285130a2416b8ed90d620f8c68992b10db927be02c93069197124473048c781d603c49538dae8dbb3944067807705860b5c3588dd707960f3c1ad81bd03ca07746bb8e6713de36ba1f1ced905120f8c96a82d70d661ac403d82c911964c5c1e583cf067a0d6c0de81e503ba06dc98d829d2622125c97d80cf053a1b746b58d6707c2231a988cdf51b8e4c44463c199118d1b7602c82c900f602ac38086dd0e2a016498ec13101e236f298dcd091a0a34a468380d900b24c6624b92f8a62f0b5c959498b93d60a344c5531580ce000c09847658eca02aa465ced905120b5c3588d172562232a97cc0f1260d4bde36e87150261381e02c813091970b2403d82d70d6237641e583cf019a0d6c0de81e503ba35e474189ef1b610f8e96a82d700c21acc35886af0d5a0d3495983d304ae02d406181bd03ca07740168205041a06dc23783e325ee37646d88d171c0e39447418e770332142c14f88caa5ef0164931879525ee4be414d829d1a194bde1618de91a4236fc76f80d913df066424b92ae8f2b1acc0db86af1a26380c6d78dd71cba399c15081990a16232a1f1c1e1016a27bc6bb428985ae0184144820d0f2a0a2416b8ed90d624bdc97181bd03ca07840ee81d707960cf41f15309a61602aa983d30701554c164008714a6031ab497fcbd3179618645e243e3a602498c106804d00c2096497f9309260a4c542f4823905324c5c97d8ed1092e016416192632632332c06a83e3250d4c6606c83e1250d4c5e6b58d7d1b2e03641f0849725e94c5698793139bce0f8474753119bea0f8474d530f8d5a26844d3861113454c2633a866d0b66013403092fb00e610ac106807f0bd608e411d81630532047c04d847126114c362f6864ca5f70b0c6be8ddd1b6a016407880d902624bec985c71510021c02980c07f24c60834026806104b24bfc982930100e610ac2f582390476058c14c811f013611c474793099b7a362402c80f102621c4438a86d50dba1d743d08701261237d46f88ded092e153406e84a2a6130b0c06c83e105da02ac32084971dd54c06931930119d6016416180d504f636d497d80f1260f1b7c38153058cea19b42d952ffa4c637646d88e511af23a0c164805901e2125c09887150dba1c0497f80aaa607035c73d47658e0a0bb4370c6e10ec94c066be827b19894bd6161928700b23622931c07900f636ba520c0dd01aa33c2144c2d70d620a241e749ff9b5e071c6bb484380fe06bc93e428b901e1c42144c28b0d660b5c03f82b100c23b6433c86750cda199405781bd03ca07840ee81d724c601ec16493011086095c12c834d06664bd40218073013a)) (q (ReplayFast.packedGroup 6 0x4e7e165938f13c6074c0ef81bd0186030402b86ad27121fc438b87330f0e0f049c88df51bf21af49b98dfaa72306f405a80570d5e1ac49c8539da71e278c0e981dd037a030c06080b500ae1abc3588de101a6395c9c487f10e2e1ccc9c8c13103da03ac9c8538fa71e4e529cdce0d1d664e6672b80c3015e030405a86af0d5a0bec93e86491d6a17ec752939788d64cec23753958dba36229c7c347271d4e4e1628e56a72306540c8538f83ba3a8a9c6c49301554e2e2478ec8a7130b14105807b0d5a1c0c3a080ab049e166c30d93878c723b629c2c0f1038e01ec1c68347270705d49ac9381a60a1c82511ca2316454dfe3e68750a6fb192431953758d5a082c9be83bd07820e3435e8dc926ea372a9bec6ad0f0a1e2440087cd0e7e1c1412780ab0b36125c76c937b85aa18e29bbd3771b954de62378e14a6ef0e34736537585aa4dce3248634a4b7496c4ff5327a64e02aa909c0ab0952484c37e537185aa192a385c70b021d4dbe35786b126ba04c404080eb03214db60de92b712954dae728838d1ce14da607182f4a5b74b6c0f64989841a26229b3c6c1194d4d961068234a6c70e340ba536180ae032c044806926bf4a3437b535981e204c29abc38d05214cf6074933ca6831ac49a0534b80c234d29a0c1dd25594cf60e99269003e00a436e80810cf219b4964836d05a20964063932d05f54cd603d82909a7b34f4055532d8c5a192a0c7c0810d661abc35882d105ea02bc071818f24d203e40dd52eb85a20bd23bdc8130ef54b9e02b80d3038207b409892a9a60a1cc294ec7f10e9d4a2635792349a5719b435686771a551bee3a887cd0df5369e6d3927d81c60aac17a52358abe14fa914c0d71b853bd603f8ef4a4371acc0da86ad114a24bc08c8ef581c60aac9964e49a59236c2555caa90d822aaa6cdc3b50da9361616882569adf19b433b84e69acf006402181bb032134f63f887028dc71b8c3da4d3585a249d2681c2711b4d339e0fe855e93c7339c68186ad13c534ae2a784e10a4613ac2ac8c568f83204c3e04d0399ce1ab45e74ce78d9a1ab465ac6c7196d2c3e38280aa95b336e436e8d808f5f204c3d74a4f86060c7a51bc3030725288e35686b1146e288c90d4a418d5a1ac45204a498c822d72520ca37164528ee02d928b1b5d28de3568a3707660ee45e74a378d5a2c3c1da8ad894470edc5614a198d9232d24ffc303063927f607c819293c71b045e649458d9a32da36ec1db0db924e604086af0d6224e24a0c0810d5e1ac401980351a36353c49cc0f903560642464c30507720e4a421c0e110851c2e38588110dd1029616f88c91db20a24052935687c736bc2fd8dbe814b0b7c46482891db219d433680a504c6193c1f18e40814b0b7c46482891db2029416f86750cda193c74a83e38c8216f41f148c98d620b6c46483ce8a87150c66348d18d5a1274329863491930b6c052866d0d5a19dc06181e103ca075c31c93110b5613c498986af145a24fc5118a210a56209e74d827d1dfd1e5624e8544847f037c992417f81f24a9a052c2df014a278c16d92b30d661ab495580c303ba07840f2863902fe06d4090811d0ab208fc4a0894f1286251c2808ef4847f056c16f89e305b61ab495580c30c721e5411f827119f616ac669423f85b61ab495580c30c6a18e494e88271bfe39242f4823e904f0b6c35692ab018618e405d834d0b56095c1068e228f2b09cc13f8cd3199e083436f417f8f2a030c05780b502fe056c36d8827119206646e98ccb1bea16ac4a1827f1bf123266d58cc71b8e16ac4a1827f1b91209e6878cbd1a5216ac4a1827f1a551b6e05780b524f905fe35786ad0232026404f801d009e11bc2404119823205fc68181971a0d05fe0ce81991a69046669c8da303363422052c36f0d66199433b80a505b64acc36d811902b6136494e92ab015e07740da93250f2a05fc06780d91a1105fe1d886af0d6205fc12f88d11472285c4648a0082ff209c4a0817f127204346a248d18d5e1ac412f86c1143228ec50188c982de1b523cac8d10d82233a08cc11900324a9c93180a50db60b6c95986b10f29046605286db05b64acc3588119254e498c3cac3cf266e1e541328cea8f2b07940f0817f1286399a0bfc2db057e016c356820b25d6122c31c86350b3618ec91a93168233029416d92b3266e1b6c15f824100b61abc33c86ad0cee00a4011802b119202bc06181e103ca18e431a846f0b3618ec08c81dd0132498c08386df269605fc3ca46df865e08d20bfc6af0d5a25144a69285089a4ca208cc02300561abc35680c308de00a415f824100b619e433b817f24c6041c08c8235269625144a69285089a1b7a464c0a510830b6c95546dfa652397236dc0a505b61ac40de83ce814b0b7c0528ed9048219d4336926d0c2218642de864f149114b66f481c11b15029605286df037a1abc35686b1146e253450a825f02e214b40ae8155129514b635886ad142a0dbc1d886b30cca19e49348029003203e4296833913fa1b56181933c8a5b1ac411a83870795029636f80a5037a0afc02d86af0d5a1ac436a8a37129a2854527826504ce4d2c0b8852d19ae33ec663820b24d20a4c0148019005603ac07c874d047248a466088010b2233b436d8ce707ce010400a46d58dbe06f476c86b10daa232c464894b01024b34420494ba66a) (q (ReplayFast.packedGroup 6 0x4c460068dab01a606f402b9310a63b00346d580d3037a015c0cc9311a6220e34715531181e201e46d3817492831ac436f833d0796388c4a0523589be48d2976c20b1cad388e1a38ea29b4f1abc390871f1002204438a872f026607bc26f854b0a7d250635886df067a0f2c06981e9001a06f402b86b31b5638dc03c80f107660edc4a08195036a05d409087210e3e2cdc722880110221c54397813309e607ba4a0c1e90d6223b40f5855f16a11b7e36f8e3b0497034c00681bd018602bc06080b50d5e1ab44a08931049636c44f18daf058a25dc13682fb1b9219246e5939707c5092e0de8931049639d2498c0d304ca0afc4bb424b80ae06f49ac87170fe21d04388880f0dce1bcc4a080d3018603043568da7126225dc12580669c2b166c31c493181a602bc060805704da0bd417d82991c2a24c41668e6d0c9239a270ac079000a344c0cc808892631c0c03c81bd01561d0406180c10d5e1ab4358824f0b3618e4736861b0c3e32045b0816f1261369e02b81bd26b21c5c3f8874f00f2034c06180af0182082c16282f505324e24149494181a606f405780c100ae250403c93590e221c5c40787f10dce1c0c3a0874f1b4e0994130826d1cea0bd417d927d0532380c711820b058a192414980ab049e186c71346df83d2003435981b71c76250403c86b303d200340db8057037a25049ac8711101e1b9c38b87f10e82369c13082650e2a200439080f1032a1b7c0bb81750a16385474181e526d53856060927d1c3e380c0f293851c19369e06981bd0186030402b86ad12ee019c162824b859a0014125859b0c7239b24a0c0d3001a06f44a08977058a36ba4a0c00d018209941308da68dbf00340de80570dbe1fc438b931c8dbf1acc0f4800d036e0654069812f037a030402b86ed1282019c13282611b4e1b7c07893829b4f369c6d849418e821acc0f4800d036e030c05a86af0d5a00e44a0846b08fe3ae24a0c037000a030470a92ed04ca2502976c0d3037a030c06080570d5a25dc12582cd0b364e1a36fc6b3001a06dc0da80c100ae019c13282610dbe38544a0d27d1ced1b7e02580c3018202d435786ad08d611bc7098097005a49f436f931126d5003600693b325da4e2c4a052ed80f6396a4a0ce5b277a4e6c9ca81dd037a015c9768003128204c41639308a5db4ef49cd939503ba06f405a80570d5e1ac4976819101d604c438b87f10e064eda976c1d300c64eec97681dd27764efc0ca93b327364e544f181d3037a015c05586fd0e021c0c9c8880f10021fc49dc872d0e2a1e1c14e828d026e376473881ef0a520f0a9dfc2c7057a39c29ddc19503ba06f402b93bb277a4edc9c8d39b272a074c0de80570dfa1c0440788010e5a1c5409880ed277e4e4436981eea77f342449c8d38a77b074c9d053bb832a074c9dc8299031d4ee606581dd037a015c04486f510221bfc9dbc0ab276b0b1c75153b383be3b429cdc1df1da24e6c006c00d1c754e6e9c5939aa7630b3c73653af9cae0d0472a53ad87b60bba9d4cea506823a429d3d2751c054e6e9cd833d0186030405d80b50d5e1ab412b802d08de3b129cdc9e327364e962fd8e5aa4eb030405d9274a7370cf406080bb27364e9493a8e12a74b4e540e981dd037a01f47518de71cb60b1c941539b818202ec12b820d1db24e3e57f8e1304f23b5298ac55309512bfe06180c10d5a16ac31c400da72a074c031800d15fe4bb606993371bb12bfe006938f0dba077433c866d04820db44f181d303be06f406180c100ae2bfc1328e711d06376472893890fe21c5c39993a527564e4257fd38f037a2bfc1658976a5474a2c6eb497780ae4bb43e68743048e003c00292a2801b4e3c0ef81bd00ae4e6c57f82cb12ee003497687cd0e864a2c73352ed80ae1bbc38c931492ef4e6c57f82cb271e074c0de805701a6032c68489391a72375c07692ed251500369cd8aff05964e3c0de80c30182015c35689770fe21c0c3a08247049a00342cd80ab0c724e8e24b8ed892ef4e6c57f938f0dba077433c866d04820db44bb93a5130219b412081d30186030433a86ad0d7a37ec9cfc6390c6a4e7632485b892ef4e6c9c786dd03ba19e4336824106da1abc4bb4affa71e1b740ee86790cda09041b681d303be06f405a80570d5e1ac44a08de11d62034c03386e70dd61bb440788010fe21c4439893a5026204dc57f80eb0a524e8a9cdc9e303ba0984136939b273a030405782fb03a6098413693a1271e1b740ee86790cda09041b689e303be06f40618057273e4e243f893ab275a4ea49d3927d1c3d4eb60e981df1bf24e9478086491dfd37e66fc86491bf54eae35786b115fe0ed455d53a980ae074c13693a113c6030406181bd03be4e3c36e81dd0cf219b4120836d015e0bec9cf93890fe202d435786ad0bf64e9c9cb8edea74f4e3c36e81dd0cf219b4120836d03a61abc35e8aff1bce4e963998717037a02d402b86af0d6204c409b80eb0a4a4e8e0c8819503dd4e7e6eb8e67274a39a29cec0c1015e0bec0e9826104da4e849c786dd03ba19e4336824106da077c02b86b115662b7c9ce83bb273e375c9d18e1f1c461af43248e26a747074c0ef8e671cd24e8c9d2c6491cda39842ad86bd0aa62c0a9d1c1bd018602bc06086ad05f218d41558e6d1a26125c35e807701560f0438187f10f0d4e8606980d71bd9) (ReplayFast.packedGroup 6 0x372e0b98d81815e030417a43e393c60f8c6e544578bf6115a6a0c3b303d9340e16393b099030cf412b4bad8aa6484a520d28d0f4905ce0b98e74931717ec35c8b6080230b1c1c68011002605f422782968e9f00b412b41738002030c06086ad02e6350431a417380020a247518a4102e600343588ed90e9e2eb46d18dd7071a262c5944bad83b205cc00082890c3e290476c800d24c606f402b80ab0dfa1c0c40787f10eba1e1c64086bd2622399c1c683bd067a49d45d68e1e9903003400092630512187c0de805701561c0c3f8878714820f0419e83bf0dfa203c37381d51db232049d3803704e2019a640c00d0002498c0de838d13c60a3493a8d0325e92eb6138829b05d12906000828907ba3a8a4c5c6bd1da207646f3474f9bce125c0ec8ed08c2f1b1c64041738002030c06086ad1c4618d4144817307b63a8a0b9ce230002030c35680c10c6a0a240b9898b0c3e1d3c76c800d0002498c0de80c3018202ec05a80570d5e1ab430b928704e22eb412b93a7148200b410685fb26f12eb60069263037a015c30b80ab0e061fc43c3833d078218444f1474f801a000493181bd00ae36e475a861701564a1c380827104f61d3a30bc6ad0c26185c5e7498b81861ab4060863505ca0b8c4c5930f1d69262e17182e50d62260c17182e501861ab40608635001a4c3c9bb41738002030c35680c11c4618d4144800d0d5e1ac46c0898b17a62eb45928bcb051a39b46d78e570d7a05cc0b783b91cce078c9738d7693171ab435883db05c2262c72b4d818002030c35680c11c4618d4144861f001a06f402b8d8124c61ab4358876517a62c945e5861d26ee3ad26c0c3db1d6a4d541f083db001a36e40009263037a015c94280ab04e21c043a7ce0d0e9e200493a8d810e2a0cf49ac4e239c46193a948d32325a148a602b803704e2019c37588010ec20bac9d6829b1cad388e6a080009b931bf40554a0f87b60e345074d4195fe194a3a7ce0d1d120d4c93a461fa77e0b0472b4001800238ea1e6c553087212a2000c61f03aa379c06983cd00021d3c02b92a31cea0f6c919820b1cb50f36132874f254639d2125c38d168500066a080c301821ab43a786390b36187c0ea81e1049600040de805715b237849768eb100f2034c9c5873d04ca09b473883cd1d65350630f81e11a820b2c9c94d418c3e078471b82c71c5528ee51d82cd059e38da51dce4d05963ad23a7ced904963b440068dbd0e9e396a428c5310aa639823a7c61f03aa379c125861f03aa156c0f086b11d461af41c68b510aa63b221efc6bd071a0f7c1df473da522092230fc0011b110f3606180c10d5a4dca125c00103c63622000c6790cda04bc1258e3b1c460f341d8834706da187c000873d068e0b2c1d8812f001a06f402b81e70e9e4d6494a8e668e9f03c41a382cb0186030402b86ad1a820e343a0824d0b3618e473686bd15bd1d060de87430e7e1f3440087190f0a04e41e0852b0dbd1cf61a3861f0e820006165800d037a030c06086ad262228ec3a1873d0e7e1f3440788010e0a1bbc3ae878507821af46e586350c7600046d880d505dd000606186ad018218d400681bd00ae19246e18dc901ae123c21c80ab000201aa30fc347059600340de80c300ae0994136861f262236c4914885126ea36ba30fc347059606f406180c100ae1ab435880790e9e4e846eb820b071a2b1c1de87850f0e20043f8873f0c3e093c70a8dfa8e9f0d1c0ec874f1a821b7c56f816f0a4e236c0fb8ad29a831abc3588d4115750f361e68ea2a547030c35680c10c6a18e433a866d273948ce15f80c301821ab431c86350b3618ec124923305dd0f36060824b27124b2c71d800d2566368c951800d1b4601e40de80af0182015c132826d1bb2375c98c83cc9c47092c00680c11c464e249c38db92566368a9c4c1d903ca37829c3c0791c4638ec12581bd015e030402b86b125964e1c132826104da4e2495983cb1bb2375c98cc33d05f64e8416293191bf14e260de80af0182015c9768e711c1a3acc17a82fb24fa19249cc82991cae346c75a82c50196125c9a453879c464a8c75147fb90261fec33052a39c76092c06086b125660f2c19e92a3058a375a951c057037a4a8c3a187cd0e324d62965ceb1256637d2711ce3b049604bc00686790cda0ec41a3836d1c464c443a0874f0d62260477fc3b512dd1d3e03c82cb037a02bc060805704ca09841368e831c3e3bfc17a82fb24fa192414c8e671a523c04775820b071a032c24892cb05211d0603c8347059606f405780c100ae07649ac87170fe21d043a792a304ca37646eb82f5270b082c1c6931d85320a42988cdc703b2368a711c34726220ec4097800d0a46079c9d58d41076a05bc0fa88e29a831ac4563852703f22af2568c6af0d624eac1d983b716991b7e35786b115a22ec41dc8b1a84971ac412592e90dbd250602b8261006e019a125cd411c4625041259311801a36f2125c0f125ce06541254e239a8200344a081bd00ae36ac71b93590e2a20043c28e2b058e37fe1c683bc9a8307a4097800d03ce19e4336836d1282034c0de80571c4636ac71b807901e20d0498e8d0f262206540cb8d410db60a6471582c7071a4e1477a8dff006e082472282910e9a1d2c40088110dd61c543978069026613e40f953859a8238cc35982b1065e0e229c1d28d0ec1)))) (q (q (ReplayFast.packedGroup 6 0x1c0c3f8878707863b6435e83bf877e4b44358864f256639ea968c6b10c9e2d943208e74a5672d94173898e87874e8c02b80ab0e0a1f343f987030fe21e1c0308ed90d7a0f0c19e92b300c21acc312863b05f6038c69a82b705ed4ace2cd825ca45302cc17d4e8f9cb60f7439092291d1e4acc06a80d71d520b4c73d52b38e420f7472d92291d1e4e8c0e580791d460b4c9594e8f81061abc35680c508de0fa4235847105764e8c0e5807900ae0e34747800d01553a3e15d866d0cea16f40e586ad0d621c0c3f887871db21af41e18b5b16c2183c747898f048a3902965d2c91bd94ace7518e3b10ca39d2914d229255f000435883cf1d4548a63908e5b039601e41c682c71db2003435e93a300ae02ac38187f10f0e48a41e1528581c61222914c6bd0d6219b433a85bd16b61ac49148e3a8e9f1d3c2375229848a263a6d3c0d526052d46019808c90c70db40a9836487bb1c8428593a3039601e402b8edb01ae0f7415d80ab0e061fc43c38e5d10c63a9416b82d31c7a39dc432c26526a5218e2858edb1dc61ac41c686bd10ca0b4443148658a1648a477143dd8a163b6c06b87211dc64e8c0e5807900ae4a1472e82c901561c0c3f8878707b9218e3278e770c822d921efcedb0d62156c6f4855316a10f7600086b11b4e0b240e586b1071a1af41ef886510c60efc6f480c701d20f7473b52858e42127a914c38d03960b2435e83c30a1638f41ef8347067e37a457f81531d21372e136873c8e431c84768484181aa032c68b47218e420b6c751872105b20b5415d80c5016e142c0e580790d5e1ab472d884108d611bc23883e91b96166c318863b1d923a3e0e5807900ae035c24780ab1d721bf4218880f1c271e842524dcb9d92072c03c805701ae123c71d8e750416099439e484180ae1ab476d8e771c7a035c247820b04ca02ac39e86fd0b36203c318875d0c760f7417747219082000435786ad1c263a3c31a86391b96020c235846f005a008400e83e9018e122404a80e30ca617a411c87209b9721042858dca9d1f142c24d8ec49c27000435883cf1cad372e00086b11b4f0f3c75248418762000435786ad1cb60b1c4208083093611ac23786350c7200b4010801d07d218ec06384890192038404a80e30ca617a411c8e131bce48a473a4a0f9a420ad4463c29d141d21062858ec48e9f008406347219d46384c73a829b01491c1e16d83ce879b000442041e780020f3a054c38d1cb50006000800d81ae3b22000c00d1b7a003493181bd00ae02a400081d503ae076494192ed01561bfc408871f02e7362472d8ea301e20e340be40018002079c1e68eb51cb600040f2928302e6003493181bd00ae02ac37f88110e961b6a1e6c00103ca4a0c72d81e71d460e346e540018152003493181bd00ae1ac41e687072506078476c82c91aee231c00081770e42200438a92d08003000438383cd25063b641648dd703c235dc0b992f11caa06f402b86b1032a06646898ef51c0600dc13a80670dce203c38892d08e0f0f34000817325da02a40069263037a015c05586ff10221c7c38392f103c21d3c0bb80f11b111d3e0ca8173001a498c0de8de71b123a3c0cc8d1f1dea4b2c70947078e061fc43e586ff10221d2c38f9263037a1c1c0bc874f10a30e34751474f8e061fc43e58e571bae399c73686bd10a11c1e0de87070db73a8c1c686da8e0f1abc72b8dd71cce39b435e853103d62ec21e6d2ed001a498c0de8057079a4bd43d581e10f164a0c0b6c707015502a6006800124c606f406180c1017602d402b80a903ae0764751928325da02ac38187f10f0e05b43a7498b871a1ab4358898a95ff365c2858d8a8e9f396c1c686af0d5a3b64768850b0d7a3b141e1846f067a1d3a0b6c00d0002498c06080c30152075c94181bd00ae076497680ab0dfa203c3d080b50d5e1ab431a8aff0c763b547688ec90872142c25292b31d8902a60b680a903cf078c0f2800d24c606f402b8de71b12079c0788da6a5074ed472d41e79b12396c75180f126c502a60b781e70152372c75ad3551db1372e0ca8173001a0004931805715fe3b546f38e5b1d9210e40cc86db1a3e1d3477a8801271e4ba20f3c16d03c607940f38dcb1c47340c75a4dcb82de05cc0069263037a015c05586ff10221d2c72d86db832a379c0cb81991aaa347c77a86db250a384a0f3c19502e600340009263037a379c6c48e5b1d4606641638d1f1dea4e3c9418e1282db003493181bd00ae1ac472d92ed1b96079c97a8ed9059202ac38088010e2a05b49688d9682db05b472d8dcb25ea3b6416492ed001a498c0de8de7255e36220b6ced1001a498c97681bd00ae396c6e592f51db20b24055870110021c540b6816f037a1ac46c48e230a4a14ac97352f5800200340f392f125da015c57f83cd1daa3a3c3d28ec90502200421c92e98dd601b26e5d2ed1cb6003493181bd00ae0784751838d058e02ac97486ff10221c7c3a58dcaa5db4e2c76852e99cb6078475182c7001a498c0de805701561bf4381880f0fe21e843c383cd1da23a8c163838d1db21af41df8de70d6207ac973c55916a10f3600080c301821ab431a8aff0c763b446f38ed5079a3b2275ace5705923ad2968d2e926b14b2e13a92829b97372c0ba52b388e211aa94acdd7032e35126e5c00f05220a646e5528584124c72711c0570265) (ReplayFast.packedGroup 6 0x1abc33a866d0d5a1ac473d8ea91de239841c68551168e2d3477585fb0c323b6c5a28499129616f21e6c01101ae032c06a80c900ca000435786b11cf63aa46928e6105aa0e3403f8857018e127429880651ade155c59c424b87b62c6a079cad10dbd0046764801101e6122c2488ed90dd60f3473a80650d5e1ac471d8ea304ca092c72d473d871a0d1c55d40f3802203cc39e828926063b6239ecefd1d460044079864f00ca1abc3588ed91cb619041c68b4881eb1abc32086bd190903ce1e6801100ca1abc35880f3263a4aca079d3231d463bf4306801100ca01e402b86af0d5a1ac416080ab0dfe204438f875d0ca616fc72d838d168e2d340be800f01ea03cc39e8b450ace1a44955c59f25071fec3f0475d80f2015c77e82c101561bfc408871f0eba004403286ad0c62396c1c6817d001e1cf639e8e3a8ebb019403c80570d5a031424e8c711c763a8c165826501561bf4380880f10021d7439f92830b3618cc31d82ef15a20cf49a852839c76015c98b8e5a9dfb004473a424b871a261a008c0010022092c42c8ec892974bd476d48598916123497a8ec48497092c76445518d5e1ac41c686bd169914c624e8eea849700441688001049607244a592c91d45092e9558551002201e402b928301561bf440787a1049614c4751806500021abc35686b11db24bd472d838d168e1f2e2fd8ec48a634ba4768424b80f2015c94180ab0dfa203c3d0853104963a8a298c55100220b44030806500021abc3588efd1d46396c2a9838d1bce2164963424b8aa20044168806100ca05ac00086af0d62092c07480c710b2226c35e937684971c0c3f887cb0a46019435786b104961af45a68531071a154c6eb488388ea220a9a9c523051e2eb22a8c01105a2000435883cf0aa14d0e95481f2a557004400082d125552ce635786b1169a2d0c2948b388aa31544991c1c91d45154675193231c4601e402b80ab0e061fc43e580650d5e1ab43588ed90aa2396c1c68b470bf63b4424c8ec4a647019435786b1263b12747518e5b0f223b42638c1c903963ac2036c05700d90a3e0f485530ab60a3a1ddcde1058e375a147c6af0d5a1ac45a18c7718e20a3c1dd8e568023000435892ad00213ae6162928a8f230e3435d8b4c80233b240088ea28c8f20443c840118022122c248845787ba3b62008c0111d720f7451d86af00020f7403c81c900ae02ac37f88110f221d2c38f86fd101e1e842a2854b0d5a3b647668437094611c422b8ec508d7020c235445780ca01e432384571cb53ae6008849d147638ec03c81c900ae02ac37f88110f221d2c24c806525ce3b1475c93a508a900460088ea28153123c7684011802201941ee80a8a58f03a4063445185e6031a008cea300ca015c00884508aa31af42a8853088a30194054c6af0d623b4476c86bd01522d32008c1c9091601e424d8ec51c760b2c05586ff10221c7c3a587911d7200442284eb9859602cc05c807908e211cc23a8eb91a3e013c72d93850139191e0e480790023004472d424b8ab6019435786b11e0237ec73685530495079e1658e2a80cb3b2435780650002079c2a48647258e4c749a1828926454d0e0f380650d5e00042a293232592157a98ec0010cda1ac433b82d91d460f4c1ad84eca58f000498e8ed926464b1c981c64f0cea19b43568e3b1cea16f4132864126054c8e3238ea2a61702ac9858132a63b191c1e68ea2a5671ab4959494b82d61ac40df894b1bc24c661ad83d2a6231abc356930f810611ba981c9e513d618644f941e78c8e3a8c35880c503cd191e00686469d6b17ec5614dcb80c20b44063464780ca00046e584992606191c97a8ec90dd71ab424892b31db1191e04186af0d5a019424c846f07d23ae400085450a9611ac2388e3b1d6a0f7473a8ec904ca00e402b843100d61bac40087a50c8e12aa981c6af00ca00046e584990a8a152c04186ad08de0fa423584711cb60b1c0e4807900ae02ac37e880f0f423ae4764843109454bd604186af0d5a4a1623783e9004211ac1689285018d372e7628e8f1b954bc61ed8b229b97396c6e5898b1d89372e72d82c700f2072402b80ab0dfa203c3d0806525ce3b649748dcb1d894ba635780010a8a152c35682d90c723bf42d588d09dfb0b443568ec90c6a18ec32484a908723b526e5c6af00ca000497385450a96396c16380790392015c05586ff10221d2c37e880f0f420e343568e3b04160a5c2258ed91b961cf4318863b243e3b2239ec0570b361cf41328e749b970b546e543c3839201e41e14dcba5ce015c05586fd101e1e8477e8ed900ae1ab431a86390c92166c6e58eee9dfb1abc00092e70a8a152c356921f094618ec21b86351df94b9e24e8ed8a5a302cc06282f4a5670b6431a86390b56194a957c0e10abd25de132834712ed3a3e2468ec89b4f0b041658e2e8e4312741eec6750cda1ab416a939e878703c41a3934280cb019476843bf80024b1a032ce5b0e420f747478065077e0a2475143bf8e42396c1ee8e8f00ca0b449574065839601e41c6806505a2369c03282d1058e4e8c02b80ab1db21c0c35e87f10f0e0efa032c3c301aa035c77886bd1cf64acc06b80cb0106018469286ad0d5e018c358859b04b2263c016806508da2cb423f843ea567032433a866d0d622d6c2d9898f00ca2cb42f682fa87870b1c9d180570156)) (q (ReplayFast.packedGroup 6 0x1abc35686b115862aec2258ab687bb0f7475146d782b606d21eecec5001a030c1ee866d0cf21b5c1b68ed90e421f2c4c58e2a8e431ab43588e5b071a3ad236bc00d01860f740ea81e30dae396a385d32701190036006870b26460f8a385c70b1b721c84032470b8e4231c209cc7cd0e3204e2006cea31d8a396c38583e30cf219b4006836d0eb9214646c83b711c91d761c6875d0d5a1ac43e58e4d108317ec51147cb868e36223c8c98b1c991d7635686b115861cf62fd8ed88e1736f400686790cda0db4751872101e61c2c762470f9ae60cfc6be470b8a163b4230ec6790cda0db400086af0d62334c6628ce30a861cf2006ce5b001a0f8c30e870a8a6314c4780470b877e05447518ec50d5e1b5c36fc55f0a891b5e1c686ad0d621b5c2fd8b610d7a3b4236bcf010a1614c62ad85311de118761df81511d8a00349318e5b077e02fc7518ec9071a4c7c4c5848b016639346fd820b01b602ac37f88110e3e1d2c148829924fe05d407792e48a631abc358838d0aa22d0c2a98dfa877f0004675400d87ba003400083bf02a2331a1dfc49d001a000429883bf02a233e2298c00102a233b21dfc00d1cb6054428580010d5e1ac43c88ce2801b02fc1df8dc31b46036c00683dc877f0f7472d80bf093a0034237861b077e37d406d85308c373b6c06d8de888df3aa406d8de0877f142c35786b10f21079e0008ccb01b633c207ac0db1cc102fe05f82c7058a38da05fc1e71cad0036931800d1cb5004671e833f1d2100366de848b263e02ac37f88110e961c7c24e80b305aa0bd414c88510522003c105817d1c7a142c72340018d62000400692b9001a000435786ad0d62004404186d7032600ac966846e80231abc35880f5010200040c9801900521b7405f800d13c6210476c8857077e4b7496a80a51a1a08d418c80110bf60a7469040118d5e1ac40408001032603ac95b8195001a05fc05f80110146351436f80350e15184e3f8870e877f00444f188cb0bf614b207ac00d00021ac4383875c8023004404180010d5e1ab435886d7032600ac23780c5077d0046006801100024b8a008c00d01ea00449a087ca80230354069800d002239246d140f5801a000435880f505760f3a07ac0f5017e278c02b80630d62210476c8857092a4d1430d86130c3a396c132898f051a4ca2420c6b100021c1c00640f581ea01ec03e8e5c81eb278c05f800d01ea0efc16d88571db2015c05586fd101e1b9c36f85fb10ca38f21dfc6b100020f3c00640f5817e00446d88dbf1b5603d42468dc281eb09940088dbf00fa003400080570d6202ac380875d1b5e200416d873f26620f4a05fc3bf001b00347514015893a4aca006c01500220034420861f12ee02fc35686af0106004400080570cda1ac433b8ed91cea36f472d80d50dba064c03d802b08de11b4245849908e202ac764864f1da213c437e864101ea1af44078c6d0f421494253497789364aca420c00d0022210405fc065093202fc36e8dbc908300546d380111cea36f471d80d50dba2102006cec5001a278c9d28ed892971254967493d87b607b21e6c3cd1b3d215e73b8e510bf63a12006c015001a4acc42b4883927e24f41da895090af005400686d70dba1f2c6d38e751c7602fc420c9771b1102fe00880010d5e19b433b80bf00c91f2e00080d301aa294c42046df8d5e1ac40408001032603e47288d45149a38aa05fc4ed0a91003600a80110002015c35786b1017202fc062848b093a003403286d70dba064c01480eb01f2187c73a8ec51b12355403e80ab0dfa1c0440788010dce1c545268131190238ea30fd3bf0c3e394200acea3002a000435786ad0dbe1f2c168844f0eba020c94247cb8dbe004400086af0d5a1ac43e5808308de36f401581928f97005451d89e30dae3b643e586dd1cba35dc0e686af0d620204000819301d61b744f1805700fa12542fd8e2b1aee0d1c09887170fe21c0c05580d30196375c96e8d12889f1acc35786b1089d1d7600883e28dbf1b7c76446eb8bf6398236fc48b017e02e400a80110002015c35786b101ae1bac03286df1a061b5c36e8193005203ac72d8d8900f602ac6c28701067a4bda36fc0110dd6019400a8a3b0dbd1bae4f192e709321f2c72d46df81ae122c05c800100ae1abc35886d70dba064c0758e5b1c76362403d8347260d1b5e0088dbc879b17ec6bb40159d460b5400880010d661abc35883cd0dae0f3400a80110dbe0f7435682d50c6a00440008dcb1b7a03a4179818e8dbf1abc040807f0106341c24288831b7d0f36008849d00ca122c05f80b9001a000402b86af0d62396c6de807b058e1b740c980ab1b1203ac38088010e2a04c41e683471c75005600a8ea28daf370c227c081256e064c00f80f903a307440634015801a005400880010d661abc358844f1b7a020495b81931b9603e40e8444f801a0f7400ac011093a019424580bf0172396c163807b00ae02ac38088010e2a00541e6c0110002015c35786b11b7a1b740c98d89005203ac098833d1b09005672d807b058e004424e80650916015c05586ff10221b5c24d80b900f600444f1800100ae1abc3588dbd1c763b140c9820b089e03ac07c8015006a35520e8c0e301d206ea032c1cd03a2365c36e8dc68023004406a80d71cf6019400880d701a64b2a032c00100ca004406a80d7079a) (q (ReplayFast.packedGroup 6 0x366de800d1d4507c6000815d19c504e602e804700e5003603c800d000207246d3813903e209346768e3d1cee3b8c76d805b09220374055870110021c540a8815d1b1600449ac42918e420ed4577424d801a04e40f882910cf219b412688c706ca21043a08e2a90831ab4358838d10811d063a08e54918f193c46382919b4e072403c8e851c9a3bc402d848d01ba02ac37f88110e3e1d2c0008cff01ca072403c8e6d26ee082c1488299053a34b49928843032a241c6b148c782ba000435686b119ae33c41c685fb14911d061ea833f0e81215e35686b110ae4dac51147918d5e1ab43588b1b1646142c3a1c5fb1e0107c6006813903e239dc6f483db1dc61ab43588e5d071a2c8c59486110c9e2c923a0c6b915bd07c600681391b4e072403c86750cda093430e81f10c9e4c7c2de8741071a3b2452686ff10221d2c3a1820b0f211d0e06f804300fe1ac41488297053217ec04e8dfb09020f6c90b8b250c8a3c123a0ce6d1bae39841ed8641260107c600681390d66093435882b5036e07c4463800d02721acc12681b703e2082c02d8da7039201e43a088110dfe23747644741871a01e43a5898b05220a7469641f19b4e38ac6eb8d1300b60f6c0cc81f10dbf1b1447f461d80021ab43588cff19ae332c2fd838d25e10936728898b1d0905e635786b11bb23a0c285855b1cf6154c5d38b43076a31da09cc1c9001a19e433686ad02f2030406186390b36093471e8e5d0c3a07540ec836d1b1604e476f461d9cba082c02d8e77000233b435680c3018218d431c80af017637a41ed80d911ce48cc50882671dc1093635681790186030431a8639015e02ec00686790cda1d0c0ea81d906da1b7c12689770c3909360ec81d50b3602bc05d8da70002335c7288e2b1cce35dc508805b0a1603c41a38e6915a21d04133824c8dbf003447286df0c391d0e35681790186030431a8639015e02ec00686790cda283c0f1836d0e8623641c6897700021ac46698cdb199633141ed83471565284602183dc91b3078c6d388d88e8719e43368179017602bc06186ad018218e431a8a0f03c61d0a463cdd3118e343a507c00d04960f0c4bbc0430ca60f762f6807282f3003400086790cda1ac40bc8ced1cee39741c683dd02ba0d94748801111e70f5455943dd9cba0e3473b86af1bd20f6c1ee88e98d5e1ac458d8b291dbe149c2ac8b1c91cf397473b86b30d62283a472ce670a16239436cc0010db12196158809c83e3072403c86af0d5a39446898dd70332033c1ed81f111f623cc399844d1a791e0e38180aa87c705541b643c38d661ac415a81b707860e341f187830a1637d44638d288f071abc3588b1b14260f6c14e8d0887c71abc3588dd91a2e3a0c0cc850b11d10f0e3578e511a26375c733819907b6142c479424b80021abc3588cd719b6332c2a1838d049505e60068da7039201e435786790cda1ac41f181791c8238ac717848d01ba0e341e18783093a15144328a15053205741b28e3307aa214c9438ab306f62c9a432ce2f1c56390435986b1056a12146878475053a28423c1c8e71c8d0f0e0bc8e2b071a003471786af0d62374c1ed8b1b0a160f747234179801a0f8c6d381c900f21abc02d817910ca12742a283c31cb60e341058a15053225dc148815d0e961d4440887cd0e0a1e0c5268e9507aa0cfc6ff4a4d891a4cfa50ac0e503fa4c924bbc20b071a016c6d381c900f219e433686b105320a440ae874d0e960d94737880110220cfc39f87831bfe4a2c1c18ac487871274357854909be369c35986ad0d620ad42428e5b071a0f0c73d8d25053a2854509844b14210f0e68f848d071a1ac406884750786284414e81511af1219602d8da703921b7c432838d0416239c775848d01ca01e474180dd01561bfc408871f0e960a4414c9325108606546b0890781de05d2432c8e71ccd1b7e35986af0d620ad424286df071a241c4328e7b1dd60a742858a12920f34a4473c50b02ba239633c866d06ca03ca432c6af0d6211d45088b2f053a142c74146df8d5e19e433686b11a26399c730850b08ea2cbc60883b902ba0d945754179801a0f8c6d386af0dbe0f7406f805b039201e43e5838d0416239437f88110e3e1d2c1488299264a21940ca817902ea03c457f48e591ba39ec6f68eeb01b24e3246ec48d0156037406d8dd890cb037c95d47cb8ab61abc7288dd71cce39841ed850b0aa62e9a36fc6b3001a1abc24281b707ba1b7a3a1c36d0f951b7e35982b50d5e1ac42ad86df071a219428588e9165e2d0c58d8a13010e07ac68446df8ab639446898dd71cce398423a83db0aa62dfa1f1cda7039201e40008cd319e2335c66d805b01ba12341c6820b01561bfc408871f0e960a4414c829d053632f4667807f009a0f8c42180e119820264077819502e90f8e1c686af0eba0f7624e86de801b00341ee92a307c515467548ea50d661ab468d8485036e11d40cc89068a63142c2a8853082730d1c07882cb00b61abc358838d04162aec563824f0a5604e43a148d983b21abc7308dd71c5635dc24680db246a0f0a3e5c6b30d6212140db88d9071a1c8446e83471c82374c3e58d0e91bb1ac46b58d8f0f96341246cce611bae38ac6898d7708ea06641a388dc90cb1ac46948df51dd61f2e0cc847511cd1d762ad80010d5e1ac42a18cf919e2332c2a98b428e43) (ReplayFast.packedGroup 6 0x1ec4f18047243210ac0b982fb05ea49f431d8649053212140f88e3d1bd23a44770801107ae09ac4b841f1851e03cc126844d089609bc0e680ab03e21bf4001880f0e161e842528d2484df35cc6b58d7d07ae0cfc5654173877e011c90c842b05aa039c4f186dd01021acc33286af0d6219dc0ad84d905f60bd4079927d0c760a6424281bb07120644117802b01d6109c0b98e3d1b163b6c6ab8edd1a423af41a384cb08f22ba20b9c24d089a112c0b9424d80b2016c6b94173851e1acc0dd936d02e607c605586fd0e02203c40087a10e2a129409883471c8105ce35981bb26da363c6828d6b1a62036c01d870a802b1b7472e8e2b1bae232c6bb8e6100fa016c1a3848d01b602ac38088010e2a1cfc098805b0d5a03ac0079269049e030c70a400d9b7a0934006801502e639c472b8ea50002338c35986790cda1ab40f88e8902a20d9c13b8ed90bf60f0c70682b1053609bc4a643c39db23a24738800119c6039403086ad008e0834039825b261a3aa43208bcb12fa32ca13bce711cae018435982d904ae097410685ab1c1a0ac4468829b04de250c75841f1849a07c400a41738002338c07280610d66199433c866d05a205cc30e8e0d056e010c0a8815d02ae3ab4744833306ce353c12e831b05f60f7475982770d5225aa126c531071a093400a800d0cf219b435883bf02ba05441b383c310ae1ae442085511b151ae63588e9f1b3e0f541a08ab287870b6403086790cda1ac41b380f304ba16ac4688aff078639dc2a8ce91275223ca1e1c6b10a160f0c741882712dd14c600a800119ae093472886b30cca19e433686d91caa0f540a88d7706ce055c9d7833515ba25c41c08a58849b072400a800d24c6018433c866d049a388c29885510c3a0a640a8815d06ce361410293570e9a200438a86b91082362c9d4805926b11ae60e48e9f1b3e01641a093588c3b03a49754551800233b44c58cfe8a63005400680010d66199435786790cda1ac466b81731c0605446bb815d02ae016407893af26b2395419983671a8a1c4401f831b101e295c52d870902de043a0b9c15d02e5093600a800d000219e433686b101ea09347708ced1cba0e340a88d8b02ba3b7474893a906ce1aa4562424d801a03d400a80e905a2072493180610cf219b472d82c7077e093403f815102ba055c1b38d8504ba081417a82fb01e60a649969357018e1d340ec880115fe0f0c38a805926b90f0e2858aff06823a6a126c48502ba03d407482d100c21acc33c866d02e60adc17c824d0036005c6c2825906ce4cb414ac1d5018d093633a866501ea05cc2ca80e900c219e4336867702a201cc1b381571b0a136421e824b805a109a0b9c0610cf219b469a815106cd03d616886ad0b564df200ac0151d4a003472b80f502e63b642fd8de11ce2000467186b30d5e1ab4358864f1d5219045e58b5d18fa0f840b78e890dae24b20b9cde10d5e3aa4959849d0ab63ac4285855318ee1b1c5d3401581ea003403080010d5a1ac40b98ced1cee37a472e88e707b60e3402180df16522c8c47480151dc6184430c8b2516420f743264179841a08e20b9c00d01ea05cc0bc9291052a0e3412681c90d5e19b433b855f0a7e13b40aa814d028a092c42b88411bf63a7c6b1819725810a563278e511cda375c73083db0c821ae45e9424d8f9614c41c68e831bea0f6c3c8424b8d62214c9898e7482f3003416c80f50d6605cc93180610d5a4acc05c80b3093a0f0c0bc8043049618cc329807304b210ec106848110c9092e39081c900c216ac125842b00e5092e7478ed11d92379c76a850b01ba19149a941738002336c12580150c3903d607a8ea5001a395c0b98ed90bf6000467180e71bc2018435683bb1d521544325804300e610ec756855f09023a842aa8473182503d67628173049a03d44c5928081eb03d46eb424d801a498c0b9824d0392388c72d838d0776192c14a86ad0d624a44055873d10b90a561c680e705a2018437f88110e960bd414c829526ae0814104825907ba011c2fd8e268777039c16882fa849b000467f898b19ad05ce7518ec5001a0b443568173093a18d493183bf01ce0bd472d838d077609346f383df81b63b22126c38d058e0a6474781c901561bfc408871f0e960a549ab800f000a08240be844b0e160f7c1268de687bf38641558d24877712743588059103236240f18dca849b0e341638e8f039218ec12680ab0dfa1bfc40788110f421c7c3a5829526ae003c0be8175089607ac90f428f851e37b40688d08851f036c0668d24849b379c16380e70392018405586fd0dfe1c0c40788110fe21cb43a587871bfe0cf46c280251b961b6c0f641739d4605cc72e838d1dbe37a4357866d0d6219dc2ad8edb07be154c5a1852b09ce2cea0b9cc71001a0b4493186af0d620934073872125da0a3c17a829902e61d041dd80db1bae37d46ee838d0a162d2c58d8383130d1d0635786b11bda3bac7308e950a160e341eb8b1a877702ac37f88110e961c7c768850b0776396a0b9c28f0e4231c43a080ab0dfe204438f817287770e349ab800f02f905ce7688c710a1603cc1a98172851f0b1c1dd8e671cc2142c14747418ab619b433b875d1dd61d04730475d8cda19dc06d8dd71bea1d061c6850b09ce2ce2390c55b0d62396c7688ec91bce0e342a9885a849b000466b838d0eb9))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae00880bf0c3e0034055815b049a01640e682910182077c97681311a7237c46fa80ed09c211ba098c66d0dba19dc2758559039a09bc06c83db00b201f404086af0d6204c40c88195257d09be3588e7f1d0613842a78b9b16760ed462e413180b2018401480eb04ae0cf413781308523003400886b30c3e02ac12681cd00b2020435786b1256e064c0dd80eb01be0f7c148844f08df09bc099444f9be2137c27092891be90f7e030848b018e0b644a54291801a4adc0ca80110c3e09340e6805900fa0a4406c83db257d0a460088e7484df1c5c3f88703052109369ca800c815701f436e800119b64cdc6628ccb00b207341ed824d198203b413781df19f2124c05586fd0e02203c400872d0e2a07cc0988133067a1494079426f80021b74662805900fa1abc95b819503da1cc439988010fe21c5438181330156137c24584930a9233e2126c00119ae336c359893901f232f415a9269053a077c51686bb19f102fe008800d0dba05ac000824d017e2b646718ea51c6e378473881c102b601f406c82bf1a9e03b4756826f256e0f360ef8eb127161384985426f9d5a378471b82bf038209340c7c1951d52036403e8a4d0aaa4b1437e40bf801a1b741268011000202fc6768e3d1cee14b46f48d8b02b60d1c06c83db1aae01943888edd101e1cb40f985551db502fe00686dd0cf219b41b6801101e6369c4f1824d00fa11340c781cd017e02bc06483cd015502fe00680110dba19e4336836d01e6278c22680bf02b6127c02e844b00e610ac36e824d1b4e01f40c781cd05221bf4380880f10021e8438a83cd03be0f7c0ca826f01da351c6ad8d5f1ac2153425180d91a710f7e0e686dd049a020435786b103224dbc0758347026639142708e46879b1b7412680810d5e1ac495b8193032a03ac137429180fa2374055935b1cf509be0e686fd0e02203c400872d0e2a04c41a38e2f1ba64ce449e418f8dba35ac6bc81c301b20f6c05586fd101e1cb40f981ed1b26153c0ca8d9703be4ada05fc0f313c6113403e8da70dba093404080010d5e1ac46698cdb266e33146658347039a0f6c05586fd0e02203c400872d0e2a019466080f9268e0642032c0ed0261004600882d100c2003404080010d5e1ac403281d301d2064c01480191b0a096499e82fb07ba33aa032cea30022018400686dd0d6619e4336806506ce063c69a853080cb0034008806100ca3614014926903be19b436e867713c60efc00d80af09d6056c0de80c30d6202043578191005a34d42ad80bf1bd2362c76e8edf0a9e138457b8b3b0772317205fc06100e610ac0ca82d10dba02fc71183cd00b209bc17d40bf8d6606ec33686dd0cee13ac33284d900c201cc215819505a219d407a92ed1b1210f42ca84271cb6025c1638ed100b21ab431a863b00fa156c3588ec9017e37c4270854d16760a3451a40bf81b602fa032c011001a1b7419e83bf02b601942968e5d1b16355c163805901da04c438b87f10e061b746c580591cba01ec296861b1db602ac247885903be3b7a137c64b0b7e18ec148826f1bae17ec6fc426f929601f413780be85231d0c733426fa502036c37540bf81561bf4407872d0f4207bc98a854f1dcd01961df800d093e004403080e70abe01f4168818f0532056c33b807308560cf436e816b0d5e19b474784ed0a7e01941ef80bf052249f46c4805904de396c3e687510526082470f8dcf1a5638721efc2c71cb50a46357855f0cda1b7433b84ed0a7e3a3c03e82d105f618ec6c480590522200438087a50f9202ac1ef8df11bda37d4270854d0a5e112c250429180b21c5409880ed1aa909de0158426817f1b7435981bb051e362402c930926dd0046006801103a603a496e816b0dba19e4336836d13c6000405f8ad919c63a9471b8d1b1cae17ec0ae8ed91d120b541a182fb1d52121432484751d6609ac4b940bf83a64b744f186dd017e05cc4f184851d8a07c614880f282e709dc38740bf82ba03cc0008cd319da33141a3844b090a07c2008c00d00223a940008ce3093e01740738073085601f46f0816b15b2070436e824d017e3aa4237848d01561bf4407872d0f4212340e08ead0aaa12a436881f2802b05cc0794011801a1b7433c866d06da0efc0088a3b002a113c33a8679042e187432585508c3b0174073849f00e61b7404086750cee10ec0b183f301f200ba24fc045093d154607386dd0d6614c417e444f877e039c4f186dd008e154432592170902113c762455181021abc35882fb0dae03044fe449f81021acc35786b11acd113e07983cd089615440f84015877e056c35986650cf200541df855f02b6039c36e80810d661abc3368677008e1b5c325921709da120429f849f089e0bd404e80c10d71113e17882ab0c3a113a36bc6b305f60bf406082ab0d7306ec95b461d83be06f44f186dd01021acc35786b1051e06ec0c880eb0c3a38f46f48ee31b16355c76f8d21068e1af40ce88e28c3b093403e83cd129602ac38088010e2a04c42a8c3471c5617ec726426f8e0a1c64055813101da34e406d8d5a82e7112c137827703e1004616a800d0dba19e4336836d077e039c359801102e60bd4298c2b7078724e40b14291889607c213bc341068e38ca0f8c291159505ce1df86b30cca19e40ad801586720e22008c00d0dba19e4336836d077e039c16a80bf002a) (ReplayFast.packedGroup 6 0x1ada126c3ab0665016e1a3824d254a016a40cc3ed0841205e3b887c30a19204e1699248902312c428643df87ae0f7a407c2071282201e94f805a90030c1c19947d781de1f5a3ffc48f0e851ff616982f48ff30a2c96147f1879e0f441d387f08fef0b5417a429580be0a523fac5630b0d1fce1c681c902e91fc618792308fdf07943e747e98ae2182a3f3c4b524c118a631480c68fcb03dc0a447e380aa10823efc1ef01161f66999872e8faf00fc18d810e8fa30fb421247cf85b6488a3e6c56b0c151c36044810f0e1a1bda3e5c55503dd1f2605880af07a11ef601684228f6b1d0c709436b86d61d320d8c1b101311eae16d83d08f3f0a2c36c43c981e206fc37b86f3260a02ac7038175067a0e2c1e4479d81121bec149479985d61b44174479783621ada1f6c3ed07d61a023c8c0670f1f4a8436c418f8336063a1b5d34f0db5063e077818e86c70d8c339836a870b1aa41c2470b80ee1c2a3c6c1232421063e163818e8f1701ec9ab4789891e4c523c3c07726c11e168ff91fc80cb070403243dd80ba0f723bbc1c11261091e03b8b5080d7015c035406780ae019a034c05700d105d603c817480b7016c123408d80ee0232149c07b052505de03c817682fb01e40be408980ee0222229c07d08a5093e02d824e8493016c124413380b204ca09ac059026904de02c813688ab01f422a408b80ee022a047c077011d0a5e03d829682f701e40bd4771900e1ff23aec8070fc51d6e40387d68eb3204c3cc475190021f9a3a5c8010f791d1e40087768e1b20043864743901e37223a0c80f0f1d1cfe3c687708e7b1e343ad473b8f1a1d1a399c7d10f691cae3e8879e8e471f4439547218fee1fba38fc7f70fc91c763fb879c8e2f1fdc3ec46f5902e1bd238ac8170fd11c4640b87de8e1f1e2c3fa47058f161f3a381c78b0f551c063e687f28dff1f3439d46fd8fe21cca330c7ff0cc11bd63fc866087bf034c02b83de8dd70e340e482c707791b6e02d8eb88db303c402c92e08daf01846c246bb87464942233c08308cd028603f80a0813b01fc04e45958d06165219bc687066d0ce6343833884af018412b4469810611a2236c08308d9181e356860684b7018412d425980c2096212ec06104b90e6e358839a89b31a1426c451b8d5e146a305c6ad0c151476357851c8a3f1abc28f45198d5e14620a4c05f0291026e03f809a813301fc04c409f80fe027a2c9c6830b25166634185988b2f1a0c2cb44dd8d0a137226bc68509ad136e34284da8c131ab430446058d5a1812039c05d00e50cd6343833486771a1c19d43338d0e0cca1d0c6b107410e6635883988d730204903418d810206320c5c0810315064604081908a431abc2904011888e004230fc6872459187602392188003000467c461b800233d230bc00119e115460008cec8a87000466f45318002336a296c00119ad12860008cce893f0004665449380023312237c0011979115e0008cc6889f0004671444d800233ea1efd2db00cd07c614c81f0879b15dc01743c38fee1d62148c2af0d6d063e03d81c9071a063c0ba426fa55207b2126c1c900b60d1c9ac41f1863208d20d2c1d90a91064e9828784831f04c414b41738a8a151c25e851e82634a7439141198f9a1e2205dc26304d23cc2008c00d268200343588011079500563c5879680231ac400682d30cda19e4008836903c20f3a008c0150d62003416983cf015e02ec05a928f25921acc33c86750cee004408c804324fa01cc0ad8217036a041c017809b07fe120208cc6b1001a0b4c1e780af05ea4b2435986ad036e0adc0ad921b02321b3447d4011802a003435882d3079e079400086af0d5a150c00840f38de602ae407871c802b1ac400682d3079e4b241df81e5018600542fd8456802b1acc3578daf1bae399c285815b0ab239940da92950a9e246a008c6171755003600086b30cca19e433686b1001a1b7400880ab06ce278c00a8ced1d4a39dc7488d8b275201741ea8ab301e639741468131056a0ac449c804301be083419a825b00e625c411d827d0bd63b82079c6790cda003436e80ab06ce004400a8d8b1cee3a9474883d501e638f200ac0151d4504c63588a07140a0ed45064015801a1b74055801503a64b7433c866d06ce278c0988d890d5e1ac40408193003e00a4242825703e20b641a093af0bf63a7a098c00d0cf219b436e80ab06ce278c00a81d325ba05cc24281f0802b003400880ab0262187c00a413182d6020435786b115b237847448e7100b207040c78e5724d206440ef819525da4b02079c34304c625c200ac00d002202ac0d286790cda1b741b389e301e6113400a81f1031e49a406081df049a0d040988ddc831f1b740c741a5801a02ac36e83c30909063e07c8162815700440068001015605746768ce300fa074c95b81a5032a4b7436e800119b633149a68cbd19820b0402c81cd007602fc04486f510221bfc5268cf0817f000414e8cd681570044006816b0002187c0558ad919c63a946f08e7100b207040ad807d01b2353c0768ead079a00340b58ad91bc200447388ea50382016430f818f256d02ae008800d0dba00043368677015633b473b8de91b16056c06c83db1dba02fc0ef8edf0ab213ac270854f173502fe76e86dd1b16355c07680591bd214b495b819503da1cc440087150266137c27092891dbd)) (q (ReplayFast.packedGroup 6 0x41428a47cf80ba037c3e74e37886e1554254426f81e20664066826e9197037c4654de1896e146a6e3c1df165d235634083ed119b15d4017485d9bc2099471b47f9838e1fe436c406781a6019a137c1c107ae09bc42e48c58932145c2a248b18752371a457c8af1162231410f88cc9163086c10e88d4915f22bc45d82211161395e1d686b687bf070c1ef46338c662e3427b8bb68c6713cc27d8b948c6318c406286329cab0b4412c4e518582037432292129c9b013c04c4e49834e026a723c4b109991f7e01d87de9c8b145c0c64829846a165a3ecc0cd0fb12076417881d021a20a2720c4c70d0138f60ce81971ed138ee21b8fb08dc71b8c3554e3784c243da719c19d019a022a717c6a106d91f7e0ce87de9c5719ec26d477780c21a742dc4705868e1dda297c52f0e0a1c6a713c28d24010e9e1d3818c8487034c12146e38dc61332121c0f10485388e21b919a9c3f088470ec3231c3334942c4480f84c2203a70ac1c103e500460088550848706641214e138ad21652706c67b0cde13b22ddc5f70bea15a42cb45b78b7619bc2db424380ee00cc04586f70de64a34982874300ce090c7034e039c0641c40cd8f6e9c0706740cb8f648c0b118c3024dff812e12226fdc21f13fd37e611085889bd337a479d4df588e2109a6f8c5630b01138e25784e29bd310c48cc4de1a1ce09c488c4ddd84be09847994ae995d22d1a6ecd38305d5375e180821f0ac62d1c34c92969ba712d42764a9f875a2a7a6e7c3a30d6d3726132826121e5371e1178ad90665370e2b485b891bb1ad446e43bd83860ef26dfc67b0cfe085a010c01d0042009c016920509b536e616b93189b6302cc05886389b5f11fc392c3e908cd145628a926682e3202c12b4005871a0a7400281750006003c0b840058e4a4bf49bf86f90f1600140444dab87aa09f41774da78132368e1d386b682e30af40b84d9f87e21a02127c2c5049d365e0d58b2e9b1f037c0394d8b875a06dc0dd80f924cd1f1639087c48afb1d9c39f86f5101a15f43554d8580c2096401280c68f7f0c140b7924483431efc0d047c7810e1f1a6bec4b51af31a843404d7787f633ee2b285808caf195c32c8cfa9ae70e1c17e4d398ad234e26b7c72b0fb52bae2ca859300aa2baa6b5c56b0c0d2bfe2b28aff0bf9359e186811b0671358e2b287d30e2a17f26b0c403082a00ba3e3c1a30f8e134213bc01904ed357e10e82e1054d356e02780a08fd3020c3f44d57a226449c2fd912a9aab15942c18ae995d21f726a7c07f045e0ada6a3c3f509b535162fd91209a7b0d048724d398bd6164a69ac21d0b1134c601282568cc31984696c733099934ae7eb8fcd03323d42694c5831a4b1c5c3b64d2186020c7a68dc69d09d9345e7ea81991e9d344e14f829b1f25343e7bc829d21e93436041807f0909342610e8d078aca160a682c565051a17fa681c44b0a1933c6041808119e133fe2b2828d0896180a67dc4cf19f30c7c67ac73f0f6d33c625b851e99db16943404ceb90ea1b1c45648dd91ba0ada3bfc7210efd338e38b858099bf08745a34cdb9fea066c7d4477b8ef61dd2123c03300d24d7c1234cd780fe02040fe81b699a71b34667c6c110f5332e0ce81971ecd331e0cd8f72998b0b4465e4cc180f60af45874cbd841a0962640c0e918fb075c0634c7781d231c60ec80c69827304c79a8269223d304e13e826304f63c92608c6cd17911d0636487409287194449ec749127a1b0c3638bd0927b32e43688bd48e931b2436087418d9a2f4a37dc4b5128511562b28586852f02049184171853a022437d9334802717ec2294009892a17ec16480d108ea022c37987490e82114c22a8009002624f40b8829697570b4c1e84ba7838e05d49c0813296ff0a74105933496c301540174b518ae62d3634f868096930704984813685fb0c1c1d5833485ef0bf405882f6953f025c0dd496992d22a7c4b585d715412a7e2f085d312c525a655689690bb62a7a1e9c2d307a52d1e2b18582968b1c443e94b438faa160a59dc563265d2ce625e851a965f03e40c54b258cf6164a591c4b724c12c6e25b84d695ff1604214c75b0fd9107e20f801d08512bde027847f15d70fa42104ae98e7e0c7256cc67d0b2d2b46299855695971c7423d4ac7896e1362561c30924612aee3d787d50b02196c2664ab7896e136a52dc22f0671295e2f7859294a71a841b34a4d88221372524c0e90aae07649124a3b8cf616542c9805507d6108251ac4b509b1288e1838336942b1c543aa4a13882e165a508c6a1028a0d9a507c56b0c092836350814509d5281e2b7802e940b15bc2b6802e88a30bc422849fd874a1ada4c5c1ff03ee031a4c3c129067125f609084d892ef1de4393497386060e524b7c5650c05250e09484d8928312c4288493d80fa12543a1493980fe03840634931803208d2496d2830b411f660f687d90111241e027809a91f711ac99d930e91e70cbc028823a91d300ec02c80cd11ca0194473c28b0de523960ce8088877b0b041ed83bc91bb1a1c341823a91b315c430248d185820f6c5878119077911de0678477007a1c2a465c0430135231e0ed80ff0315219628a86b890bb0d04703485b81ce2166024921690af08dc11c830b06691e76162820b0f390236068803d08f20232429c03700d50f362bc83cc9083098436d4827855a) (q (ReplayFast.packedGroup 6 0x140c54653598a0a2daa578caf10a062b8a99fd33d245b4cfc1b8922ca67b0dfc1c0837512e14cd61bf838113292fde1bf837d13b12fb624c854697b74cd499e44f997ee2fb45ed84f8a3f347d4870855323f130c69a6839897ef30c49ac8bf69863307461884fd17b94d6627b850317d12fde5fb84f518b513e661284f917c54d5e344868f0d162c2a9aaca7f070625b29a9c081073947169a991c50aaa431a9a9c54f0a9a430a9a8d0c52386154c8e4534d862a0c5c0175347810201fc0dc534583f606ec06f8160a68315bc10b533f92fe0df456e533d96020dc45db533b8d061ada97cc05925f14ce625684d6a66f12d426b533586ea0dfc56953318d06368a893c4b3224d4cbe1f4846ca653012c04c4f059e0a2f324a3c221128d4c9e168864ca64b105c26b5323934a1b4c4ec531d8d3e15d434053198096038c04c53178a56149c62d531587062572989c37f0702269a986c4b709ae2b1c1f4805308454c2e2b485e90b254c265c3808714594c1e34e8680a6074b0c22a47ed9a520c8a3aec7ed0eba16826bbc30f074134b61fd8d771a5a1f6a980c4af18a124fe110821f127d4bde36586cd09ee2e6a97ac6cb17671b345d952f187fa3cca6d1c6b11b454bb67389222a5d332a43638bbea5cf01542124abb87fa2aea972c19b08f54b8e0708098a5c30dfc4ce52dd8cc6199c2d95199a57e466296dcf31126d33e667c84d2a59f12bc37a52cd8d9a2e1a4a8c21f12a14b2e18086990de94b1e2b386190b3d281e2cc85950836281a962c30106394b0e6928322a57f4dc432952bba6f6194a47ac69f06d11b7e95d86df11e94aee36386d3124d4ae633f83a0a56f17646bb52a98bda192a952c47b1ade161a951c2df25431834327529f809a0282919d23308a9367e1f78d9e947f29543628a3ea53b17a490985b70ca239849a54947843e251a94ac4f70a023152940d28108d120a6016801d10514a0606280b325014a462b386190bf94a3e043847aa5170b7c32752898d82311a943c73f06414a1624d80c6a50732a43628c8aa5030bd477e482987e20fa4414527f8b2e16542f78420a4d3013404d52618d963aa2929c10d2447488c798c6cd1e6149463ed87dd0e7e1ccc9228320a49b087c4d352458cbe134291ac68d174948ce6b7847aa45b0dcc4d25223926e1b1c47e521f970a1b1c60d521b86fe0e044d052178702264a909c5690bd216524acc38312b1484664584f318c1481e1fe923aa4031a742d951ff8d620c3c5a851fd887a01242215199893618e27e0c4f71229315e27b8c569f7b0b6c3274f9b9f7a3e6c3228fc093fb1ac44fe512b8bca17344ed51278a561432890d1210d8e1b045d7512197621b3464343958f020e5288fc55722253ae64a286c71d7125165cb86cd18991d7e3af86c71289444e88991198d961b343608bb8a227444c36386d31935444e5ea86c5176d43d687a90f78d9a369a87acab10d8e29f2390c72112dd439e00e823aa1cb052c2774fd7897e00ba7e6c14509dd3e4e0fa80c69ee713447b4c7330fb53d9e260802e9ecb103469c41db83b603fc0c64c43900a1da43d7831f0cbe133a61dcc430c2a30ea7a8c37d06e22602647c6110c32323a61ec6110c3230f25edc4fb0a0a2f6a7a7c02f062e3cd626086809e6712c44a0924d09993cc636088fe9e4b03743da4f0586fa0dfc4f64f018cc61ada77ec49b0c9d1f963f28166991b3bf436386d319193bf65e086c517653b6e36386cd16cd25ce4b9925313fd3ace7598b970d862e4a759c6c70da2312a620c60f18812ed65da86c70da630ca5dacb8d0d8a2e5a59ec3b51679180e3b887ed0c051b3e36786d10da63b6a367c6cf0d8a1b0c5da46cf97a61b3c5dc4a9d9d662a743638a729de30fec91e4eeb86e23482771c40f09113b8620d82310b2d286650c86c30d8232ca50cca19196d3b7e0e980c69dbb3ac436186c915613b6e64c86c717692d2602c8b489da313fc28089049d7b1b4c5cb8eb98d822e5275ac6c117813ace36986c514fd3ac655786c115592fb627f850109e62fb2756c38902c53aa636089269d433a842a685551be53a9628084f315293a8e0e982029d4337bc2a98ef29d3f13fc2808a869c6f29f46d3c6c114fd0016160800482231ac46d34041808204426d5c0d71c6d1fe606987f88fbf03343ef4d13858236aa687cd131a1d3a6e06981ee80b70b2c02d4e958cfa0e82748c0e904051f3e03f87ce9b9309a46e44d7d8d0a35f2738c1fd0ab132061698c80974f03c45d348e5807623923c5c2c70f151e2606d87888f0f00cc3c34213842639c2462c1df118939160ef8e449c6700ec7194db983c236e23d5c1e50f55019602c80649d1f1abc358819100561ab495a80c3261e07740064e8980ba0efa741c3091d0514560ef85149a9f0ea46a74d73823e35ca6c7c0431b1d21960ef88649d0b083412b4e8387460e6266fc5c719bd39fe168825c9cf71f543a241118996044273bc029003208ea0d8c0e1036139c61a5825a9cdf083412d4e6d8ad61652734c67f06d1399e02393648fcb1f940b4424f893a07942a2420b8416093a732c051025938f61fe845499b7336c84a4cc79c7a331c83a4e5b8d2e1a343498cb08bab175472d4e618d3e15a42d94a8581ce0bea481ca8517be04344814e5d9cb62ffc2f089ae9cb7178c2ef89de8a2b) (ReplayFast.packedGroup 6 0x50de01d81c30fb150d62d88680a86712c4268543183ca0f3aa17d2b102bd2e3634f85b88a0b14145c653f38d3e48149f9542d896e12ec933542b88da0032a14c56f0452165298bc591091131d6189926694e74c5c5398c74a7f34fe45ea540b8d42051427653758ade502a72dc6a126e909fe72d827ea7db2de427a8ba294d329a41c193ec94d329a41c08990a84f1b046c54a8995120df44dc5217a42e29aaa12d389152d508e11a9421841a497a538ca7107022662a0fc30716a13e4e3668f9296db18ac30342a3851a0a8a5b5cb6b09ee140c5b6446f8a662ce2052c531014a11baa0ec73f101a1aaaa0dc409004143c62cb805321e1506668791331f120a84876541181065042a06c1e5073543c6a06927e9f233e4489b8f97053e43e27c8d0f105360a847c850f19efa0a748785417815a505605b82f48b9b17942e689e89af312f46bc5413905211a29c0c2d50c0d3a2631386069b6344047d082a122c52bc693787fc817f36c43fb40a5817e0292107c67d041e4e024b9c309066924c61468972836f00a4498417f9d1206dc0dd808115e203e40bf8053001a50461f4802ea81f11b42b6940d87d2165aa05c01b005a49faa04c0ed0265501e07193e0a6f317ec1494af1805a00a43579267254e030c570d31100191416578850515c1472634191c90d063cd49bc53ab815e4eaaa02c9e706fa2a9aa01c14524be294ca00c2d704b12fb65f6851ea7ff069c0d58168a7fb0b6c31c53fb86da0e229f3d3e714a94fe65b383b316254fde27784f8a3930c1c6bc518b88be12024c0c38306f2260286fd0df23920f6c8c5522b898a06049159301a6ca147a915c5190a3611a40c0922a95c74e949808c2895c32b84571850115c94fd634f93f3a62a1a02628c28118a12ad61da8ab4a7e300d403453ef93224fb61bf89569807300c2e789b69dff2ca41468bce931f26044c783b3134d37269898eff12e12c5e58b8f131b92438a99aca951e0b27441be8ba295533c145545129a25229bc536c381132d256e99a8a6d0706256a9f5c36902021a029f4d16322020a6c89e53e7996e0a345b353e588723cea79ac6a11e694f8e185830d005d4c561889314a7c336c432753df871204f40b053dd8d8e28aa9edc53b0ab53c762af9112962f3c7458b5315862600ba989c3b70772260a932c2d904b14596932800ca2530dfc98a4c51964e0ee456e4a738a5231424c5ca7313153c76138825f1e39362e6c5931313ea0df45ea4f3f9e7e45941329128a7b31a8426083130d0106e60dd81b903ea499a9aac14102c1304e6098b94a4bf1a8492f4a91966e27fc548516f812e121288bc11f067542e633f8364971b2e3457950b78a022ae2541ca8316f22e5427f8bb695072a0c281850116e13e4e5ea8b7b0a062e5a7a8d19522c60f6c85f4f2d87aa0f5c85b4f1b9e360f541f090c69e3745bc1eb90b8962f445c6e48f2c959b2c5c1dc8acc9827271c1be8a8e85030edc1da8ac484d7304c140827d04d63c6a07dc0fb01fa1a020fdc1fb1f25099e133911704da3cb26c5d35515612fde4b68f51134d29ce5fb8bb70702266a4c5ca9b12c20e0c53940939316031c0498d8aa7af27c41be8bd084ff1a2c633426784ce09fc78e4a6194b229829eac1e50fe14f4e1d6922d8d5a1ada530d22d14c229f41bb896aa67b29f455682e712d5296699e8a58a7a32dec27e8ba497d7121447d8459244d2f865f0850309ee2faa5f0cbe109fa30825b5cb6b09fa2e2270cce19063939460e68e50a79f055c21f4f699ed248229e6cadd0d8e2c4a9e5c6c715614f26110821f129d4f1e2b285fc8e9f126c3a747059e26408c87190f321f61c1485449b38bb2176c2e989b2a78b201435553c38bda10f29c9c30127254f062ed89a2a77f12c42578b98a7530ff49d453bd87fa487a604cc090d8e2dda9ddc7170b114ee651586c714a94ede60593b58d8e2de29d9c43919994ec66739112a75f08744fa53ada72a0a9a9d5c0b30a914ea61fd8bd8a74f0fec2ee8d34a74b12c42598c248f8b1f1490453a389f6307a5cdc49105921e0a466c57311990dd634783748c6718cc5cd4c5d89ee317298ed31d005d4ce61fa9338a7430154211939f805a08e29cec65f0a1d4e6e3818736a7132ebc1be89d2a6df0f4416d82d70b6d4b3e96787d2a24f12fc5a8457da6de1f4a1bac30106ea1bd4330857d10060c742bf86aa93af170c2ed89d69ed34e2422a49518442254264ccf691c791b9637287d29923112c893474f81061d3a647cc8f192232624a8c9511405313e2938529189d4e662b285fea72f0a949cac73d0fb94e4e1108d549cf739ec1435391848a16829c7c7c50bf94e362688f6919f54e2e2e28b46a713492c3e9538787fa391c9c2cf690b114e0e0268234a703164c02a8234a6fb02cc2a3537b87623a0a9bcc4bf241d4dde24c846aa6eb12fc3405373888e0fd42405371a496143a9b7d24b26b94d7e9af804f03714dae6b085929923183c6485365893211a29b1c3f724794d8638e87b2a6bf06d40dc80e1013938be0a28e2e9e67112c799535d896248229adc01b005a10829acc14509f12d36341856916993a7e203859694b329641bc837b12a929664a9838314b12976539837914b92e3658084ff15c92a0e9ac8b8c95032a045438a9b09fe2a3a540ca831d3e14145404a839506)))) (q (q (ReplayFast.packedGroup 6 0x20c242842683ef1b1c63741d1a8a6192a0a1c5bf0d061a1c0a181d10eee20cc4ae89d1106a273408685010ba622dc4e581f7139d1dde2df86830d0e1ddc54a889718c2225408685d7122e31ac63781f70d8a316a0fbd24703ed1dde2df86830a0217842ed8c5518be224c44881fb8ca629242af41d18d0a307c6124143905e07ec0e885030a02050c41785bf0d061a1c27f8831021a25a44b187770b862592418c5bf0d0622ec2e985c3117e1ddc45e44ff92ae043445a414399ce042435a93470b7e1a0c41b89ad13aa050c4eb41d183f620bc2df81090d061a1c4b5883f107a043446084ff0b8222040e886630cd202cc91284e683a320f441f92bf03a2194a27fc82f0d0e25ac08688c1107a20fc2df8109028626d427f89d903fa270a0a1c1090cce198c35a866909da139c2d985b90286221a0fdc8310b7e20bc2e385db0bba175c0fd81090cc61a1c3348889257e192c329877711462a9c450810d125622040e8849d09cd074635a81d08eef192c3338777088618b4038887e911316fc34186670cc619a445385c1088613b427385b30b7201c40a28143093a0b6469848818cc619a40a181f5111213aa43fc6670cc619a427685b30b7205140a1888c83f70424343887f150e22046008c07021a24144e192bf0c9618b40fd49c38d6a1a1c0dd8d8f02d2058444ec145071122363178d30906320bc34186871062140c27f8aa11916043467389289117107c6724831905e1a0c3438831154204344458928910f127416c8887111a07ec0dd488d81be110a445c68319ce4a0a444c6b5268a3f740ef9224906320bc28085e10d061a14343883117ea339c48148318cd2198c27384ed0b7e20c2443c05f028a34c2418c1e300be1a0c22181510abe322444e8071244920be2df86830cce198c3428669105e20c44448c39110e173c2f285e1186a2f7ca608c36906316fc33386630d0a19a42e385db0bba175c61f888b111a2f8ca608c48905f16fc34186670cc61a14334882f138220c44e385d30bb2170c4e289a91386530627685b309ce078c24e862f018e194ca5fc0e70885307e3418685183e176c4de54bd8d0a1a1c48a8a93021a3072767c4e11d9d4e4634c9390a977524c73f864ca9731a1472b54b7843e0dcca5ac3011aa952ce2de94b306ae1a02a59c2d702e152c61f78513261d52be07d802e8f7b006c3de54ad80960282709c22f1c25513ea27802ea8a71274a29540d83be50325e1c245060a0d22590ca2917860a3459041cb838e06fc0e5901ca21f443c248910a91e7083447954ab896a502aa24c6af0d6d010e0219448a8e32b841f4800c8dcb12c42b283fd0b02112c3725243946a014c26b506da47612bc9214fd387720c141c84d038966340a31ac49d0c693a262b88e888b933f4c2e4819b20d91e6615080cf269e1d843cc50b981f203f428d48d98c4e23627eec6b503693f4e0ce85c89ec71a1c19a86b30d013d5633890b895af2f2459083b915ad3296106835b05ae095a64ec699048a51c259ecba1167a31b2504ca091ea5297e7aa8fd303323f72504cfd903323f3a2e4cf6d032e3d8a2e0c5c9194a277c4f885c113cd27964ef896b0442253a4edc21b043a2a822e4cc9d13ca27742e489da93ef27dc52f821b141127de10f821d13ed27962e185d313c932762e785db0bc23272652d4ab194a172c64f54ab8b8e175c65654a98bba3292698cd31018d529e01b80688c6b0b6c31a54a58dfa1d8aa51c25d04b20d54405413381e204caa50c4990e49527e284818ca013070c804549d9d1e115aa4dc03300d10e4e1828392a933077c0c5535180f601e47b0534389223eba810c1c12686381a19fd023067e4082491c0470b2608ea3e5c0db0f95237e8e293509173237c45c82451245525e1f49364a92b118c28f549385b20972a48c5350aad523e0868d209bb303546ec806aa91b1234252423d80aa08f2a45c253046952269f1802f022a0cd2a43c3a3067150861c383072842298aa42c12709b50bf609482fca90719ec28d851f07e24d92a40c49908cd507e343941ea8ff45fc7d9829d22a151f690284d697ef0154a084a63870e500a3c0c7810a1d1c3e2ce919e8c472fdc311837306fa2b7a311ca7f06ee298a149c1d30315001e32080dd0bf60b242468079000e1d9438786c70c45001e3a9816d000e0a4aa3dc80b04b505de07781bf02ed51e607f8e4491cf38cc4738064a8ef15c4303547589c247b2a39c3030de92d165a285a2a8e30c141d98348a8df1a7c5c6867d06d951b61d28398a8d738ac2cb5469882234e2a33c23b047251961d48307070e0cd288bc3ab222d1f3e0f287cea8c70e9415848e5819a23924b9c3a312e5090e02c824291a3070c4684d1385822c3c3708d12a8c30704a044039886200e4034545f8f661c5c69a545d8faa1622a2dc10d149d516609384d8a8af0ea435b545580a61082a29c2d518ed4aee95d864a83ef155c2af81f72449121e03f8083090d514604080830a3d051e0a384eca89f4c5479a544d827a0da2a25c6710ce6041aa24c0df0139511e2b684090b2551169f686c7288731bc60584f518994fb69f68b94a883504428f4f2d9e5a45b41f090c4800b033c0024a5d97b62972a1fc5990b2a15b421052c9a5920032a1ecbc90ace2f3aa1dc67d0cde0d9a374d2d70dd150e61b28141079d) (q (ReplayFast.packedGroup 6 0x7c01184511ec23e4e03181669ec3122c31d811304063a5c718c54b14823a4a02dc0c318ee03dc07c8db30d0e1a0c73b8e090276018c00f802300520bc402d8c8102cd016e6bd86630cd60d9c74382571c620984103805a9e7f1a0c3438bff136a087c5434c7798ee04ec03186870d0639dc0758e1b006e3c6419e813d02ca36440538e07245e1bb4793806901ae3b92793c13b0056006434186850856109476084311dc9029e19e80a7014607344078eab069a390a78cc6870712298474b4c778cc619a463b8d01827e13b263bc13b05e60bc431d86870d0639dc00f8023053234042a5855f0aae31dc2458f051a76356401b8a409e0b00d474ecec71483035c21b84a9148201a2680c0630d0a13e42158e9d0d0e1a0c73b866b0cd23404083813d02a62984768ce091d7a3522680cea3032a069c3c38d011a163af641a89009d3b1a1c3418e771d3a20d470b8dcd0aaa262c9ef8e0882771a1c3418e77003200a417982f119d201cc09d85ed04b23af445c814d027e04f40a880ff14c2157c6ed8fdd1d26382474b8d490aaa20d4a5e4ebd8d0e1a0c73b86630cd2056c0ae81550abe322e2768ecb128f3a7470888358d0a1a1c4a3883509e613ec5474835928e1a1c75e8834928f1a0c4a3883509ee322c10f89d8928f1a0c34284f309f6251a74ec683120222ec69d8d591a6e155445148b98cc619ac34386d786d23b4209dc2f319d2007c01186670cc60bc432588b90c5a031c2dc864b027618b400f80230052198c33586d703f63c141b3815b1d3a3bb2782c0290dae007c01186870fde0d346408ee99dd2225c4c58e8c9dd31a1c7728e971d42262a45cc2f100520964179801919d23ba43258073003e008c34186630cd61a140fd843d04ee22e41b683690fde056c776cd871d96354c76789009dd31a1c76bc3891da3298474648b98d0e053409e815502a203fc54f8a611b66376c7188e931d2e35240cb85551171167671c859d1dad3afe343838914c2337275ec4f715353a7600f80230cd619a491281e303be041a73cc1fb040513fe27f89a89c07380c7634e2b998a0ada707c02d003a2372701ce03085e10b477b4e038856380c6c78ed3087233a2701c42b0d6a380c6fb82b69c073b0c21a8ec09bef1a0c342841f00aa12141f484248073035ca5380391c1d378e1cf81dd073109ae0fc855c84cf09ac1338f3e841f083c11b4d41876a0edc55e4b718206062a55ac3b715692bd657a8b3707662e5a5a0cb4115f60ecc5d246f392aa24fc4ce417582ea2dec3698bf882eb1b1c3628b70815703c437b86f30df24c1405586fd0db235040ba4d6fa14e471c8d4905f21b609bc7dd4d3181ce345e024807299cb2bac20f486d99a633aa422c12910d92086410884490db0eac9a34869870e288a433c0830c15215605c80b70c71133e25784f7099d2086410886d10d2219c42a8cc7851a217e041807f0102021c7c78f61089605bc42f4a5f998e297a592c411164a135a62fc417090d316e00b802504753156225938f0a1930de16389ee986b19cc33e85b2984b01fc15a4c1f9a2e3f2a60ecf6b20d6066c7ea4a099c0628225fac07f28312f7e068847509492f7678c85fb1e4d2c060cc81ee873b02041d2839c958702041d18ac2954f19bc2ca4a99882e38ac5094a958056130c540c51f29321462536c0830f9929261d29463147b0adc071809a93f715bc1148a12828713ec0a149d78d922e824e7c3fd19f5273632485f6938b0a9c9ca8586938726442ec899c935b1b045d249699e0a0dfc53648bb8d0a1a1c45d8a8a81ab035c06a8e789203240488949618cc619ac3438c811b964fea4aecdcb0b69240648086851d71251e61c821f138d2406480814303fa494a480c68721e922ee7528a92906f258454c821d13f5050e084814302d21a1c41b8388913b251c51e821b13a920de084814302c2051441b889d0a021b4c5d1489d8212050c0b08145113a20da451d2f3139522762af889c88fb11f46b78588913b4bdc62d48378212050c0b081690abe20dc3428ebc906f1a14343889d1839050e0a1855f106d050e08486b50996228c0a1896911761a1c2af895d0d0e24024b4cdf70876378a480c43b12023afa4aeceed120315544c548bb8286198c3348901099622ec4ae8e9d02aa36642af8eed28c207042aa93050e621f2c0ca84ed297925760a18901099622ec33186870cd2257421d8e8b1d7e157c0aa85551b0613b4a3081c115264c1408687310f95257608486b51147363c0dd855f0d0a1a1c540810d1da2249428188a29177198c34286691bb637dc6f181550876157c45d49018abe24046f249578aaa385a487c6870d0608dc35a8d8f0c3a0ad2480c90102aa3a32480c6630d0a19a42768c1d0aaa3b1a41ac6830d0a1a1c61589bf043e2a32419c5ed03f507fe2af883503fe20ca45ed2970b0120ce41980c6917713b427c48b7886610dc75f48a7857e0922451cbdd021a240244bcea1112e37aa450c55f0d9d225e2a785551dd1225623f8426905f1a0c417892891270734a04489181ae00e2446c47104ed1dde0138776911307e49ed48878d823e4a440c66716d921fe342868717c62a1c0868904907b1b345b548378d0a2ed241ac6630cd207640ea84ea906714e42ab483196021b4c56e482f8d061a14487850112411dde3418685002e) (ReplayFast.packedGroup 6 0x3a5c0f486b505be0a6475e8e0924fa06ec68c8e53019a0674472803b0f3a20bc37b934f0db6082c2e38e7b1a0d029e0d780a7053206f468e8d8711d2354a0dec6630cd61a1c0ad86d6835f01a467441319a4e36444748d5c814f029c33580690cc61a1c32588b907120db4674815b0f9e3bb2053c2ab00d2192445c80a702623332053c1e9014e19240fa82ab00d206bc098c85b026106be0f48cc319aa33bc03d80db09222d2414a8cf2826307a434186670cc619a42de85f30abe322c0ad843e814f192415580690cc619a467e855f09da3bec45c815b128d01a600f8687048e1bb40988389067a01a41a6834f014e034c0de8649035e203c0fac2c5059a39aa0d7c0d300ae38a46b881af1c7e392c03d81c1245e2e6a0dec0a701a604c4343838900d20d3c1a6833d0dda091c00f8e03294e1b9c14592d9035e098436d8e58835f1a143438d7100ca1b6469f8da9035611ca053c1310d0e0e24034834d014e0cf41238dd51ba20b143c3880e80d3029c343813107120cf4376824700c6007c34281af037a05842398195035601a46d68d751cc637543fc85551cbd01a637680630d0e04c40538247071206bc0de81610d0a007c23981ab067a0a6410481f501a601a20facddf1ad207d46d040698dda018c3438131014e091c1c481af037a0584342801f08e606ac0ca833d00d235fc6db8eab0ff215547534069848e082437680630d0e04c405381610d0a007c23981ab07120cf414c80691b2237140fac1f50db101a612382090dda018c34380a702c21a1400f8473035600dc14c82751aca1e2c3a68753251a1c0c034878f1c0509d60e186ed00c61a1c09880a702c21a1400f8473035606541c4833d048e09d474d8731260a04dc14ac55f106909d60e1824704121a1c0988389067a0a642a58555106a04dc389932b0f1637020dec33d029e0d4c69b8d431a9a34fc06982c7101d06be053868702620e2419e824700c604240b08353035e157c75e41af9bde398c72180d3058a203a053c68702620e2419e86ed00fe091c00f86630cd60bcc178863b02b2054c0d7854b03f207f46a981bd073e4ac41b68dcb09163c146c880a71d563b9407680d71cc6088e03d8c36837b19ac35a86850d0e0a4c0c6839929220d344b0881d04c238e20d7c1310d0e054c0ac8389067a1bb412382f3053206bc6ae8d431a5e20d410481bd032a069c69986d9174e1c641c692931a9a0d344208d3e837b3a4475181bd03ae34cc09b8d4d03eb1c4c995878a835f04c4343815307120cf4376824705e60a6475e8e631b22082407680a71c0e1c4c99581af1d223a8c0eb8dc50f163aaa0d7ce630cd60bc414c81a7073e37143c592b11d5504c63438685003e1bb41ef81af00fe091c17982f1053204c4530827503ea0a540ea814510fe06540d381fd0de2398c6ae8dc50412088c3eb86130e7121fe24580370c76080c2a58e9d1d9507d6343868510fd04c63438685003e1bb41ef81af048e0bc414c8e53041235244468195034e07d46d980ef0fe23a1c3c581310fe522361ef86ed00fe091c01b82f305e218ec446829503aa3a5c2458e31040522363438685003e1bb41ef887f835e018c0b241af835e11ca1efc55f1d1a1bb4031801f0d0a1a1c1ef847302d120ce1fe84af27191e1e06b8dea87bf0654343824704ea2984376803700c619ac17893ff02ce0e7c0a081450de237bc1ef83cf1d551bc641a896911751bb6123821904971ad415b424784963844763824708621bc2123c24b048e3472229c055084d091e763824b1c22383c3438063003e199c34282990dda1224123847508f23aec3c381951cca1e446a886070c923b0c2228452848f035c12346ed81ae1a0c34280550dd91e469b2911e88e7012c09644538d061a14343887f1206176c27f4279809e1a0c3428278827711cc09d85fb0f46191c22946f1885637dc75b46ed9bea091a2bfc48b03be016a255c053025909e61f4889484970aac708413b88e6523209ac6830d0a006c125405b8d061ad43438451007301fc62d82b6803f1a0c343863b1cee04ec63b80f701f2007c1c48159067a016c70d8d6d1b4a373436c871b245e1c0c3768e1701a61a0c34284370aaa00e444684aa80b731dc00f8159027615fc342868304f209dc00c802b084a31dc343801f02b2157c215847107120cf407b813b01d618ec02d94a7106a1b9c378828b0e0604d46b48d8d0aaa12aa13cc13b0d0e007c1c4833d18ee056407c80f70afe016c13c8dbb1b061b6491786ed116e529a2bfc0d701a637aa13cc687003e0e2419e8c7702b203dc09d80eb0d061a1402d8433294e1b9c378828b0e06157c41a81351ad21e3c6cc82790afe27044ef850113a91e3e31d86491b1a36742488daa80b71a1c00f8389067a31dc07c80f7027637147938d910f1e529a00fcc7701f203dc09d86870d0639dc0158019003e008c01486630cd61a1417982f100b62984089833d06d20d9c12c8d231ec2075c1018833084a384401b82751e7e1e442198f269ec331dc07b8f9302751e466dd87911b053cfe343827527de3cfa691c2f10052198c3358c7701ee1a1c02d8a6106d209641b38113027600ac00c801f00460bcc06b80d3019637ac34186851902075c10188330aae348c21284990902026a02dcc7701ee04ec17986870d0639dc704803700b6))) (q (ReplayFast.packedGroup 6 0x374621d8dfe9b8b0b5c12e4ce38ac6170c27b8ce29b83049c51a4dbb8bba1a6c2b18db7848a168a5e1c6991785338e671923a9b67049420984da9b5f094c10b4dad8ac64e42310c7010c4136ae34286b69b5317bc3294ce399c61eca6d2c3f52615167e2b185c50b3d10c621891de9b4304342694d9d8cfe0c3c188818b288132ce086819e9553107c212804f090929e6643816f126d259e554921b12ce0e0c53c46158c2a32b430c8cb28c2b184430a8caa996f32c465c860f196d1e6612f87989b330e1ca44812324b116862b386190b4136465cb810d11fd36362068a5683a307443294d8780f64d22274c4b7146a14cc274814b0ab9360e2b493069aff0c0c1904d7586ce0da416b86f69ae3112c3e285fc9acb05bc1c94d598ac62c2a6a9c307239126160a2926b130a4c54a114d4d860a1fea6a1d2591002048c0bc4d418f0e19eca4a464d8c0e19346594d3f856a08da699c3cd0c1534ae87190fb068e408a691c6c113e533f636189f499df0c0c70c4ced8ad61e1a670c5ab29253356206859895d3170c57448b9893222e2009c495002532ee014802d26b6281c2124c8b80a61f42642c0e1013d31f62f78e6c98ef17bc2ca4c7587660ee45bd4c738b7e16542e0477f87fa4e322ffc0fd1fad0e462ff877f072131c6183941f2639313e502822f0b2d30de07c818c97b7012c04d47ed843e176c3f64ad995b20ce25d6c4c50986483a5b0c68727c62b843404a5d94ba2d825d3c60b056e126c6d74b9b94e6326a5b0cbdb15352af610f8abd06452d6e014801904712d569d6858288db0e9415b43f187e211b25a4d2a3050518a6315862896872d0c3a24b1d87524f8c19c4b0b87fa1602583c67b046610742cb4ad78832136a569c62725512b06183838702460cda508c307070e284255fc3ad03692af6692858494b705144ab825304aa27544e084bf09d9275618383871422187c44483ce93830e1c4c28960930f15cc2d9498580a2011c0b24961805e0454a334957860e0e1c92f49478696094c4c494711e6a122a481c21f1aa923ce18385692392484a45dc3a914b522e61f4930e916f08042ae43a7874e0e62451c08300c20b64942489581061264638488d98e6313c642487f8d3e0d9a420c30f18e920be338867f06cd1d7694885670eb910c62188f48903b0184378480b896a4c923ffc6af0ff31a1ca2b47d7881613723cfc3ab130d1e761468fd28f1f13dc903478b83ca151a3c4c5790f0f118c305422d845a04ac19c47538cfa19bc1b2474d85b631f239cc47f265d1c6606d87fe80270f9c00946378c6218dc24d860a8e130c24a4346ff8162095a378c20d09150f7e15e86f0844b0984103803707be089437f86ee8def202c12c46f185360baa376c56b0b2d1b9e2d79434859f124416793208db70b249bc46d787524962362c06106b21a041f68101240a131a1c2c3d50709184e07288588b931904792457f891e2eb2282c05d01ce031a245c3ed16c111ce05880b30c6d0f7e06b806a873f037432284a886371264a5842c78b5233b2162c4d912fa2cba14ac5c91a550a2e4e483b5130909d656b8b5b07662c2a125cb0717820ecc5aa4247848e2b541dc8b1e848f0edc1da8abe84172b5c1db83b5158106be80c854d2039069e62893f8828731440a183b51a820edc85b4143959a140456983b9163904d65cb8bb90a022f52098c191021f0e946f140a799b20f6c6704069803e3602032cb9511fa043453e405fa62a294a02dc4b318a900fe7968f50803f06bc3438ed7003e00fc0ae8de4807f3a34032801f0d0e00fc0a8855f1a6e050c6f7403f80ca198c33586b50cd2058c1b4836709da017c708803f1b1e0ada01fc05d03ae016c19e80650d6a0bcc034864b10b617b471580a703fa1bc46ae803f1b21029e46582030aae1264240403f81da0c6c01f8195034e07f408786f10e121e7c6e2406983ae016c05c82f30c9218b4098849b1cf249948b7813480cb007c331866b0d0e19a40ad8157029a157c6ed8def14c20da402f8dcd09da1bc200fc687003e0cf476b405f808e06f200fc1e90abe019402f80a7003e0534765868700d201bc0de8ed114c2051412340698d0a4d64282401f83d2157c032805f014e007c331866b0d0a1a1c1788163008a04b403481ab073e082c1b38a611e323a4c7298db31d0e15541c68abc841707a40b181ab27aa082a123c68713161bc44ab420b83d2157c3438ee88263192421e4069837a092a02fc1e900be059a032c0a703d201a434186630d0e19a41c4835300ca33cc0b088f3199a157c67788350aaa13b445188ba80cb056c053868707120d4c0328d5d03d2198c33484ed041501960ad8687014e0e241a6835300c207a414c863b048e36440988eab038203b403282ab1b1e1c4c38d8e631c3610ac995870304121e2c6e28ee501b61e24111857f1de5091e0ad890109be082e342855f09f201bc4a381bd8d061a1c106823a814f029c71c41438286262a053c0a7037a017e02f80691d7e050402d848b028a07a43428687053218ec679855f09f210ac67780db0aaa262c2548cdd0f46053c9998cbf11ca3af465d82ab199906f605381e90d0e05340aa855f037a35746a4898b0aaa35620dec1e9014e05342af815500d21a1c17881bd13161a1c0fac6c51b15050e34286871202050c2798c12837b) (q (ReplayFast.packedGroup 6 0x2fdc7928047037a3c9c0038f050e1a478c05b80b500fe02040ad8f2d1e1a036ca0a8299233e3ecc8ed90a104de11d40cc91bd0792023a386c05d008e08340de80071e0a02dc65e8bf71e1a21fc198811f184a38647b2870d00fe51fc7d991db08ea211a79ac0f10aaa207e1f090208e1b01fc040870d1f76207c853487f846a08ec6129469075a12aa003cf25008e056c02e820d17ee3c3479681c1025e01640ab86730d3e0d7443f825924ca02dc0608d61005e05e411d83ff05320e7408f88cb165e35bc8bf91ef22a2476c00390a09e4f011c0de820d00ba02b40588f271e0903f607e8115169a08ea796c14d20ad3c9e34f8cbc9e4b3c34106934b04ae49dc0a682d902b6415c32891ef23c645fc8de919f0c820f6c1a08ada9e1f0f6c4ebc9d717453c360ab90d29e0b122c6b0832904753ba67308977841a011ca33487f998a053443f439d841a011c02e839d074a3a0c6188399047600ac2b6830f12ee1bfa771c55f03b2155a64bc4d5244131ae9e7855e9893399425585969847182c24d86068dd3308c64b8c6b09e63122033c1770dd2019a76bc3db05d107260e481c70382073483741c99dae06fc0e490149daf40248024c939926407c0df900e9927071c0e0907893d7066c1dc478597461e14279843b09ba2e521d3c3a7074123b66478c9280c30184017825904ae13145a647258936499439284c50dcd19364f5864d07062f2a428c189098a041a1dcc851077223b22c2c563043e1612768c5270a4a2fba69ed25b0d550d0e1a18d3c8dff1bfc0394ec380ba0114a574a0392a225b410e821f140506ce08981b29d4f01242134e9782a24bea731c1d70405172624885c88e1b45647dd829d230d033e01d80cf053a03bc0cd870c9bf70ffc8c54067806a019a65bc681066a03f424546158c2a32da6e9c07b00ee3e326e3c653090a038c6b84a7d8bde29f4a148d6096ab0b8410e8b549afb14546e384d89ae312147268480965b12cc0b78d7095ef484c2f482a90ca516162e3858495674c9433d8a1294f30df46fd4a4f82de398a51bce630ef71dec64e40bd817a444a454c2af0b2e2bdc3054393a83a293a1b8cab51659067e0728138817b0eb41d4819f017a1b340848a3521ea1b1c626810d126d02f605e819f146e0ecc1828e79075a0ea445493cb06e20c7c3b3877914f20e4a454c6cd033d02f60cf80bd111f1b1c3668b12904b1b1c36688a8817b0ea41d68e79033e28dc6be855f03d224f44478557074a14ec6e988250a7202f41008ab3018d374e3508a350296374a447c145111d32ce0b79222911f24f435084ef09da14ec29c888e913701fc159488f8cfe0e942af884f06da223c16882f31b09223e030864f05b232f449c82b2909f0f3c1698fbc904b2094456888f1136213c1bf8cb294fb29f42c94d7d8d8e067a628c02b003a04b2559c4510c5e193a51bc3a51db6067e51b8ea7033e52ac99f4a378d660e940cf8ea71d862acc1d68e79146a042414c831f0ece1de474b8c5111fa28dc5d74c51863e1dbc39186c111fe2ec492e81e90abd2ace17f8301060635f45594a3797aa05bc51b94ab18a12dce2ed85e516e53b0e0cf8a351c1a3aee0a5855e9d4f0ea471b419f833e155a659c16f28b649046594a7d940a08c42cc4977a8524daa3c0c16f09621e020cfc5231cf20eb41d483a50abe07a475389770c46067a4bbcea70abe07a473c83ad07520a6436089768f031e041c94977a43a23f453e8baf172a2b740b78cb312ee2322753c55f03d239e41d28523075a0ea414c8ea706de3aec360819f91fe2ca453f8bb11b22067a75dd21d11fa29f45d78065033f05bc0cf4ea7874a14ec05e855f040214e475381451d3b1a8474e4eb785e2193a753c0c7199f333c43a40bd828a1a8403080bd09da0f3c33f8e2e9d3b13b474dc82f05ae376a73dc0b7262a39ea74bd21d0d822ca253cc6c714f1238e56f86c115b921461dc885085d3070c06c82e9294a07ca1dcc8e3077223fa749ce93029e056c7874e939f8e05547864e91a47212aa73dc6a125be017a46dc6c118a10ee61dc88da8e4f470c1609182833f067c39487270ed6492c9ce831e9cf32b448894e6b99663132734cc511971398e1d9839291c70ed41d988e29cbf397c85a863f21b9397e322863d217535d633e8d749ca7464c8ad8641232d240e18189029c9719f4189936a92b30dfc4ac4e498b2e1bb4a41453d897a3a8c101853d0a3538fe09f8e0c920f241c1594cf589a633d46bf424b8ad62bac3e64247848e092a62cc6c918b12bee347868915f532d665a8bcc9c6329cc6434e2b822e04940174b01837e2c022d0c6910b412dfe15f8b7e952b117c54a4c9d86ee32726fac0291be905fe358817e800b072400249878d3a261a70cc04702f108b61d4822c814b4b5405240cb8196526a707c2d3256105de0cb81769c0701dc9a84dff896a490a3bbc07f0eed37de18993ea8487070412148d181b223426fac019245505fe359817e92a30c644a84d798d5e35e213fc68904fd2fce2ec912a97e302447714be797ce2fcc2948bf08a5f14bca044deb81c2241a6f4c0e11c9137960289256960303345804133838e04ca6f1c25b04b20cf415d89ee9bbf145c9134ddb8ce239a2219c62d253910c62188ddb086610b47a34ddba3a210dc7a244318862474a6eacde92335) (ReplayFast.packedGroup 6 0x9dc15a847f01820454111827722de1ffc95a422392fa2b1c95a41a981fe083421d805d185e095c16c82bb018a030493b934b0b36001c436842b008e06f42c7840d1ac201d42d980eb055e12340d491e90c7a18840ae8157289637a435286a9206645b48b191371f2e07341a080d104451aa682985e723711a9603d807d22a9179e0e6805901ba1ed46898fa108ea468a0d4c075091a10ec2c785b31ad6104420684030af61944a388d1b0b3610ac3f981a91106152c35291810c8a179a352c54b119618f435485e7873e1e943a886a50bcd1aa62a586a90f9a4042354c15d22ba1aa45e88b1106ee27c2441c651036a1ba20d4c1131bea512c2a48e710dd2397c0d486b68fe710ec20886511a3607a40da855f0dd11236248848d23b91f3602c90c12166374c7284621a19e47a4829849101b601640e0917b23b2453c66085fb0c410abe07f81ed02b604545c941ed8876040ca2541b58c8a18f48c040ff8876001c436820d008e01740a88ca5029a055407f81b52696095c7378c2f0182031416c8651186a0e840f8858f082201d40f69201007e1c942a386e90a42397c15786a907ae3c6c8e28b9a8e4b157428f8548855f397c72983db22c218f48b341f1841a05e411d83a9066907b62c784111ad648040f681f117a21b0c5ea41f18bc21b045e941ed934a25c44d189951342265c4d384f7262618448e641b5a8ce04f46b040aba386430c8c986a907c209f44d2408981120174023820d10da02ac9a594671c96220c1b340ab8206001c055815d1f5e06d48e190a52306066c0029156836b46dc8bc919b04fa1aa41ea89a4819b04cc4499092815741cc8618f71216a066c00290ae8113040c03881e9039206d46659051011207b405580cc83db4d2c975833d053223a47d741b5808e040c0f4805d041a21b40f6804311960abc0da41ed881a0ffc11d8961005e4f8c6178106819b0ec40f64089811246da055c0d922f10226076872f25ae426c3f9914c807707a40e491c320b64294076819700763ee4392918307b603640f6872f25ae1fcc8ab403b832e0834066803b03e202ac04483db05324bac8c143b1a36e0f6c8bc41d38d3e346c7068947105d040e106805d000e21b402388e50476358408181050b1e0ec43e680ff037a01c44bb815d1726074c72a825924ca03146b5865100ea2e848d291f722ae47c42fd8966974347944a1919a83a7074c2068de91cc21c3445192c925a92e4e530919a92ef37b40b1868106aa3ab2472c3b10f9a083402383a9045e519c12b8e6f05b230d419a888382ba43323e6c20d00ba001c4368e191ac2041420680431cce011c20193e30b1e03fc0de807125d623941e48d99070e35cc0e98ea30d6636a41d18f6323364ad42ab870d06ba145c3e6926512ee09f417286a92386455c7dc829d11050b964f8894f05ca26924bbd1832312250e354861491cb01c4975820d0ec50ec607f820d03d20ec4733807107924bac3b1c25705b2250a1d8c1e901fe21b4023805d0ec623941d88939837a0834a3381630b1e10347258d6106aa041434086ad0d5e4cbc00648e583d203fc8db887f9312058a3b1c0ff000e083402e934b04ae49dc7378c2f073a030415d82d91a3619448bc91e5236e0f6c0e180d9053218fc17687630dfa07b40f98195256a2b1c5d08b9309e6477a423c3db103618fc8f2481b977a4f045e847cf8bae176c73440ff90da0834023805d02aa03fc6b0817904760ea492c833504ae39bc3c1c2d918691c9615592ea83e3065c07780cd00764a6c0f887d88de312742a4408f8c821ba203ac3e9081a35ac234406180c2126c9884007800e10ac0478047037a01748f191e71ffa415c0a88ca502aa434c8de919f01b615540e183d703e61cbc39b86fd26661c0c03a80e725d60aac14c88e51f6501d686980db0e4a0d841ac81c31daa08348bf82c10a5e47bc93286e702022fdc37891db00ea206c24687828e4b08349a5825722fe0b648f7852f89221904254408f800e0834047852f2696095c93b82d923c6434c7fe91ef22fe45448de815d01da124406e81cd233e0d04111452fa3c60cf4003820d008e01742978e5504b2500493280b728ce358407591ef22fe45448de849101ba18d60e682228a5f1c942d78255067a023c003842b008e06f4106805d1daa434c7fe94670806103438690a100c2071c36c871b0e06476c246860b01da479c02e852f09c218d2030c0830936119c72580608a5f03b48f3805d0c16476c2978635a3d6127431a81d91272211c0688fb28c6b1f3c31a8fb30c762f7a386c4030102358408293f48a5f142c2a6852e87930e1c0b1408fa3c61c341e48cbd0e4a0cf406d81c103d204bc003804700ba25dc201840d02c626247fe80ed108e023c24d86af08cd211e8a891bd23b612341114725800e3ba21e4d1e305760b6416b82d107911c36106934b04ae49dc15d82d9079345fc8f380db038201642aa9151237a47bc03d83db09224af470a408f841a504418981bd28ce058c2c7840d06aa1c943408d6b098a4cba003c20d008e055c7928f2d025e001c18980f9011e3bbc0ad8115022603f411d9401081a232c6b7408f800e03e4075802b00463c3479681c11e4a0cf4106804700ba381c982873123ce42842aa87cb160206547d9823f01be2f6c3c6840d0475001e76a805d041a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xad2055c1cb008e17ac0bc8299041a08ec2d585a700e20f742d6859b000e06f402e934b04ae49dc74180b70182031415d8403052204d40ab815b0652050c0f880ab073d07c63578432828710ac291855d044641440a182810303154c80d413580ba011c10680070bd608ec12b80b70522072c20182bb018a03040bc85ab28ee49dc741934b0b4e01c41ee85ad0b3606f403181350a460abc13b81f10aba088c0c083b920a2050c6c98e9320361a040cb81ed0d7240320c0c5230aba3a0c023805d1ba2060423590510286419c81986410c410abe741829900e210ac192816305da07f411182af0286419c81e90330d7a0f543208bd2828715340a18af5168213dc64d42afa33640c482d83d5055d0bb61018b710a960a04175904485030a0481742eba0c2416c805904f20523f1435e84cb071a2cda140c28120b104d602e8047041a001c2f5823b04ae02dc09a8291a40a521209ac05d008e08340e58257016e100c06280c10bd616aca3b85a7000e130c09a829102ba02aa148c20d04ae031405b823b02f20ea40de81f1291219fc33c83f308d60a4424441358986152c10682570576031406080b724ee011c2f5823b1d064d2c0e5831902f20a642d585a70b5a166c21581bd00ba1abc09a81ed0d022d841928b71152a232c1758f57205a401c4f58fc285d70bac1408f5b201640a40678fc485d73f247ae900f019e40aa140c0dd0922190429787a90dc21c0417582ed0c4a40e482183830501130e02e8047041a072c12b80b708060314060934b0bd608ec2d585a700e20f742d681bd073e1abc09a820302c60c94219c68103db13140f644039a3612fc7b3439f8a82023e831905d206a023c8344135841a095c06280c1016e49dc02385eb04763a0c9a581cb02f2169c2d681bd00ba06040ae827703fa19fc68d854702690e16820808f20790abe4bc8785176d088e822902d208e023c8254135a0c6412481a8135207d06063578163157e0c940c0868103db130c01741cb82a23c720dac1b5160a25ec1c18ad4836b06d44ef8377177d06d61bd8379133904d60a183d5026903fe023823b0ad2248a07ec3ef283d0346015810516c1022669c81f080eb04bc0e081cb039e41da030c1c11c0d001e21d800710da10ac02381bd041a017407f80611caa39bc12c940124ca194419e80c505761704a3880750b1e100c20684111ac24f6498a80eb011205740ab836703da512c2468de901fa18f43228f9b227640dc8b980d10c6903f624680eb01fa1a9482991b9039a179c4f780d11f2d03f624680eb0ca217046b586e90a9603f40da80a309521e943a38223208640e4817827d0709088e0e691bf236a450c8c785fb0c9906d670390391286416207ec48d0e361c0c1cf84a901a23e52044c20d00c2499472a8088815715242ae403ba1ae00ec800408988761944450406181fe01c421d886d041a011c02e80ab0d3e040c0da8403081a358498a82af046a01844658113011237a443f89388113044c12a869f01120d9c0ae8abe811326240b181d70fe1018621d80ab0d3e03fc03080fd02b626240448ff881fb10cc0308223041a017421d886d036a011c055810308064c542d7869f01fe06f41b38ec90e1a3b0c0b180fd22f110ce1118047041a017421d886d00e203fc055869f020606d42018d61262a0abc11a82df0569018621d80ab036a0174436807101fe1a7c023810308064c54030815d06ce1d34219893c851f09f44f889a306fe480a0d9c8d7035323041be88fc82ff4f5c55640fda462383a054ca8917090186023820d00ba10ec003886d0156040c0da85af037a02a4321806081531c340bf8e8e80c30174023820d015610ec436810304aa06d4201840d00c24c546b0869f067a03fc038842b03660d9c0b187ef01fa02a41478d1f1d8a11d425287a5260a06a20d9c20d00ba21b40da8d610366056c5049222844710ec05581b500ba0834436807101fe1a7c02381030806358498a82af046a16bc0de86b3055236a41d68ec304460574450450ba2f642cc8458f950aaa2c021cec4f70a02272a157c3871ae60454111c36702c61fbc2ab8e62836b0174023843b10da02ac08185af0d3e0cf407f8071037a08340bc823b28ce0ea419483871ae627040ab8cb707fe3a3c9b68bdb1d9206d40d4c1a91b1106d698287311bce3b3468f8dbd03321f2a0d4c6d91b79040e34f820d1cc216cc0bc823b0ae60ea46cc40ab841a01740818bf70155040e21d9277008e06a40bc839d041a095c16c934b01fe088a055c43b041a095c16c8c35035209dc93b804702f20e7411d80ff00ba30bc68d934b000e06d405580ff08760454081810681574d2c93b820d008e08ec21d8179073a095c16c8651018a0304003886d00ba00bc200850b02b6047c0c587251502151c1578e5f22f2211c055450ba69649dc106843b04ae0b6432880c50182001c08187250a8e14841578e5f22f2211c8db42af90361ba486f91f1214a142c44641b5808e0a6421d865100ba30bc68d82bb018a03042cd886d044600bc20081b484ef011c0ae815703e106d6246842b036a1884374854b0e4a062c0ca82772166036c25487a70dfa1f2c0e0902e84ef123406e839f0f521e9c37086fd05d609dc860904303821f2a13bc7cf048d088e023823b075210ec61a80c100ba30bc08a81070446) (ReplayFast.packedGroup 6 0x56c066813501f2050c28b91ec8287210409dc3a724cd04d606e91a121463cd486a40cd82b604bca1d833d00ba0fcc246802f01d603e40e4872513de151c176407d867a04bc0de820d0b5a17ac2d385ab0476047c194833102320a243408143038e1234649918101ba477403e89ef01e2428a03ac0ab00e233149a582d10bda0be41558134802b02ac01d815b02ae023c0038047041a01740be85ad0bd617b42d3823b002a0eec1988329025e10ac0de820d0276095c93b80b701820314741840303e2152406682ed00ea0d5209dc11f0c1a04bc19e811905121a040a181c702da426484b83e70275071e040920b03e230da09dc4912116421484c90970c82037409d416d8922016403c81c701e2172406d89ee802b00ec1068047015605f42f5823b0652047c08a81790b4e16b40ab808f000e06f402e801482630c948e840158c1a0834a3b8015010207c4098818c802b478484d81c700b201e4078914d23a2433476486810636475c24a80130f260054982816d1c0e036419e934b22f105f6306820d1caa193c0be435580b217248be42ed80f601e4844417d8076056c737808f025e02ac10682591d3a3a6c06280c1016e0cf4a008e550c1a055c003842b008e17c46b58615070a0bb42ae85490a12145c0e48355213603c436c871325ae05f48a6838d236d0d56a00812f039201642488355211601e40788de301b7036c85943558b92190403d807910de20ec1c1908285db18346b5861500b2151c1aa88df039a0bb48be85c90c8201ec4378f1b227d0bb68c291f321b2469c1f082ec870b056c097943b02ae1834215805d07e638ac01780f91aee0724392854706aa0bac46f8b3d23c219048be43558c2a1b244764341816a2b0c1e7432580b245e47d791d7219a0b0c24a81c108ed0b9e30a89671b16256c30c861109ee318a157c6a109da383433b867f008100ee003843d041a00ec737804728ce17bc49e4133855e477a044c44b25e100ee044820d000e00ec07f81330ec602241068007007603fc4c4808f025e0462148cba317aa14ac5d7428585c20b9c5284133870e4d2a068c68d15f503360f880d08077011c10685eb28ce00ea020ce5b289d00ee044820d008e17ac11d8325063216ac2d385ed0b5a26240ae808f025e001c0de805d2696095c93a8e83016e0314201829103e215242ae80d100760104066918128ea435478791be819b1ba432080cd0396237c7f492ef22d10336270917c8083010427091e0808303343899299026603b4020917721963c3c8d941339fda3fcc7878fda819b03340998fd081a30344933403b8b5616b4044898924ea083412b80c500ba011c047812f016e100c0de85eb04760c942d381f10a9205742ae82bb01624d2c0bc94771d06166c01d91e9025e10ac1428dd108d61884157c64122f50a1609781c906820a1415783b908e2232c52f43418396431446f8ff5212a065c48a4089808e022403883dd12790bae15786e909c245f48f0864123d90abe02c91df213a47a48bd80790b910a168dd84e12371084e109828517460dec4cb428586f20ddc4e842778d92268a111c34107b22b6c3648adc842725d457c8383159d072e46d8b408113001c106804701fe0224183878304ad060630a827f03021b240e5861915562f2c6cd8b5c83972abc62589f318da2d942e784f71a7906063648bc5195e2d5c6cd8aa482331a7c1de408f811e02ae003843c811f08340558e6f04b2030406281190a960a140e586730d42151c04785ef04ee060480e905d0aaa418a047c20d0156096406281190a96030473781cb0d42151c1aa866f0ce619c414280b724ca500472a8007011e2c6c109408f8be235ac2a58547055e00ac1f983a724ce11ac9928223011e06041c2815705d50e162a69052855f152c02e82af0427023c1c2821304450e16818854d20650abe71584da8427152c1c282ae83970a1408c854b041a02ac12c80c5018202dca008e6f008e06f402e83bd047616340e5839f042607c42a2439f8a9603140608e9d0a8d0e161ea83852075072e1068047015639bca008285077a08ec2f782350232152c12c80c11caa01c40de84ef073e072c0ae820306ce0eb433c87970569072e0c081cb11be0f6c80e43bd860e0e1c1b3439f841a4994a008e55055f0abc2f88d6b05da18545d18bd50a5241a2176c4fb13ad0abe82d9067208e418c81986410d7a2f4a142c1190a9608340558e6f008e0534a3385ef0d9d09062598b8a823308340558259018a030405b8e6f008e06f402e82af28ce16342f7811902a20d841ac814503e215242ae86ce823302ac7378047041a0abca3385ef04b20aec19e94011caa16fc10c824100c60bb40f4816307920dbc11a8299205e0e7c82180d903863b5c0f982850e6a1d1408c8769077a0f044ff86c126790e7e1ed904285db02ac10694011caa0bb41cf815d202d0e7e817904307aa40e2176c20d0156395481780ab1cde011c10682af28ce17bc9328d6b20a2416432092fe855f08340559265280239542158157029a056c0d74281832a39120d7d0512072416480b9043205e036c1eb81c30a5e4e6c0f941818a4606042a781ae8303060482d41cba06240442aa903281570834023807107ba17ac055946702ae22820a1c08301fa366209ac20d008e17ac11d825502f20ea403883dd150a)) (q (ReplayFast.packedGroup 6 0x2b410686ff0206023c0098d8f0c3a028c00a819f001e41342168479202e416401d80770aaa00f432085c90c9e21f2009c047000e363c10686ff0c3a01cc0588cbd0d3e169c05180b3015e02b40cf81bd00ba05341ac813d028a07c401785490042004a01ed02f22ea053423c87df1fd500ee0078047000e363c10686ff0c3a01cc0588cbd00ba02b408180a3007a519c985803b038601f4320902f194a45aa01dc08f008e001c03980b1197a0174056820d0dfe040c2d3869f016602bc0cf81bd202e379c1ac803a80fb003c0478047000e363c10686ff0c3a01cc0588cbd00ba02b408180a3038601f48268ca5236101f6216847909122f5a01ec08f008e001c6c7820d0dfe187403980b1197a1a7c02e80ad0206169c05180b3015e067c0de814d02b60abc8269017085a15540e281af20aa0d5c0f88548801f01dc0478047000e363c10686ff0c3a01cc0588cbd0d3e017405681030b4e028c00a833d0192067c0de8059025e003c86a90b31bce43242488641085a11e401e84a50f6a05b43d181cd20e24ccc860808b13120d5ca598195038e058a007c05900ee023c02380071b1e083437f861d00e602c465e869f00ba02b408185a70146005419e80c9037a07042aa80cf001e01f48c091d51db23ffc01e80fb02b646841f0881f1c2a03c4397872d21464ccc3a187190116123414091ec801f001c6c7804700e6032410686ff067a005430e80b1197a017405681030146033c0478555038204bc02c8077092227bc03c8743161e03ac007872d0f424dfc3e58195019a3fdc7f5842d0a5d033602380071b1e083437f861d00e602c465e805d015a040c05180cd28fa3992066c00702b6011c03980b1197a0174056820d0dfe040c2d3869f0c3a067c6c781bd060e046403a92d3011a42142859099053a1b6a047c015008e001c03980c90c3a067c6c7808f00b2477c066815b1f6245ec867919d23d201dc0e083e1026612443b2829d229d03360038d8f1f62477c0478015008e001c03980b1197a0174056820d0dfe040c2d3869f067a03240cf81bd00ee03647ec90d51bce03b424889ef039a073c86080cd21a103668ef808f00b2011c0038d8f041a1bfc30e8073016232f402e80ad0206028c00a833d019207040678fff1fee3fac2488479007a1c2c14e8fe6819f070403b80ed11ce27bc248807c819b0d5c0f88041275502ae0cf8162814708342c8817904760ea415a408f800e18748bd8047000e01cc0588cbd00ba02b410686ff0206169c34f8d8f037a023c14c8e6706320c1c6b981f1014605340ed8ffb1f62453c067909c81473d6414e9026811f414c003861d033e363c652814d02aa00fc7fd8fb12372433c0ce9436802b001c30e8014807707c43408041007502361068047000e1bfc03980b1197a1a7c0cf81bd194a26241ab813502c501ee90284f92756157201dc549240a004e2ae84f8800f011c0558013057632f42f585ab02f2001c1558015802a46041649134802b0af41619152800f0174023820d037a00ec0ad80ab00260aec65e8e850b5a169c2d585eb0476045408f8329011e04bc08c8075002a05e414c833d000e01ec85186d90e2647547da9333011901ee16490850db21c4c9998f8d011a452a03ad2a7038e52ca00ad1e505924532009c0ab041a01d4a0085ed077600ec1068047015601d4a0085eb0476047c09385ab0b4e17b40ad9277067a0d5c1ae8157002a148c2ae808f025e13bc0e78007085606f402e8289296604d40e380a3119611c417581370e26191c03d91d702fa4744009914c814716ac19e842b00f617ac0bc8299026205f203ac0ab0076055c00a85230aba01d42f686ce80eb023c00a803b02b6055c003842b041a011c02e8e551cde0964932833d016e03040a1807500f7036c24781cf00b201e4851908b20e24214320807b0afd01d60e791e522f2125c8cd90cd229a46dc06c8112802b00ec0ad8157011e001c106801508e201d41118e551cde0964a0080c1014603348bc80d92199050e12b81ad0356047c15a8234819b0334866833d23c2466c8a69179236e0f5c089849523ae050c84d86eb03261b62089c07b00b201e496088d1213606541c58b2e819b07040e690c28147056c0978e9d1d36031406080b70c1a055c0238113014607040e681c9019a431c0a1c0f90a2e050a089c1570226036e06e80da822712440ad8157025e3a7406280c1016e0cf430680590856011c10c805d00f20bb40ca811f0242044c11a823b1ad60eb453e82b5035635dc84582f905ce060217cd075211e4b0484342ed89220cf403c8059008e017446582571c06422c3a186410f4212a42a58547213d095e07c8143165e00bc58d8e8318a1088e05585ed127901e603c92f8826b020c34083ef1d8501d600a8471015600ec0038047041a01d42f585ab0476047c46591e500fb475423c8fb480eb00ec0ad8157011e04bc0038047041a395473782592802499405b80c1018a3a6c74e813523c90056055820d002a01f403a817d24ca47920bec5ab23c901f6055803b02b6023c0978047037a083402e8ce104ae49dc73780b7018203142d685eb0bda169c201823b065207c42a491cf044646ba03ac01500ea02ac01d815b02ae023c0978007008e083402e807d04b2500493280b70182031474d8e9d026b46048f480dd067a) (q (ReplayFast.packedGroup 6 0xc04574413182622fea1cac44b096605bc1ca851088a305b435b41a183421442219c7c519fd100e3e9871527310f9e0b7920887c3049c43443dd851a25ba1ecc18d186e2d6c384409f81c6027a1ebc563079b021c5aa40779a4a161202ec21d19be0b843ee873b00b9005603b8014855f01dc15741f180ee07c20f6c07703d90f2603b8402878301dc6f243bb80ee38aa1dcc07714f90ec603b8e7a875b01dc4c243a780ee36721cfc0771b31074603b81d0871f01dc699438d80ee296a1c2c07711e50dae03b8b1c86af01dc5d6435580ee313a1a1c07711290cfe03b8cba865301dc2ff432580ee233217cc07718e10bb603b862885d701dc24542e980ee1d3202fc07700bd0b9e03b93f4857b01dc50241ff80ee07fa15dc0771e9d0a3e03b8c3083f701dc0fd428180ee514a13ec077282109be03b8d5284af01dc9f1422380ee4c520edc0772699074e03b8a06839f01dc46a41cd80ee35820e4c0771901071e03b8450838701dc3f741bd80ee48920d7c0770f1906b603b920e818f01dc063402f80ee00ba0d5c077240906763438dce833307a40d14197a6e21f4a0c9c687075648b20c0cabb278905f608f8a9e82f305bc51b414397d603846b88143013105b62ab855f17d603840d88d7102870074913400b8016341a09bccdf043a0b84005c00b0fb904d6182868f0ee104ce2ed85c3136104c62e789ae8113159422584b107fa022490386610f660e3c3904119821a31247a9411381221212082c0a11ab60134376410397c64ea45ff40ff80ee0f3207dc36b16fd03b66958343067e4092047c129011e1e7a075c25f19a1036e049833881b3021c15340cf8c1a3152066c5c71bad028e2e38df0812719fc26c408f8cfe136a046d245063d01f62a4855680ef209403b887680f713dc91d407984e23c8a03bc6c110e101d625b86b880c3018403a8c9f0bba300203ac5d10b8e2ffa030c9b513be17144f3405d8b8e47ea020c0e51a2e137201fc56f041a165201ec89d106d004e0098c1e8077246c48a852b124d00862fd915e802b020476f4013983a06740cb8f5e801f0664002400b8e7a0a8a003c007136639745fe85e513b9001e0038c07295227c2003c5d51cba175c4da4003841a011c00386ff00e602c465e869f016602bc056861d037a017400585af2566000c1838d7303e21a0435c800f00260e8c9184013808e01cc9378118801f0174023820d037a001c30e80730166002c95980ad0dfe02c465e85af00060c1c020869f03e216ac0a686c50b26519a001c047041a001c03980b1197a187411d82351b1e000c010800f16ee1b245bc400f8d9a1b44603400380060174023820d037a001c37f8073015a02c465e800b0b5e187405992b3047616ac07f80130d3e005411a8299001e0cf40cf8d8f02b60d2c24586811032041454f8a5f004200ec01e88bf0bca24ca01ec5e30bbe230201dd06521c23efc474900280070174023820d037a001c37f8073015a02c465e800b0b5e187405992b3047616ac07f80130d3e00540cf8003061e0fb47618162802710249f94003841a001c30e804700e602c465e800b0b5603fc02e81bd0dfe02b434f85af01664acc00a8003033e04240b14003841a001c6c7861d008e01cc0588cbd001608d411d85ab0042003c001803b00ba011c10681bd000e1bfc03980ad016232f434f800b0b5e187405992b30b5603fc00a823b046a003c0cf8d8f02c6004c761906521c246b47df83ed04de0d5c8e5403b8c3a067c8c190d7234a0f848fa828f04fa177c4d24003841a001c30e804700e602c465e800b0b5603fc02e81bd0dfe02b434f85af01664acc00a800f00760d5c0e98002807701741f6848b0d023b0c0828fce8007363c30e804700e608d411d80ff004202b402e931507d2000a010caf70569000e189804700e649bc417833d019202cc057861d033e363c01f81631cca0654001854b0a8e14648fc884100264292001c299000648dc0098727230646948e1827d05d1004e8bd919d0c8a0a3a001d065239643847df9021039a000a007c0070c3a011c03980b300164acc0588cbd0b5e16ac10686ff0d3e02b40cf81bd00ba004c11a823b01fe005400781ed03e24fd41a58313288e058c72b84aa8007000c3ec400f80ba011c10681bd000e1bfc03980ad016232f434f800b0b5e187405992b30b56067c00980ff002a0abc11d8235015e003c1a5830f262a0c4c0b194471cca024c27c401586b205140f886c480271a7c056805d060e07c4020800f80f61a02005c05d008e08340de80070dfe01cc056808f016232f40818013055e02cc057819f00164334007854b0a9e151c8f0400f808e001c039800b23ca067c8668ec90c3a45e402e80b1197a02b410686ff0206023c0099051037a0abc2d3833d019202cc057800f092e12548f091d7011a46dc2a483db0a2e4084078909a801f0174023800700e602c465e80ad041a1bfc081808f0026002c828819f219a07046c78faf00ee016400a85a70d3e0cf4064861d037a1d0c4f780790e5a03ac076909b03de38547fc81950762056c1ab807480170174023800700e602c465e80ad041a1bfc081808f0026363c30e80a3002a0cf4064819f001e3d647b78fb51f2a3eac02c81c10aaa4d0c216852f0f4a1e84982874300160182007c05d008e001c03980b1197a) (ReplayFast.packedGroup 6 0x49dc74147a98f52087450f818114391ea64ca818113251e8e49f86f3043a27e23d0c30514c9173e3608b8686b31a1c2e7422d9426317c1ac8a9882630ea46b383550b2e19f411640618262018219fc025067d074e31481d28ea321143a847458bde1d123cfc3eb192d18a62b686288f330afc3cc43a7974e181a1c6c69d07190aee35882ba86270c4c1d3475d87021fb22e4c6190eb90be634382f885870b0c2e4433f80360cfa162d42d05891e561838a6286ab353c1aa428fa6a60a3a3c9c6c103911886310850109f6242a2a0c4c308d2030c59785408f1b0fb402984268f0b484c49e44d58d020fb426a94548e3334340fd408f908a023c38c879e868302dc1a047838f062fbc27b8be48f0713f42818c26865f08641978d470b1109061208b88880b104c2008405035613623b2c4d709ba12e42024763973a133c5c747318e621d223a8c129011e1aa626d82330d510dd627b84af06e91d3628084f715251af618086bc8e8f05a407b81668e8b10442cc4743a49e133c62947358a0213ec61046258c4a140462e43b9830e147a13ac3b9075209d2398c86d0b7e07ec88c4275845e1cb408a83388417082c13a472f8ace112c23c44bda52a12f2396c67d06160c34393c1cd14ad14be29785c30bb6267a390c31710a10f9e25883e68e372ce446384ee8e33104c200825687672bbc5c383b316651c4e77f8a2c8e1b339c88c41e183ca0784277470b9302269c1bd8ade8e0305bc799437986f60de44c146ff803a0262375c6cd0dd31b0456f46db87da109a23cc30508f11b669b0847a8d8b1b345c146bd821a33e235cc1270e111aa611581aa8d4b130c563468da88e1732330d3e5233519360868f528c5b1b043658b028c53101c2c94611812a1212080c10106cd180e129836480a3013402881ba898322cc4c1816f13310f262068488828f13040a3439d83da1462052c0a50e910d662b6856f080904761ce83c8814b0d6408e85bf014a1a7c90986290c99173e1d586b686b31b042eb85cf1821072636693091e61029608e886d0b7e0294a2381c906b250a42e6c1ab0b090f0624e855686b344642df834ba57e151432941c98032107430185bf288e1a0c43685930cf619d433783c0814b04749d891190b7e029415585cd023a16fc51d930b0ad2384c7488aeb0ca604742df8e610c5a484c34f8dc3000621b4179834b0392070c2ad434b8d3e370c0068b4d06960d640b242ab8d06192c32982ab0c22126c95d8e6d055248b2308c48522ca209a155c64b0d064c2c909862d15ee101c35b82ab15c1029608e93b10b9a1a0c43685bf0d3e4c2c90980550c2200ac20383eb07d249ac6ad91ff1b860be4001800d15e20292308d30b242601542b4869f0d0621b42df85b90c22088c129864b0ca6371c0f886270c5a3bd447d4651a5a24aea326c5bf0885191e93286068c87096493293268c7b05041b146298006370a312cc3309f6309a310cfc11219051e35081468c23164c3f185948bff19f42ff460390da16fc2cc8595083a0af22ffc66f0bfd02ae05581648bff0da41b3803f2801173636085cd18050aae3589311109e194c24282ab1b0111163668eb48087356c02184448bcf1ac40ce45e58d822f222f1c64b2332371a2d9cac71bc242e4463829302cd16be43685bf038e194a2c7d2e112c514be5dd85cf1339142e016801d047104ce099852e823b047428586c10a5d15066f08499098514be4f085cf194114860a583628a171b04099c5c30bb627a2098cbf302662fcc09844c3896e03e654080f90a3d1106057937c849f1a1435784b70d01047608e850b098621b4a55824f0a4207942f192a8849f142c08e84c3295621b42df824f0aba18b4317854103c607642af946f088214fc12985af03561abc2f2424f898614bc316824e888301bc20984408a5f163c08e424f849e14ba2c7c69f10da16fc2c785b28bcb1a1443685bf087a47f420082e68bc718b42f2452f991a1b3436585db1335047629782550a42130c285811d10da178c31685411dc6444a2f1c4c30abb16fc325452f8a42130c285811d10da16fc297855d03ca178c2f2c62f0a81178e290855d03ca16fc261850b0a5e0474436865105a615022aec5bf0986142c2978521023a21b4325862f0a82078ca3745418a8e491c06345218986444c2df932d049d0f8e1f18364897b4e8c61543c9937a13ec4df424f90da16fc45b864b04d6150208ec69f10da16fc0a285211f9a346c70684c1097a15745c6824f0f2a094c50881d9079201bc9aa8441023a12aa1e3c3c5078e031a2efc6c10baf1b344d345d58d82269a2aac44b16f9142e3668554880b04ac28543bb8832136426b84050775106625c81ab0776106426e458f8aea163a2dbc54703be147a2c7c67b0ae616161dd84d88aff121428c809103d9157633d85b28aab2dcc4e1455390da153e2df81fa8a8b49242af44239bfe108c99b43c18782136a2a0c62f018d14be31685b68987130c2ed85d31a4514860a2886d0b7e346c33d8fcd171a14ec29c8255018e01c4221450b823600ba270d3ab116d1316189944c89871b249b341af87520c1ca328387035e0cca252c495276d125e5f385270a562fa224ac6c10d9a2dea246c127158d0dc61b88ac906e231d458a437186e20ecc55a8ae689170c141cac28d072911e6146860288ef)))) (q (q (ReplayFast.packedGroup 6 0x20143b48846879309d4021807b0e6210641e481438abe2b440a18556883309d43988ce7079109d6021807b017a09d43418a612232157c6868ad10aae1adc0e88beb0bde0e246c7854284eb01ec05e8731007244642af855703f214e40e382b104321b0422290f50c4652d2021c7490d9a01ec88c841904ea339c2828dc10d1e1cc436085a31d7244840e48b870962112c385804316f6140c1fb86e2808717bc32980431f6e4b4423545058a661c6c299855909de43940a9897288331d24366807b22321c3456882750d1e1cc428284190d823ae43118a7f224207249118b870602523c258844b0eda1d9c38e86f508f63694a1e441980f6446413a870d15a24cdc6ad932f0d8244840e48b870c46112c20c45058d82188c40f42758d9a24f403d91190e6214142aa858119ce08bc286940f0d8209d490993751792096c75c8b872242177c24a82450896140c8974581927a1cc403d91190a0a1554360868f27622b4452c8eb914fe3cc46c891210602523c25887670ede1bd4399943d1b4a13422aac5810d8215543ff85a38d823ae45e08f31170e44844e783fd0962112c3e987db0efe492c39592e526b9168628181808b031b0453f8bc1296e177a2aac1fd0ab23ae45e08b870a4614cc37291208a1b14cc286861f0e351436299871b09de053c3844505a23201ec99b855709d2528427dc685017a36ac4fe84cf8796003220cc3891f3d0f2636592f5153a289452e939287271b2c52e407b8d9a01ea0bec1fd02f90d2e206850c868b3cf47a085fb1e550c7e6c687f30ade4e0c1e441999b1e216c15c41918e9a2a2c27d8a8c826b0e4c26e843b0f5101ee03d87488263317c4fd8419264901ee360870b0d8204c488c8199063e04d45b5870d0d1e1cc4355807b174a20143f587af0d821a3c3988eb9095e48ec26783f502124c2c24a8191068a179c24484811dea111c327860d0bfa18042b38b20868b20143d7936310121c7c41b8b83132619746db41918b2e1c242b08d4d165101ee1179213174a08bc404871f100a1ebc34787c500f6133c1fa810910a2165a09ac5ef04ea0d2a098c31f03324464386868f091a049c09887ef09b2506c26e84ad0cee12ec1fa84171ab636ac3b183a3035a06443d49213026a28845cf8b9916fa1cbc58c4135826a13f41a2413591de2dd458a85550ace04d43cd434586de1a3c39886ab100a20243ac871f0b42297c0a9834514521b142828ba8868b159c3fd9053068a168a2aaca1b16de2da4282c44b251d0c7e530819922321c343478731063e15541c485810bde194c95f8d81282e4b4492485050fc91556398911903321b043f783890f5204245d287ef10321a3c35591ad100a20242f487690e3e34843d0431f8d1e0e2418f85550b032dac355880510121da43d7871f0f9a16045c447cd9d7248ec1fa930b0b42523c3d0c7cd12a91556360855506f30de475c431f87121b0434787ef0f421ea408490f7063e1cfc40686ab174a1fbc40cc4fd09291ea61c980410abd168645985a111f116064228a6e8aab17bc8d6419983320dd6360870a8333066422242418abe12042ab849903490666386911903320dd412086c10d1e1cc475c85550aca1f542c08d0716164adc1fa84950a1a2df427b87a884831b0434787311d7209042aac8050d560de627b8ba484831ffc12083a90aca1cc43ea87fb1a0e0bfc10c837906711436244823f087d0de61d485650ffe09043fd82ff066605642af4241a77e09021bac19922321a3c398812709b2137425683f506ea0de4182887f03690de61b786bb06f10dd622281270d1e137436083f50e6233ec3e987172496202435593d1024e12343eb84d9095a155c291912106ea15542864763958620821bad1211a062e1a0ccca6103321c341ba8a7511ee2e3c40c810d0ede1ccc3b1437583321cc487a85650602355410f899506ea265a40cca7511ee523c5c7419994c206621c9c4d902d2059425d81f90291043e1d2810e83331a3c3988199092a0e4c40c84fd0d5620143b48871021220ec420844487271a3c3d083930212136426e84ad07ea220a1c9c7a10d0a1a3c43e8877111a2e7453a84fd13fa0e4c58f488d8aca160499c86f490ef1a3c3ee87170e7e202443b487d8d1e1d9c40188779a421aac27e8a6e83331c3488c868f0e6221dc0cc84d909ba12b41fa888310770c0487a41998212066447b8a271076157c635876f03d2102c39181a3010e2e020ccc10910fa31ac3ed87dd08161c8c39f8d2111a627e4535855f010e066243bc68f10ee136426e84ad07ea1e84441c44510ff159445e47a18d0a27f43d04877821221dc222887d99f60fd463548778fba1cfc438cd2121e921be1fa835490a319f445d47c597221f144ca41319a9e08bc09888bb2836107412b42759a9e09d2423cbb524c2523c54e4845a91e23c2420c5650faa1fec67d84ad1a8d043e18a9231021e30da41dcd2114e918a6203825683a718a40d681d2906f1ebc25787fb0ace2dd49b18b8281b71374202822701b5209625b93011bc1207e36090f5088a4e4c516481994de28849c98b9c8fe717bc66a47f1845e104409847ef8bde2c923d0c3010f411fb69bb800c8fc7101c8c547df843e4b1232cc31d0cb21aaa3ecc257066516ee2dd85988b4309142d088fe8f9f102412b47cd94ee1f162b38db68f6b) (ReplayFast.packedGroup 6 0x2cd42798b3e8afb12c42be460f810e112c95245cb8d3209142e38b4519bd15f61fe88bc85c70b8c51543578cf60d5c2cb43e7808620c20bcc17916122b144708aed15fa171c0b7857d139d05e62b2869b02f2172c18283e70ee22f1c3be88f68b970ff42b28b59048a171c5a280a287cf0c142b38d4d0ee21dd43e18c9d175e0f9c47e41799662242460b8b8502f2303a1a2c0430d362b8c1a2870111ce159c2e58af9158a23845888aed11ca2bf22e5c567121a0c1430787710b96242a473c8e71959183e1228567125a1dc4307890b8efa242a1a2c043068924ce9088c388d371a6c57c869716111a6e34c869b18c924be53687cf0dd924ae62b8c2c8e4f0454393492998d232542798c44922f2efc4d2891717291c9e1158726807f096c24b803e8e03010c5868bcd0e0224ba48bc9171455247698b81d08363363c0d8816892370e5423c477b8ef62302245c48b129d245e56e8bc717462c9c18286990ac64b3c66f411d823a27644e884f3138d1c9e15e872691d7010c991477b93da253c4c689b9051a021c7c6448b93a627b446089d112fe263424589b88e0324cc5af4479923a242448b88eb1256238449793a508961a5c23c4395924e0b8448d89290e020c144998e270ef60e52380cae515da2be457e8b0d07ee13d4380493398fe05e4655492996b22b145a58b3116be091422580872236027c7c24927919e253a492c5ef03f5233e5058a4b142e233c0bc8a389247249448884f3122d246e6148af3187e271c0bc8b348f431364526867b0f4124565ad826288f3159c23c41b98c9e3bd4244805504c502760dc809d26bd237e46f8596921b2c9c3688b62921724cc5b18e691622359464142578cfa095c20d859690334ef475c41039032040a47cc6710cde165c07c935b04f90e561ca8b5891ef2d644958c7b149e2c22479cc1519462d4c4948b0518f229142458c60872b24ac6328c7b182e0e5452544c38a82367c26148f1914a208c4308849110a331c44c48ef8b0e11542b18caa91db0ff47b448e9945623f456e8b8517462c9c5d7848b1799239e3688bc691cb183c59643298ac6225207bc02f065203dc27548df87da390246bc4890133501c04c48d58d821b349e848d38d821b34890875f08962e1a288c4b30a2123461a08752919b0bb430343f383da0fca45fc083015a35c2230c0ff08c200ba31ed3ab0a92070c31e4867917e219a232c02f08ca0e3a465c43b09ad22fe33d94508a2305bc288409d809e02721c8c043034e28ac5e38bcd15ba2f541c88b2691774cdc75c48b7a61a1a92459d23103ba30da458c40b09112286594830515bd22763638bc6912b0ff47b98b0a91270e641e881dd8732077491846dd8dba3c223e7c41d0f9d22368dc91b1085a46da04ec09d0371220e8a09107053e3e9204ec09d015e499a43ec53309cd16066228581166921c64388c3d187521de2bb860a90e3312c6208c4690df479421b8f4c90a308040b34847978e1b1c65848458d824ed21f9c46507e5207e51e82b09033206440f8c3890831114974483b80864ba241bd2230d8e28ac0438b84904b069c281882195ea2b341da83b71571024e0938092903f0fdc1fd8c1490330fe41fd8c0c901b212414688608ff71b0c56d43358086069a049c09306691fbe13e860a88c311843054391860a0a3430c83908dc72fb428d42b994e62e6c718852518dd01166c7833b0572011490c46c5829613b2235c6af0d5a0034a38846a804300843718d5704f61b123f5c5910be51f96a2381ac8dbb38ec7dc41bf837e070422b86dd09251f3616881708f8b18044f6471b80aa1c6a3d4c1c30c9d1e862fa85948f3700ac212477f929e17745224767a65e003496a927b24d11d8e670864e8e9b188c8ce449799c235aa000c49700011cbe7448d6b0be50d1667e89f084d318dc30342638c0e182404180fe80f301e46ee8f1704ca43e203cd11d00f243a205dc9b70d8226d2010c02104c609941a24021817644c40109166817709a405d471d97c231a462284f518091c6e9cf842488d712242354497892e2f9c7688bf88dff358c68340bb81763cdc2fd8f288dc744446a2911a8d8b2f7479041f381a607ca330c4b3255518a6330919e8c47388c79d46019372112c4e945fd843a002a2d1c7110f5916061468a328aab0fec9c28ef08a1b1b044dd45058aae157c2f681d089a731ac26e44518faa1fac67d9373278d10665f5855686d712dc41283e90a3d0b9e5a8832505cd0d561d4855f06d605641aa43c99086157a021c0430dd50d561d4836b1a9e08bc4588333024618a218fca350f5109d632d84d080871d7c366804280f701fc15b4043863e01ec0218275276244641aa86870abe2b442ab816d0796080435b853917d61bfc57043558bce09d218fc07b008609d46e08731017a0c7c6a7822f06d6048c08a8355080e095c199836f081a05642af868f15061aac40287af07922ed21b5c22f06720dac33e8e9e87930424091811510de134a1b5c22f1a9e0ce41b5867d1dc10e4e9278e4702120fd456c431f80f6010c13a91190e9202f4343855f1a1a179c2ab86b703f2080490683cb0a7207443369471038e031c32784ed0c5e054421f85f284eb1d24021807b0e6209d41e4868310161c3418f839315a2155c5f5845114b20e2411f854287272a0c1c9868f0d56)) (q (ReplayFast.packedGroup 6 0x353c3a4828b0cfa1cb42cb87cf110e01142038256808b0a2c18381051a9e19f42cb87cf0e921cb402185950cf21a0c909867f0ce651ec1d48293064e43c40228a0f0c921b041724293820a0ea419d836f0ffe1b043a4921305160c1c9ab87310d5620143d781051a9e19f42cb87cf07520a4c1c9912085271b345cb428b820a0ea4199828b070e010a145c6ed0ad604141d487ff074d089679c9123232643ec3118224845b0e1c40041cd904a0dc2082d3b1020a046e9098748820b041408d83870c3d046e082811b039a059e63b893c8237046c0828683039a165c1168167023620f20b3c38710021acc1838e5b02cd08b6360822c84b7216c9f08d16845b096c082838710d22b0408a81cd0b2e16542fa822d02360a2c0a191128517444c13f83f50aae148c3668b9720da2e9212dc105070e07342ca85f50b2e21a45608115045a2db40999112845b041440086b302360c1c341935b1ab6135487887ef11f21b0446986cd0f261c4c7c7420ba4924f820e6c56f0ada0e1c4348ac1022a1dc410a88d082f3213c1b1416795820e1c3ca814514220ec419f926f256221640b3413785162652099c5570abe0f24100812b8686121208dc3e1020b04141d186b1267504160828009045a1cc402186ed07ea103436086cd0bbe1bac49e8eb9092a1c2c450868f2426140c3558bc9100a202440182450f5e1c7c3b98349099a196c6db820a820b29b402140098012041436686c1008611142ef92230dd624f45c38a2d023637045cb83fd1a6a1f4c3ed87110e564a3c223860911b218346d68bc8820b1b3436080090796010c2ef86eb0f2624f40828e6d242631f424b8bc916f609147c08dc1104a3e1a08dc1330bb617847448ca68013046c0958009026e0a4c41b86c702f220645df40098236069c1e5812b001219f42cb8d5b106e3e9a0e5cc0d010e28ca095c11b001219fc49b8c1b14aa021c0958ca90396516462683fd02f30f2c0d38f791ab6441a095c11b00120c2c33e89371836295404389f516260f2c0d38bd50da232e4909859704b632c46ad82451f01046e08d813702561b0406881330e16111475c86cd06f205e209bc0090cfe516208dc00902360c3418580430dda39b40e685bf06ea0fd436080d10f061aac40287af092a3ae4366923d1749046e49780428013002400c80a1026e0f2c0d383450012006409b811b127a00ac909927f0ac215ac1c8832d124a444a196c1a70796028421086c7183629546268c0b07ee220a09bc043017e046c0048019014200a412d86c10bbe1bac3668793179209141bc8f868237002408d84bb09b100260048137295a0cb41e581a70f0a0d161a28293106e3de21a2c937183629540e580871ef10cb6095800885cb1c2c58b85d6826f00241e581370f0a04ac0d3893d22260a4c282841f0206441a149c1cb0d8e26943ba8a2a839732a49d78a5482f306045c3413780121234095878509b212b449e8e8911e623a4911875f2242487c3638edb02de10cc52a412b808602fe744893c807f072c27e837080131a1c35181790d5e0024095803f0f1a02fc1e5883b008604dc0d389171d72091c1fe91070d8e087452a40bf80121a8c0bc812b007e24f405f8292848f1b1c4fa40bf86ea0f2ca5680bf048e1e4c7ce42478d0e0cb4916403f8d4605e4004812b0d0e0f2c01f8043034e0d149ba812311ed00fe351817900121a1c01f8123121104ae35786870256093c07f84c2801305e42468009127a091c149c917222607ec2df86c7126e32a460d8a5513ea0f5c658424782f2123400483cb017e444c4708292817f091c41080bf0d820ff41d942938abe0a4c36086cd24460de466d40bf848e082c0e58ce3104100268898179091a0f2c351868705ca010c0d3834526ea249447b825b003a00c49408a8106ae356c3bd8ee303160e5405f921f00121c741f893e7113a1b1c2b3839087e345148a384751f1100267d491cd2292470484a8cdb0012470a1cac39527ce343c9ee4395a26643b412f9114868b0bdc31882850c2a45ca172c6af0d461a1c2b586810ad6155c289860a82f30d1417286a30d0e0e5409181790d5a03fc2634395824e0b921a2c2e50d461a1c09383f100860d14474848b26ea249ca07825b08f20e546d485ef0ca10fc6356890a85cb444c19c82e5127a0fc42bb8179808620ec75c8ae3091605e438045778d461a1c467857709c2157c0fc855705da520430448cf8d66131a1f8c2e5127a0f2c26c867b1dc6157c10088cd00864ba4474848b034e233c10e86c727ce43b2172c3390d661a8c34382e5124a239446f890b26ea0fc4021825b11d2122c48d88ce91cb0ce449283cb0d661a8c34384d90cf62c1c470859511ca33843978e7f008623a424581a7119e343c3d0c2e12265131e34084c71b3e182a172c3390d661a8c34387a112160d12142c28505c9242e2b588de92130af410b81f085f307b417c4215842a0af405b825891ef0af40f848e79662112c5a548e591ca1a02011c023004e131a472c217035504de5188c17183226e45c2813716612386642855e917b05742af4831918226e4043894e85c7217478f825f1e5d0a161428bd1050a0b8a3becc1518f2112c6514775843a2efa3b8c115024600ba201c4031a0d1a6e1fb8faa87b30c241d1923103ba0f6234ccb85179a112c5d744f3969e) (q (ReplayFast.packedGroup 6 0x191c135836302822332135c84f286209aa2b8d27306d115062d589fd0a8115be3a18b97070627222b0c38312bd150634f88f506ca16f40a087068a5f030406186388a3b0f3c41745139d120182288c70d01991436176864a892f1cd449544778cda3c021f4c6c112a10dd601690e6819b0dd4066428396da0d0a0c2c3a30a19033649e80cd00861ab40c286c10d9a177c37591130ff2095c516821d17920e3c2b182450fa62d0c141871105be4a84233438f9792269c66f8a2c84af15c431382570c9d033649e80cd030b170c2ec80430d821b3423b418185be194a066c74922260fa40c080430d5a15ec0c2838f1d124d5c0668dab017a11ec241860d22421b043668bc911422e942b18660819b060402183e91d1206148908eb921ea1b0436686eb0962269c0668bc8871f0e944fe88810cd6224a0c2cd0d08c6125c91f8485009e0254156864f1a820e3c0c282ec890717cc32543e980861b0474483e88817102c2ab84d709ba157c18d8843090511463068450892f118ca2486690cce146428f860503be1844176447b8816134a23cc60d25510cae2318485255e35c20c0c57b0302444a180c5291225060624b81810ba617642ed8478830324f402186ad0602002410c818107521ffc6d586cd0d82177c37591211d721c2c9c383fd0a0616245bd87d30fba2b4c388873b0a262f220c0c0430d5a0c04004929f0a161b043c9870b030236ac19583311f4604d651a813483031bac34786c10e16177c36680431d72114c1fe81811f5a140c5bd8ad308f639bc2884513848a2d242334511848a3e0a286c973061222ca180c6cd14b21b0400482191b4e010c375893d06023a245748bc8847b1ef411e44d5a82e2fd2004c03f00121112050c0bd075d016e295805a8013028400485cf07061432004d1190d82028400484d507c2362a26ac6cd0d8202841b78009014a362c40084c71d722e944d383a907fa1e3ca2f8a2c898f28444ea82d712ad130e1fe84d08143028424bc6cd0b9d122e0438d5e8143122c00486cd0d82177c1c3822d15820ea40508793145a08747bb448b8012122c05286c1092e1a1487b86cd1e6227f451684c31c3e37e408487db0e561364563928f0cf64484223860b08961d7a261c3f507f20dcc24a44978012029436090f70d9a3ae46c883fd134e087c70e448b8d9a002424590f7014a1b045948bcf060649346aa448b8d9a002405285d50d8229fc10f86c1165224f41818cef15d20fe423bc47717910dce26991128013177c004837b0dd5002636685cf0d9a1ba42ef85db0d82002418c821f06020dcc1c4910315d21db438b858907f2125423dc93d0bda2f22004c5df0bb61b0447f86e90d1e010c3568a7f10f624f423d8b7b15a62f242b1848b001222841d487ff1b562ec42be8b9689171a1c1d1922c88f7010c2ed86ad08560fe423d83a91b5616845cb447b90f600fc9848009145a1c2435c821d295a107c7bd44798d9a010c297881b15a6264223bcad309290fa636686eb21ea2f241f48a2c88eb08840438f7e88db158c2e544678b8e36b2219cd0d0a090dce1b987de861715d41854417815a15fa13fc56b115102a613f80a88083055c02044158d2217221f8c50302d10fa6110847687af182c611846687730ff42c4411b8102020c28e403f823600fa1cec66f098a0af21cac27d073900fe386803e8723267c1c08a7684ff256490b403f872a00fa127c24f07060dfc415424f90960e04416403f927a093c1c88745007e52ac46a424fa2261b041f4839107ae1cc4127836104fe1aac40287c10772234c36691211e622e942888b28877310242a08ac6849f0e443608361049e4b321b0c5970cf6135a127c3d70d0627f439883e904fe1aac402875907ea093c469879308f5093e1eb839108121e4420e86b10d0600fc3a28cf106c20af4017859504b6093a1b0c18906d5093e18784b7049e52441dc821704a20d84a5188511b090fa61c894ab007d0f5e49e9119079329b46b583b38516157a1c8c391072b0114a134391872a0e441d3c6c10d9a0de21cac93d072200fc0a28395110d0e46022873107210e567068c768727364453f4391a1ea3ae40b48f3084ef1b3453d838104ed0dc6043844b15950d5e337867d0d060d941a2813d04290d2642e82e31e290d1633d86751ae90cfe360862486771a945638b1b07d21502193c6c1064d0cb628f94970a350c9e3648edd1d6605a449a430b862236ba172c547093a193a112c5ff0b2907360a28e0c807f4ec401f4199935213f44de4169821a195c62186aa82cf10ec0b48747095504960738d1700e6049426e40d1a6c24a3a01fc2e5007e02f402186ad267500fe02186ed007e15ac20684170f0e20f40228a610e62010c37682e5007e034435588050f5e0e2420b83f50ad6059c1e591951042391c8904167874a0e9a01fc2e5008639b437680450af60c9c01f80bd02ce125c0cc8415103d06665308389017a0c2c1e58299039a0664112416785ca00fc05e830d008500fe19380430ad600fc0b3883c807f010c0228a6107120c9c37682e50616104401f83cb231d0c9e022838914c24672186c6ad1b550c2e524804f08d90b9688980430e9215ac536855f04ae0a4e327828b83f208041764257a70215120b1c16902ca07540a440e59a2e03940b141058ce619fc43e4045820a) (ReplayFast.packedGroup 6 0x444c02384c7071a5082023c1971ae6444c183868700460dbc023807d0dae0ea40d78109022a048c0938801005a15cc10c816515c624f405c8093017f3ae43af8403243d024e10b8ef50ca61504327407d808e444c0cb8307004615ec1b7807d012649646a18ebb11e9024e49e857b017e08646b983a306621414049929f274213742bd810327723ae40fb92230ebe487c22a80870fb63e2c39993e726c62112049c5050662024c28592e7091201340d8407d832e008c1b7857b2226011c18386871002187c51183e115821acc08a856f05ce0c94017816507d60fbc305824718d61204081807d221243bc34c86c727cd01f610e93b8808f065c6b99113060e008c1b781790432011c36b83a9044e0424093807d127a1ffc5718185040a03f40c785bf257e192c29788b3079e110c0a68362831f0ca4188921e830b089c1d48d73060e1a1c2f3821708ee03f477a83651f7a063a03ec1851279011e0bc8219032e35cc8898687004615ec28580470662048c093922d035202c4994857b00fa085e35b85570d5e2faa0d4c2630af606a42a2864e80fb109c6358204808f05e40cb8d73004615ec02381a9042e193c77a807c842f15ec0bc836f032e444c5ad8973008e008c0d4821704fa03140608d730432183416d8f5503f616fc2ab85491502111c37f875e80fb0dbc2bd8197222605e45ad8973008e008c0d4821704fa03140608d730a16086432782df255a3d5403e8a81088e11a42f184890b7e0fd447787d30e2a4ee4423875f00164a445b34217841a0962023c19706de25cc0bc9113042e011c12080c10c56193c9568753270109064b98217031e19bc1d98606840b090475c418f860e50e42b8404786de008c0cb8d7302f225cc10b85f90af62d6c2e085f1050a0bdc1238fef04ce08fc0238f9928ce03fc48a820504d244e416d80c122e2062c0c7908c842f083412c893c82f3444c0cb80230af60dbc400861f14460ea410b81a904fa03041ad855f029605e21adc25104b109f62a2864f04c70f0431c421786de065c889835b1582288c08a80ff060e098c305821704fa126c01783f30c7a155a1adc19715820dbc511811501fe444c323826304a20ecc31b4329988a32ac1948c18835317040d443119d7220cc0fb4259a4ca0964168864e835317c414282f70351091e12389a4835318c40d4430384aa0d6ca1741a98c2a46320cbc023032e068e41f884d06fa21d20cbd0f52226339c0cb85bf222607ec49e4197832e11d401181a91b16444c36389a5043e0c0c75c80650b8624f42af843303d2211c0d18b468607008c36389a5043e24f4342855f09a6155c4fe83f529560744593858912d217b418187dd0d26211c39f8b3b1afe12b408484d8832f008c6c585c90046362c3638845134a087c2e280231b161b1c4d2821f108a11d449e9113035215ec1b7868513fa2c9c18880a9295622dc1fc896927121624295816f0966065a188c55f0776155c77181d10622213c2f9869f0c0511d60119113127a16842a984748b971b1c4d244758afe4f240d48d8b0d8e269423a8eb900ca172c2e1c0a907fa170a2e5c55f086607a44238cdf03471f6c928872307ea068c042848888eb15ec11b855f09a611ec64283f50152162404384750fba10ec39e8f0704f60a9a2d0c0231b1616842e4c6c7108a17744d245a1927a008c2bf93c90352362c36388450b42171675c806507f6170e92885888b43362c42291130af608dc2d080a911c20fe4043847d1efa10dc2af80411e0d16862af83bb0aae074400d8029062215bc2f9457f929e0df4515457d96460cea2bbc9f30d8e268a2b8c3070ae20ef222ec0b308ba35c2201cc9909850be62258817060643d2120c84703ee0be41208844865712bc27a8d2c83ef07dc5d142f9981631bc65882418b8a155211cca9b1d4a2a3a0dccc1b07fa31320b6c3c10c9d008e0b68017004a008c2bd8239049e020c03f8d73090a00220b6c57b02da509c508895722260b5c263838d197905b601180a50af60dbc17c94271ae61b043669113127a177c5d28a2d0bce08740498eb902da155424a843304822f241fa8ce282db1b043668b290bbe28b410e893d22260cac3af871300164a8c20140939ae60f84049848d16b6157c0b6828b037115d698d8d708333066427b8503135515be1928dae8a431a2491a44e18af61e8a17cc0a505f2509c6b9800904321b043668eb9170e2e941fe93850f1d0be6011857b06de1a1488c82f9060e0f8435d8127012612345ad84d909ba1acc338881d1dc60d941e780c500f90be688c80230af6339c11b8008830b1ffc270818482cb1abc17c40e581ca05921c8c39106fe0e0c4b244c5898a00ba07ed265198a193a011d1190af6008ca1384c7284228441a0838c80df051468d8669105e376c74d8fcd03c2094c29c82af018e01bc4284023a84e0ea4116821906de1b5c0938109014a1ffc01180fd0fd215ba07ec7490046509c3ff83a9045a08641b786d7024e042405281af0ade02e635680fd11b1008e88c94270ffe0ea4116822706de1b5c09385750102020c05a80b701720d04011872504b214822bad119284e1d243ff84e1075208b41b786d7014a06143ff8219024e04242b7c6a70aea1b042b745758f661c5c135cd070ebd06163ff83a9045a089c36b8115024635cc0c280ff16da))))) (q (q (q (ReplayFast.packedGroup 6 0x4c618e90f482470a341518a152731040e208875080ef01dc53c41018ca6193c2df845081f308843fa40f78f06510a072c0c1015e0bea068cdc9131d031606292288173224c1698e82812700643cd40478a7e0ae48d540418c6214fc15c8615235d008e02380411586008c1a0809314da353c66980a88157049c52640a9a82e20fc43a88ad10c2212402a83b50f41024e41c886b0706227a023c0470081015640688a4808f093c0d140418082011c02a80930cee1ac4508895704aa50c4506409380aa011c02083070d0e0dbc8938093070a15a49ec826f0b2a288c2f585bb00a602a40174093808e0104183868700aa449c1b78a1112ae06bc1298d430ee20e8c055833680bf17b42dc4055808e0104a1084c72225011e020836f012624f4023805f261617a402a86b1265a51c4578865280ab024c34f80470ad201041838687127a484c9858055045607c41b78b4d05d61e7c6fb810112e602ae0018302815315a4183822b1b5d024e0208d730082011c04980ab046602a4393893c81530dbc020804700be02ac05c929f01ee02a405280d10d821b3407240d1a53e164436081aa815301041b78047017203dc05580d100be4a7c0548eb881a3011c02080ab04560dbc02f8093046602e407b8115057a0cc4343944902122b8c1fa8eb90fde040c06840b9808e02e4020836f00be0d2a07bc093024e010205cc36f0082011c04980ab045608cc02f81150ee2074c20385f508c2235a055c047222602ac049836f0082011c02f80b9295a187c022810907c2048c08a943f057a17d42cb81b121e249fc1fa83eb01f22b8c06880f702074ee490f818f244503de488858103963e32068cb79172a2e1447e8ba314561a6406840b980820dbc023861f0126017c0918115057a074c2cb840d080e17d43b891130abe3b8c099814b109e09441b14093808e444c04980ab924a24f2049c36f0082011c02f8307066e444c049929f045608cc0d48973127a02ac05c8b6b0706066205cc5df07061b0447f93091f6102ae0d494450171024e18383370466017c1a58093015617d409e81d281cb2e5c47f8b7b26121a6c5c340b983523ae405c86431476092c1ce8aeb0b264ee41fa923915022b8c266921f24461d7c89083710f6502e694f859101534ee405c80a9181502e642280a9a43e488c043869a8127155c2af92e31239017e1d4822f1001011e0118840808324f40fa8041004624940814041a76202a402080930046040c1b7804700be17a405c405f828a15a4a5582770b25011e0a285690d3e1a0c4058ee1008e08a40558c5101ee0aec1d8943100bd02a60118103008215a40b280930d0609f405c9213261617a46c5822904620aac0d480a9247210841348ce514764d8c8ff88d90f5a2a044b3924b19220722020c02302060dbc0208145039a52ac0a38c4901ca098a020c26702ca024c01181030d060dbc13e8697008209a427a84af026216fc05285d1048206cc4b583f5021a36843d687b909ca04bc112821919ea27f44c64131817207d40b2827d008209a427a82670d2e008c08180931b1604c40bf80a907ee49c4836417f82ca1a5c13484f50d06156c29184e30f761c7c9638967245a09fc0c2848882f3148c2ab413183ea08040fc8d8b09ea099c34b80230206155c29184e30f761c7c96389670ad62db41768343141d02e60bf86c31b15010601181f502061a0c049836f026227f42af804101720efc6d540b982f202e41334131848250a420e81a8817307e4162804102620dbc10b884f0171085e0fc82c504022c6c35285b306d6162c14140b99b1609f40e4852b042e05b432482a90aae35ac01f849912ce02e430c91dc842f071c2a4917d1e9646ec84f83d504f613020bcc5f5042e50a43464103820605e20fac1f513150906a1482410b32164ca00823106ad09f6894933484ef3a44072426992b6304a0e4c1c9284909062c9856d0481099e1c89405178d05fe13b817e84c702ac2cb4259a8020e62120c5930b3219bc11884c48447149c1804217846210742dd42059d361472080c1010d01024ea138092839329c41bf8560835707247d941a98b9a06ac20484d681fb155c2058ee308ba1522049d3b1012503469b183f701a102e64b380a90c021a64225837d152d011e90981450d0616ec20d804724be094c1574093812606a407e893c812706a4341836f01261a840a283ad29560d1449e8c770171024e88980930abd01d603a8c3709b1024e0d49113127a08040fc93350366024c1b78205190a02a4043821725a249243fe8dcb257e0d8c7aa85ef02a2052c0b286dd09b213d460942178366021c0f493351b1636a40b282171826172c1fb8223095e1f1a111c06505c23e5210bc6530c9e08040fc8557008205b421881a5018e107420483130b220b649a085cc840b08040fc8d711052085c96887fd1b96081210bc2011ae220a40fc864f1dfa0ba44518205a6220d8c99d813d075e155c7228d76836315ac9ba927f0b2e00ac3f741a9804605e20cbd3ab0ae9063e1f287c6830b0fd4836417993be2a841be8bbe82cb29a44da8a8706fa2de2081c58f07060e0453a40fd8d3e4c2c2f492131b860154a4540b9828e165c62480e4812715fc5004047880e106c1114023808e008c675407d95862184456880110ea0d041d483b509aa2122023c1970af6) (ReplayFast.packedGroup 6 0x408a033c80f059a4682027c0050fc6343490984810912116c88f8ddf280e012e1e38d76802300143579213033a00e400880052662484c01c824e80231a0c414911f1bbe0c6c6bb83c50411001635781130022117c88f8ddf0636047c002804b061e35dc1ae83c504121a0437385a70c95012e08f911f0636012ca5d86530f9a16c4325404b82fe1d8a01ec9f712a624ec110897a800b00e400286af033a08e2009ca0313c2291c10d8aa2800b00140898011223e117c6ef831b08b600e40c188bf00260c3c6bb803d03a24aec34f855f0a8e497c1a784ec807b001401e80390226060c45f80130022447c22f8ddf1aee0f14244845b078e0c6c02588b117e2082ca05854680971abc08980390022117c88f8ddf0636047c0098d77061e17cc163864f0063204c78e4013807a00140898011223e117c6ef8039030622fc1c5850908e2122402587ab034600c420780530092013c0e881bd0026032404880bb00ce3f8c7ef808b1e1502ee83f907b1e22022e21c826d1169019e077817b25fa1be40458f751ed63c1c136806681233f9485590811efe05dc0798e32809f19240fa80ba8097193c01c804b0f921ff2025c03d0912193c00286af022600440ce911f08be377c01c8183117e0e840d1831700a6012c07480130abe1b7a025c64b0912193c42d804b03560e24076907d21fe43ec875910520463c4c07880d7092218d2025c149020a14f400986de807b00140898011223e117c6ef811f0072060c23f823f009600f4048864f01c6044400c804e812300e40c1823f0f560e8418b804f829214cc218843f02e9012e0088113223e117c6ef811f08b600e40c188bf061e35dc1e394070122038c185869f03e2194c2d2864e807b00e40898183047e004400286af033a447c01e80e326321c840b0823f08be377c101846f0712058a01ec0390226060c11f801108fe1abc0ce911f08be377c18d88bf0c9e1eac0d1804b15ae10fc0fa834909fe3f82002c11300221abc0ce911f08be377c08f831b0072060c45f838b018214dc0f281e303b236046bb83a1008619cc33e831502e206ac1c48073000a08fc3824005a24a013c01e88af20fa43ec87590f3000a3dda01ec295007a3b0c382404fa17a42a4856901321623db41a3825f01f5004601c8183117e004201ec03d03d6051a008c4850072044c0c18d7101c6193c329824f0b56004428c8dbf082d00462428481009e00e408981831ae2038c3278653049e16ac00881890b52166c06486af0c7621940c386b71c2239cc71c825f040e0afc124934f0ec20f7c72c41878d6a0e5c0e7411388c6219c6a087890c12092c0c3811305d9093e24294071ae1060e0c18da3023f1ad408f420b884a17b4105855e847301cc3668146845f32fc6668ebd19e500e61d286af0d6e4cec3ff911f003e19ac1d28039056a51b404a87a884130d7437b411f8cd648c2028c11f222e0eac0fe805110ad07b601193cc81fb2c8c07e40a994da0d0405441d783ae46e20f3cb1306ee2f520ebc3cb03560e8c3588f190d6d06d606681b483ab125c49441bf929e27b44c68073126225aa0d8d12503231c3c8d0412d81620b544ae4107893a4ff207ac5b70a7d030e0d6812c80b3064411c4041849a187c0c540118a3e36fc0f6400180021a0c4138484800319d49d880010b2a164c20680111dea363c32985310c2e11343228c09086a186a008c6b3077e34c415a40018cea1acc35786ad0d620a6400082b70b2e0ac439c885b25920034008852d0aa212840f381bf1b7203d4104894b1db2124c2fd82c900b2361a000c5910912093c020800103aa164433c866d0d62030c1df815d1d2d030e240860d012a4ec477a84871d1e19e433b82dd018e11640d883bf02a2055c0834041812a4ec4000822f0cea19e433686ad018601040df8d8f00060f8c7b28d8d03ae010c30a4041a7620104127c3bf03af19d43568d8f1eca36343188ed880833bd473a804103ab000c1df40c38b22120477a80c3051239d476c8ef50c9e1ab42df86750cda19dc2de804113c606fc6c788cb0abe21c430a8c8f0356140419341bf837e127a061c6af0d5a0b6c3a740418d5a4c7c77a8e8f24c619d4336867708e2183432785bd13c60efc6c788cb0856157c43882c30c2a323c2808ee68003164435786ad01860004015930f090100062c88487045e06c498b85910002157c33a83bf1b1e3634367400183ae07640ea81f90cee19b427886af0cf219d4356800106ce010c00e8f651b1a06ac02040018d5e0574218843f0001092e0c4846484831ccc13a423380460c8a114d1b904523d0a05cc309017108c62d582d9197902ee1a480ba845708ac4e388c110621932115c2e303e908a621b91b6844b24dc7358ab0816708dc710807393ca01cc4ed93c9140101ce4ef89db1489007600e83bf0d62363c03980b324f211aa10bcac100e507d6886910b086e3c520edd4a10aad07362f78494839714fc77185488393302c5bc83b5165506ce05980c30a19003e8b19195227a3e8485f800f211d06c61188229005d06ae0118a608353188449141a383b60e820ccc3af041e0e820c7c9a5131a0ed44fa41858bde06142cb885b0c9d061630e864e82ff39fc2d687cc82cb081c3cc825f114d051e27086f314ea086c51341338cf21acc19c409d958e136426e84bb0139)) (q (ReplayFast.packedGroup 6 0x3ee9cb8e3c81ef04e410b40f381e61b3407986c110f103ce43986c7115503c642386cd0bca211a077c0a500461aac32c86551a5101de99b80bd0d0a13a42ab922d117201da03ec6b1099d01dea5584fa800b4cdc07784b524aa1f9c0028db3017a207a002c0f1080212d46d980bd051e01f44368401096a36cc3428005042234040174005a4aa001409f8117289635f427740058d3a1f9c92a857d265e52ac078886d080210441fa84b51b6600bc1138043108e069c0d5838921ea46443e2877d0d3201dc00240f181e2078492a87e729561f245d5890681e328d420884b51b664954a5580f10796049c087823a81e3495434289fd0af901f63f394ab017a12d435686af09b24cdc997800d24f6495403e8bdb056d01f635686af265e0034358807d03c20f4a077c0bd061903b66a48d4b0d6d030e26f803b0a52030a074c3fd270a130a071c5f70be6189c39740db8d8e2e7a055c0ab0d9a26b2055c043074e13f406d848d024e35cc1c383e109b213744b98219095a0fd4360849501561f5c366875f2242488c2228b87165205bc7b440db89fa010c01183a722321cc4360849508f61b343af893d21ea0dcc5c3800119ce155c1fa84450012148c67d82190fa64c0c92581091a06035e56391208187149448f40c180460f2a05dc4050ec902de10f8323157a09043b740a9843e5172050c0c30fb1027e01181b4813715a410a40998046084a031c68b00c50246011870a811b008c99f408b8cfe36ba03ec6af0ecd01e61d480da80eb046c1ca406799ce050a027c3cb003b1ab4357801d285501362898006807f00fc3158eb680970fc45da403f874a224a01cc2f722fd00ae3f380fc804f009400b8c25046900663af921f0896448200ac6f10c9d00062af8015000216442f7819f086207349db401580021a0c2ab81d10ca6020c96486b70552505a002c8e716bd00060008045000a008c1b7861f034e075c1e581fd03da07e49098557002a02a40e885bf0bde00642468533048e0ddc9f64019908e0f2400c8143032d0066123802303ce0ddc1228bcd0d321052002c0010bce001402281f90aae213c00a80a903a217bc9db888d0c2608a200ac3c90ffe0d543f687f8800b000402285e7034e0e1c511807d02ae24943a681c88003155c0fc820103fa484c0f483c90002215424e810703a20a0406385bf0bde0b64002801500323214a09846b26760ebc013853300ce43d4015818d1d2a165c01c8c490c2608aa013c3af0de2009c0b58865072e4d04046804f0d8e4ee49f68f908033484c42a82810d060acc4fe82b11bd6026c05e859700321bc40c59482802b484c0fe81f9000208041e48855050207442df85ef093a031c16c80051566005415982b11b1e02f4123944500f100561e486830029001690983c9020e1a0c01f86c11566001400ac143009a1bc2002c1ab0d060acc4fe82b11b1e02f407b91b900f204dc4b6816911850006327864b0bde001401f801525a212640004015879207f40fc804b0d06152400a804d809a5122025c53900e9001632781f903fa0f240028539009601d668681c70285012e32781f90402001429c853303fa0f249bb92c9267602f40508813282e019c025818d005738fc015404b8c9e027ca0b81ab0c9617bc1d0804b0cfa0e240c2874d0071019e03a8361083a10240d14005a426211c0d5864b0bde193c0fc81fd07921a0c03394490a6a00549248813282e0ebc16880052826009c0b58865072e022c9a0808d963610242c2408b83d2013c422808b0c321d7a045d1a102ba21bc8f44027a572147a00ac1f904020bc40e38015002e009c6868cf108423922033c0630a460f24341854925a212644fe8001196a159c0fb80671836321c5b384b305f1019e2b386192242016c90f40638d221a5c637404f95622f5460d8937181608946268729021a0fdc3b587b11dd602340118b12809b00141d7403997b228bc482808717c600ac08c8a868057006401581b724fd00469668c1a800b447c3578005007206740c18237002212042c886531dea1212008c0110d5e001401c819d030608dc99d868319da49ac041845b1bbe0c6c026858d0bd2013c1878d790882012a027c1ab008639bc4758389108e0f9c1229124809b08dc10781990f164aec3418d82802300e400281830d5e067411b8ced24d600440268ddf223d013601c800503061abc0ce823700224cec676911f0a6a14dc18d804d041e4aec0cc8b4d26dd01362c885e90912013404c40119b8e16442404005800a33b400293310072004488f92130a2e093a008c0050d06004402187f32662484c357819d223e06ac1c48847009e018c045867b0cde019ca3d9125032202442c58dd51369022e031921300860e240d587f31426165c203841b01160244892825d1b8a02dc0d1409184c243f2045c3f512fe26d4460896b138e188c35e404f8d5e067488f801103560e240278f3b000a1abc0ce8011071206ac3f992130116165412d85968117484c3418043108e1abc33d866f00ce51ec89281910b161222033c7ab1d29013e01c8005266208fc79d4011800a4cc49098039049e0014027841b0fc63434008830f00460cf435786830fe6484c01c847108b6447c6ef847f06364aec2c5825b0d02068c083835106be0f1c32791250192204c79d8067221e41f48548f770486) (q (ReplayFast.packedGroup 6 0x1a42df842b00620b7c34186670cc619ac35a86850d0e0b4c9c08399007a08dc009833d06ca0f8c1b6855f029e08bc04e811d015600fa03cc05501420b4c168866b0d6a1a1c05980130712007c7439215073201e40d340b38cc619ac43140ad8d061a143438059023a20d410f84bd18c10286924801f242901a6a5f80b300d2030c05080ad003e4b443fb8dcb25ba167442340ad80d21a0c333866305f6031405c40a180d2199c33180ad003e0bec06282d5025a0282059c031017602cc061c0690cce4e0406381b305f502ee9239118817304b42e040b381561cc477b40b18cd61ad47438e99281a02ba04ecdef1c863aac70d80d305960272057d119034d00f600f893c802701a4343838903561a0c11b8e09028e00f45d58013076e3a1a034c06901c901e633386630cd60b4c03c40ad8d061a1c0594031806224f2050c6151e0502761038261100e214a03cd38106ca010a02ac687035500c6018801f0d061a1c11b8389035608e470440318056007c33580311c5d00ae168801f0053492478e401ba22601e41c588750056006c07e8a2a803701545df8b8510ea02ec014801b11fa2f544d2821d0d86021c5e884d307ea027407f8ad3108e158c95284470c1502765c28bcd06761a649194079871621d41d5812900f21f5c04e402b820600aa04dc55f0516120a025ca9d0096248204cc503176902464fa821d195100ee061803b04462462045c0db18cd014e3638d8a808f00043a440458d821b343658bb90e920294011804500021b343608cd3174a148435580ab06f213f467386ad0d0a125435b855f09a611ec14584130012193c1548914808b1d2400086cd0d822f0402294ab172e140c0a2849519ce011c5e4856300a650842634045a9561b3405280230d821aac3458bc90e9200045e080450d420004343800f060e17b49e184331df247f436d4053a22624f467386cd00022f0487a83930eba269a023c0011a3610cc9e183eb08a60022022d0f5249a03ba020c0f3059d00be24e878a801f003c9db8495001f0e1c011802f1baa0c1c088855f01ee01040018957088235cc18381110c3a363c0178023008a25cc93783631eaa136c46384f9001d01160a6812727ee4672020c02f060e008c1268a230c3e02646c780f70222053424480af24de0f8408a855f001208140208a5309f21b8c023402f860e1a1c0118387011600bc560822d07c21acc3e8869f0be60112017c02f01160244029409980461d32048c141070e03dc0a68003016251944b983cf0e363d5426c408b805e04f40a081451ae60e1c01180531b1e03dc6988151029a02b4058886912e60f3c2c888c7001e1f9414a855f0351014e01183870e9901165538061233d00be1838023070e00bc34f8053011649bc07b804506661fac314404580a6022c93780f700460e1c017869f0d4235cc1d48af11c9a18a41c380230be617d43f5804500020f8451f84f91b61022e017869f0d4235cc1c3802301220ea404585f30bea1fac022800110d20f8451f84f9220244f49f4829f26323e82045c38706c600bc34f866f0046022c698919f0006194c6394091870e0d8c017869f060e008c19987eb000618a2029c02f0d3e0e1c18383a300a6024412c8362812300bc34f83870c3e1fac078802306ba06c404580f71a62194c239408b870e008c3144053805a0242017c387060e1a1c1de8369068200bc35883a30c3e0fb4106839e805f0ef41c3830706d20b5c1a08687004649bc95880f702be150c0938053191604541f68421013606b401781d30d02022c04f85f4812300a400d8ac307460e1c6b986bb12e6028421240518bbe091a010c021127900fe49981d509e617f451f402183561a1c04f809106f60ddc011836f10ea444c0288b95007e1ac41d1830912e6187c3da922d0aae157c3fc9231179a055c449850b1bbe3a0c05c82db00410146011836f024e04d40fd403f81220ddc1bd81ab222600fc028817901322c9c1828023034e0f2c67388fd17aa1a5404f8bbf095e1e0489087ff0abe28ac0f4821d022610cc2a98b3b108d044e048837b06ee2efc515821d013212bc26488fd00460dbc5c288e107fa1f1c0438f7902123e942858b5b1d4e058a028c09106f6444c6738377164e06ac01181a711fa37045688b95224205e43c0403f835600fc093911300460dbc18f403f813e02441bd8377177e2de40d58687172a046401f93ed2892026404f809106f60ddc5df83fb0bba44841488e4702260cac3d68847179a492c46c8447102100fe0d5809f01220dec1bb8bbf16f22e5408c83fb0bba1a1c011836f00a21ffc89084b1022e0c244b9803f02124e345e64117972a12c45df8b7907f62f5434a8b27060a21fc9168bcc80a3027c048837b06ee2efc5bc8b9514564e9c3e98779222602441bb837b03562f5404f836f00a223f408b85e7164d045e08b809082331774048837b06ee2f541d583a9074623f45158b27043a4e9c2aa87d31746444c3bc8117919205ac0b7846f2241044e6dd85a31de1027e0009112812307b4048809f00460004316409f83da1c3404f409183da0e0c01187fb012104460cf8157066d043e087829f0542393a087ce01053a3812082c67b0c15040e43680fd824e01e202ac7f1020603f46788ac318be21244118a6d1132221402a885e81fb049c20886a928d5) (ReplayFast.packedGroup 6 0x3a3200fc013000e193c0098efb000e39f400a86830cce198c35a8687003e3b943208eb10be215dc2de80031c36086c10f82b11485007e77b86830b82004c77d80071cfa3bdc31f80150cce198c2da80031c3609cc2bb4013802a005c0aa815b1dda005400b86b500261a0c343823702b6001c15a815501be316c0ae80030cc619ac0e1836d005d004e00980070d061ad4343801f1c360ac4039401f803e240426f8017002a22f40568e10803f005c00f80250029007e00b80150cc619a40aa815b1a7622f427680ac8027005c00a815d003e127400386670d6a1a1c0148083004e015c30580128053007c0148109005a00bc02288050ed2005c00a807102aa0dbc360849d0d0a198c33586b50d0e070c1b682d9018e50340ef8fdd0726157c018802b1d7a2a42018c0071d5639f41ed8dee805f005400b81550d0e3ab2016c731005212940168015000e1a0c73e8ef70be6363c487859b0b56349c70d81651c8500b627e89008053005c00a8155002e00b46ae86850cc619a4360855f09da189200fc0170ab2007c014402582b6357200fc01f002a1ad408481bb1b1e10ac00f8109032a156434280070d0600940178e7d1bde3bcc77280dd038a123c7508bb503de1cdc38184a307fa2eca00fc017005a007c2ac86850d0e0094014802f1dca3a845da8a9d021a3aa2017c68509962ed2014c02d0d0a005433186691aba0554275833e804b1a140128897176a00a40158d50805b056c00a40298d0a2ed427b8015000e198c334843b0ca6139c62c4025802a001c3418e7d1dca3b04750843b0ca63bdc32280a50a22322200fc5590d0a005c1b780150d06198c3438669094a0264779801f1d822ed454e804901261094255802d09ce357403a810d0075007e34280990d061a1c7728ea1085e2ed41fd804a802f01547464015927a001c3278029002a079416d83d10cd2502c00b4015802a005c020866b0d0e38bc0d5803c802b24f4018866b002a1ad41cd8017000e1a0c34286870cd2007c444864f087e1ddc012823706ea114c69f809505da502c19a40258082009433580150d6a0e6c00b80411c5e034200fc017008219ac717866b002a1ad41cd80ae802f007c3348017005224f4003864f093a157c07a401f8cd2005400b851f005224f4003864f093a069200bc083127a001c3278029002e00bc92381c2802f005449e80070c9e00c4020801f088e183432985bf0d061ad43438669006a00cca4a843f07ea09e415a8d3f004a005c4a48aff129900d6014893d000e010429186630cd61a1c17281e303560db41c480b08067491c014801f0a6e24f4003864f0062020c00a866905da0cb421f401f805224f4003864f093a072a00ac01f002a09e40304015806600a400f851703be24f40038014806700a400f85170932020449e86670cc619a42769479118a07fc5b688fa803f33a403086b5127a00c433386630082017c014860b00b2041c0ef800700d20ac4019801f1c0900ce01481df0d6a19ac1cc803300d601b2019c035006600dc6858d971a7501ae15f80070d6a0ac40208025006224f406a816b085618ec341868700d61bbc37082ef03561b340df406d80820094018842b127a18ec71a8e29058237f401b829b1bb101a635a866b0732001c34186850d0e19a41ba82371cee34fc2298097150204ea030c43f0061016649e80070c9d015e3328081010602d40b94041927a001c35a86530c9e08c4158801f1c2100fe0038653127900f61c48e8680633b2c2528ce9086e3b1a014cecb0cc619a4018812f09d61a142ab893d000e194c27c811d004217b434380590d0600a42df843f1d9e0fd404589010ac62af2018c0071d8e00c406a80dd19b100c62ab803119ee00f43d386fd007d00c60188007127a194c21b84a50082153401e87a50f4e4a3437e889100da529c06593f10042015c030806902b2053c6b440699a6e054c6974061838a07ca02bc6830d6a1a143438d7b01da3a2c7048d190296059c11b8375012e114a020cd950aae19ac342868703563a641c48153069e0d4c7178ea10c6500c6003868700623a046ca81ab1d320e240a9834f1be60f6c757403f8d0a15345da868713162a746618cdd02a6053c6648cbf038a04343e5403d8a9a123c49e863b0d061a1425484a7085610dc2168471111500c634385570a9a262c0038031198633740a98cc9014e0d3c75f40318d0a155c2a68bb50d0e262c49e8a9d091e001c32985bf0c7610dc25487a5251a1a0c036889127e202dc646402b89ee2402012c025005633341328dfc805709c40754025800e336470282611c59007e34186870471005e003810f1a2a342c14d8d1080271ad43358297000e226c33494511a1a335c00488f0800f009400b8013094a1a0c003801f0e621dfa012c02500261a0c4e68ed2804b004c34180250be6018476940258cce198c2de80130d064b7401585f6802f1a0c3438299046e0a6400b80251a3a004c34185f70c9217cc33386630b7a0b449b440259da6004c25286830d0e1cc40398d0b1c2e363c9d940179c220a7c72c4013802601fc00b802511ba505a014c4bd1265004e03c855f0d9e01a401482d10d0e06ac03c842b0d06007c324823700260bd49b480c901ce08e46e68e09199a385c6858e2506a60d3402b80cb1ada382c94681c1008100a601e802900f2)))) (q (q (ReplayFast.packedGroup 6 0x21468382a70b7e0602002c93d001a444c00284a50af600d4016875f08aa1f6c3958e79224200bc047801900ce3ae499b8077146a157c04b8157251e07d491186fb0479019e01a800d08aa1f6c2b292a50e661f4c9259113102250cc050852303364bb2017c02d0ebe39e48908035001a11543e9924b222600142bd85570abe1064291807b1d7220442238481155212fca05806700fa00ba03dc077108628d2016c03522262b440164035800a12941fa83fb117500b60168eb9222600142bd806922264cdc002857b03b621dc211402da242003400284a5006a43d403d810d2446023401680950fba1cfc4ff8edb00e902569c58e8901e101ee928943300f3161c3db865d250d00d62649113000a15ec0078051009a3a2407885f329761c6420f912d048a02a2006c00d0d5a015c04b802f817a00c2006c21900ae025c00690f5043e0142006d113017a00d489080771d7212c400284a507f61d7c02885dd271a04240998030800b444c49e802f0af62b44890800500f63ae4258800d011e01e40788e890bda10f43af855723fa109c2b28523019e261a03cc93d00f63ae40178ad122420014006808f00a2025421584df02f201e2054c88f11c501e602883fd01461f7439d87d32496171c9c384b10042152c31d86e51022143c3af84490d5a0d64911810b033601e423e874b14821e9414380dd095100362af85530866155c2f38ee301e2148c4278b470fa6492c4088447090a003407083590ff235c204aceb9096202542a984330aae03c42918b470fa61f6c925873310224dcca1940959d72023c04a80e915a6171c078407b9b82001649e8ad1224200bc87a80af016201ec00293370156025c1fa80f101f21f7439f83230642362c32f86c7015101ee75c84b100f502c62a9843301e22d1c0d592c2815f042451a8eb9021a02b66739222815728d42af84b50d3a1b12054c56301f21f4c3ee92cb0e7e08cc47140a799ce019203dceb9011e0ff492880950b0e2b4c2b180f0805f24f4017809700af0874028402fa2262b448908057005e1f6c39987d3043202f4002807b1d7212c4028821f21ea029c2f680f10ac602a403086910dea0bfc19c8109112a50cc04783f5006602aa054d113043202f403d80a70bda03c4028821f21ea00bc3e987110d8e02a4327860d08ce131c02340a9817a01ec2ab853b0a72071a053c5570ca614ec17981bc80af444c2bd8056805f15ec49e802f2226015e2ab853b0a7216bc04b821d01221b1c01f402f927a00bc02b8df119f60292017ceb9127a15ec05380a901e237c41fa911315a2448404784b1090212242af8447010a07a405586ad006600bc05e92230472025c00381a10122087436384c08157155c240855f063610fc0a884ed00ce02f423b40a99d121d7c67d83f52785029e6ac89cf014b03c4744875e814312c4476401b8d6203042a140038006006a048c003012100660018018813b000c0c7409b80064fb204cc0030371025e00193b8812b000c05f4093800607da047c003243d022e00182848103000c0d340658006019203fc003115901e6001850680eb000c593407380062f42038c003170901be0018a6680d7000c515406180062f5202ac00316cd012e0018c9a808f000c589404580062ac2021c00311f900fe00189a4805312dc89040099a1a491c2af85571dc60bb4025803f0349000e8898047088a018403580030cf612e425b83d70a22029402288050faa01840148009043209aa014c055000619dca5c806a80070154021800300d6029402288050faa00a40378061001208642c483f509ad01be047832f05f9000e035806100e20024090800300de01ac02288050faa029426d83f519f62aac10f86cd1341000e03080710012000c02a4071843201be0528045100a1f542c483f509ae01aa036cab7224101ae02a806b0087010c00180cc80d73ae40528045100a1f54035821907721b3403085ce80d70184386800880d33434744809a80c31d24030805500d201fc036806b223101b6356803680d70a4c2af406180c2144402288050faa0294135406180c2087c2ef406980c214440228805014a12241fa80a90bbd018687b80550a22018468681ae80c314440528045100a1f5402a90f7075208b410c8d0700c22864014946502120ea41168227070e35cc0158307008a20143d78dfb224201a477a86530bda500c055924f251101a601483ff0911018687b8055075200ca02fc519224101666f0912080ab1c3402c83e900aa43da02cc055019a011440287690faa029401185830cba04c202bc3f506e501560668045100a1f5405280550d9a1b045168bcf1a12269a02ac029019a011440287d50d9a1d2456986c1071d012e1c3800f1422012c1a0806e80970e1c4ab94210f2a284430f8251256101261fb84a4808313d4252403f88c6182201ec221064500ee4d68ba28053003c014400380064f4a01bc003104d00d600194488067000c916403180061ada017c0030f2d00b60018da2805711ec88940298d8200a404f8740805314442224027813e24f2012c3f507f2134c252401f8c1a157200bc3fb0949005600189fc802715e4303400780060e8c358800128920d641ec4003804a007c0098015000e1a0c33386630cd2005c0ae864f0abe00fc2f884ed0b7a02b40018e10804b005434381550356) (q (ReplayFast.packedGroup 5 0x24f40028009000e43d48898eb90d8e005c0008d8b0f6e210439f800b1db600549d88097017a00f2005d1130002210453c8050800b00240038eb900c238dc0058075000a024c88984af0d26000442080170f5a51cc2b185650149005e88980050126019c056400b9d720054013803b095e01ac0038e370012444c000884127620884032925100f21342004c00700163ae488980a7001238da005d3b11d72001c87a80c90013444c0008841002e0ff44208051011e02e40584007800e0054010800b1db6002403e87f88013444c3fc8ce72226488c747816f0012115a005c021000e3ae4005808f2226001404983a9002a018403a801f00661d7a00fc693000221042b287f900fa022402d80410c1a186495480f08017444c0008841000a024c25783a9002a1fe4019817d00fa3a3c3af92230aca002c03080750d2614ac0b787bf1b6a0e1c471400b9d1e01f476d816f293a002645e8db4800f001c016809700a21b1c8898eb905c200042f3884101223b6c005875f03260022005c00b003e048a004d2db00020244420845d009603c402e8009008d00b605f803f00d6001c10e85e700ea01dc3af8049010a122424283f5088e00b422a40778bce3ae400386ad06b201d4035803f043a0184021804b01e2337c22e91130fa61dcc3bc80770012238a025c8d9088e02840b789410f862b4c3ad801701661622024c06b007e087475c85e700ea0a3415287570eaa1d6c38a8cdf08aa34140788479002d001e02893b1013e210475c804b00e201ac02180050126444c00384af043a021c1fe8ccf00ea02643af804901e2028c3ee873d0766031204cc28d01f5012646c8ad3088e1b64024404b8d8e4ec4028926d25b60044043894500c20b84369804b000221040488099091627143ab865b0ac6159400280930f621334078875f15a6010203bc33d11b601d403580770f3a0292010c02100a1019e08680c080371ac42a180670036008c068844e811b023405540c98d8e02f44a2409b87460c2404d9230800b001405fc0bf2225031694580d881370774a4f4027804e026a061c09124d9026e002884080933ae404d80490999030625784d0817f000442040bd808a043496d40bb8d7e17ec15240578aca025c02b808f0c1e488a05cc841043e43d205bc10901ad02d601e8d2501f102ce2ee84a4815f14242a440ab8a364482054c51f224102862319120812b14d4890408d8a6e448203ec6af224101ee010890280ef00845e140678042150a01acad30ebd00be3af84a501e20004241884125761834324859f02021f82016c42907b900661fc84a4801b0884981803d07ea1db424487170786) (ReplayFast.packedGroup 4 0x260108003001200fa001c93d22260004002801500ea000c71b8841001a01c466780250356005a004ce37001a01c44208019000a00540168074800b444c673806b108200340388001004e00ec03086930086021c889801b007e0874012802b0ebe159422a8057254a1f74223873d000a0a94291828d00124dec03a402b90820004030803f0d8601cc0198e89074603c403a846d0006003c471401b801a01c4889806b1c6e010c04381ab00270004420893d004a088400680130ebe015c05b93028027000401282211d1203c42b180b5254a0424223810509b10036889893d001a000401592470abe155c009802f024a00dc00d8030805f00047719247005601a4686802702da193c063862f01e2018c017403785e20ab40954013800200ac01385571dc6157c006806902b2057426c80d7077e0c6c0578485006e05b2006c00d27620004a2c8013000200ac026803904ae17cc38c4039811617dc01c400d9a1a008400640138aae491c18d8d70801b43d404b800127622104009875f127a00342ab92471ae2042418d84d8802700041dd8013076624f2016c0b9016633ba00fc3a9000236ac33b9458802f444c42080510172153c677400b938a0b84028400988aa1f4c3ee88150e7a02ea003c081001e011471b83b500dd0016014805e8003))) (q (ReplayFast.packedGroup 3 0x210404e80b300f63b6a004c005001e020401180070012000c0068841013a013405c8013076a27fc008876d00324eea007cce700a2000449e80050012003c01481ab108202e405990f500261b5403d816b0ebe016404680a90066025404183af038e038c32940139db6000a007c1ab0006014405c90f51db632cc36a40098aae00340008005001e0f2c00e87f927620c64003800300121454848812711c21b1c7f88fa703364b6a004d45900010016000800d002a4ec400286b927422d6c04d812700d9001687a800300a6001400a93b1001a488c04780870025001600a809680070034002801500060024007804f0ff1) (q (ReplayFast.packedGroup 2 0x4ec496d8841001a0044001800122260094002800700aa005493680c3010e002a003c005222624f49d892db001a004403f8003108207ec01085bf000e014402283cd003e025a002c93d000a21042b18565006a03c2003c001222621040068011004a01fc18c80171279001688980090ebe001400780070006) (ReplayFast.packedGroup 0 0x24f404f80030d8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35902 : (runProg 6 (evenMask 217) (s35902,get4 s35902 0) p35902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h35 h64 h76 h84 h85 h96 h99 h104 h108 h110 h118 h124 h127
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have good : Claims4 f s35902 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R (R Z7163 u104 104) u108 108),(R u1 Z4 1)⟩,⟨(R u76 Z802 76),(R Z5206 u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1740,(R Z5700 u124 124),Z1740,Z1740⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6354 u85 85),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4508 u124 124),Z7318,(R u71 (R u65 Z231 65) 71)⟩,⟨Z990,Z5353,Z990,Z990⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z5834 u127 127),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2964 121),Z6522,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4995,(R Z7527 u108 108),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5492 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z6030,Z2254,Z2254⟩,⟨Z3385,Z6708,Z3385,Z3385⟩⟩,⟨⟨Z632,(R (R Z5101 u84 84) u127 127),(R (R Z7717 u35 35) u99 99),Z632⟩,⟨Z1409,(R Z5602 u96 96),Z1409,Z1409⟩,⟨(R (R Z2581 u54 54) u58 58),Z6200,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3595,Z6962,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4072 u96 96),Z7202,(R u65 Z27 65)⟩,⟨Z882,(R Z5238 u96 96),Z882,Z882⟩,⟨Z1760,Z5757,Z1760,Z1760⟩,⟨Z2848,Z6394,Z2848,Z2848⟩⟩,⟨⟨Z298,(R Z4702 u124 124),(R (R Z7381 u35 35) u99 99),Z298⟩,⟨Z1088,(R Z5406 u124 124),Z1088,Z1088⟩,⟨Z2051,(R Z5856 u127 127),Z2051,Z2051⟩,⟨(R u121 Z3060 121),Z6572,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z479 76),Z5036,Z7587,(R u76 Z479 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5516 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2347,Z6080,Z2347,Z2347⟩,⟨Z3445,Z6812,Z3445,Z3445⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5123 u84 84) u96 96),(R (R Z7753 u35 35) u99 99),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1499 u85 85),(R Z5622 u96 96),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2635,Z6234,Z2635,Z2635⟩,⟨Z3689,(R Z6997 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4195,Z7256,(R u1 Z44 1)⟩,⟨Z917,Z5299,Z917,Z917⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5782 u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2888,(R Z6432 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4919 u84 84) u124 124),(R (R Z7454 u35 35) u99 99),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z5426,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z5960,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6614 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u76 Z525 76),(R Z5063 u84 84),(R Z7652 u85 85),(R u76 Z525 76)⟩,⟨Z1347,(R Z5558 u127 127),Z1347,Z1347⟩,⟨Z2449,Z6120,Z2449,Z2449⟩,⟨Z3503,Z6847,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R Z5151 u84 84),(R Z7783 u108 108),(R u7 Z710 7)⟩,⟨Z1578,(R (R Z5642 u96 96) u127 127),Z1578,Z1578⟩,⟨Z2667,(R Z6274 u104 104),Z2667,Z2667⟩,⟨Z3735,Z7036,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4416 u124 124),(R Z7286 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R Z5325 u124 124),Z973,Z973⟩,⟨Z1903,(R Z5805 u124 124),Z1903,Z1903⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6476 u85 85) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4964 u124 124),(R Z7484 u108 108),(R u71 Z362 71)⟩,⟨Z1193,Z5444,Z1193,Z1193⟩,⟨Z2196,Z5994,Z2196,Z2196⟩,⟨Z3326,Z6668,Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5081 u84 84),(R Z7692 u104 104),(R (R u76 Z594 76) u108 108)⟩,⟨Z1387,(R Z5583 u127 127),Z1387,Z1387⟩,⟨Z2507,Z6160,Z2507,Z2507⟩,⟨Z3547,(R Z6920 u85 85),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5182 u84 84) u127 127),(R (R (R Z7824 u35 35) u99 99) u104 104),(R u71 Z748 71)⟩,⟨Z1623,Z5668,Z1623,Z1623⟩,⟨Z2684,Z6316,Z2684,Z2684⟩,⟨Z3786,(R (R Z7088 u35 35) u99 99),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3862,Z7179,(R u1 Z11 1)⟩,⟨(R u1 Z817 1),Z5216,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R Z5706 u127 127),Z1746,Z1746⟩,⟨(R (R Z2769 u85 85) u118 118),Z6362,(R (R Z2769 u85 85) u118 118),(R (R Z2769 u85 85) u118 118)⟩⟩,⟨⟨Z268,Z4568,(R Z7340 u85 85),Z268⟩,⟨Z1025,(R Z5371 u124 124),Z1025,Z1025⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5840,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3019 57),Z6536,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z440,(R Z5010 u124 124),Z7540,Z440⟩,⟨(R u121 Z1268 121),(R Z5501 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,Z6044,Z2295,Z2295⟩,⟨Z3412,(R Z6727 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z644,(R Z5110 u84 84),(R Z7726 u104 104),Z644⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5608 u96 96),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6208 u35 35) u99 99),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3611,(R Z6973 u85 85),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4126 u84 84),(R (R Z7233 u85 85) u104 104),(R u65 Z31 65)⟩,⟨Z897,(R Z5242 u96 96),Z897,Z897⟩,⟨Z1764,(R Z5766 u124 124),Z1764,Z1764⟩,⟨Z2854,(R Z6402 u85 85),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4730 u124 124) u127 127),Z7401,(R u7 Z316 7)⟩,⟨Z1113,(R Z5413 u124 124),Z1113,Z1113⟩,⟨Z2055,(R (R Z5862 u124 124) u127 127),Z2055,Z2055⟩,⟨Z3091,(R Z6584 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z485,(R Z5045 u124 124),Z7595,Z485⟩,⟨Z1322,(R (R Z5520 u96 96) u127 127),Z1322,Z1322⟩,⟨Z2407,Z6092,Z2407,Z2407⟩,⟨Z3454,(R Z6818 u85 85),Z3454,Z3454⟩⟩,⟨⟨Z681,(R Z5128 u84 84),(R Z7761 u104 104),Z681⟩,⟨(R u126 Z1544 126),(R Z5627 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2644,Z6242,Z2644,Z2644⟩,⟨Z3694,(R Z7005 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4248 u124 124),Z7262,(R u65 Z65 65)⟩,⟨Z940,Z5304,Z940,Z940⟩,⟨Z1873,(R Z5786 u124 124),Z1873,Z1873⟩,⟨Z2911,Z6444,Z2911,Z2911⟩⟩,⟨⟨Z334,Z4927,(R (R Z7461 u35 35) u99 99),Z334⟩,⟨(R u7 Z1145 7),(R Z5431 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z5970,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R (R Z6636 u35 35) u99 99) u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z545,(R Z5067 u84 84),(R (R Z7656 u85 85) u108 108),Z545⟩,⟨Z1363,Z5563,Z1363,Z1363⟩,⟨(R Z2453 u127 127),Z6130,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3517,(R (R (R Z6865 u35 35) u99 99) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5156 u84 84) u127 127),(R Z7791 u108 108),(R u7 Z719 7)⟩,⟨(R Z1600 u96 96),(R (R Z5646 u96 96) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2671,Z6288,Z2671,Z2671⟩,⟨Z3753,Z7052,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4440 u96 96),Z7291,(R Z163 u12 12)⟩,⟨Z978,(R Z5340 u96 96),Z978,Z978⟩,⟨Z1920,(R Z5812 u124 124),Z1920,Z1920⟩,⟨(R u121 Z2952 121),(R Z6488 u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4971,(R Z7497 u108 108),(R u71 Z368 71)⟩,⟨Z1203,Z5454,Z1203,Z1203⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z6002 u35 35) u99 99),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3352,(R Z6678 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5085 u84 84),Z7697,(R (R u76 Z598 76) u108 108)⟩,⟨Z1391,(R Z5587 u96 96),Z1391,Z1391⟩,⟨(R u121 Z2535 121),Z6174,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R Z6928 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z758,(R (R Z5186 u84 84) u127 127),(R (R (R Z7829 u35 35) u99 99) u108 108),Z758⟩,⟨(R u65 Z1692 65),Z5673,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,Z6328,Z2693,Z2693⟩,⟨Z3801,Z7119,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,Z7191,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z5224,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,(R Z5731 u127 127),Z1752,Z1752⟩,⟨Z2827,(R (R Z6374 u35 35) u99 99),Z2827,Z2827⟩⟩,⟨⟨Z286,Z4598,(R (R Z7363 u35 35) u99 99),Z286⟩,⟨Z1044,(R Z5381 u127 127),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R Z5846 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),Z6548,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z5019 u124 124),(R Z7567 u85 85),(R Z464 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5506 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6054 u85 85),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,Z6765,Z3422,Z3422⟩⟩,⟨⟨Z650,(R (R Z5115 u84 84) u96 96),Z7735,Z650⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5612 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2602,(R Z6218 u108 108),Z2602,Z2602⟩,⟨Z3663,(R (R Z6978 u85 85) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4152 u84 84),(R Z7243 u104 104),Z35⟩,⟨Z909,(R Z5266 u124 124),Z909,Z909⟩,⟨Z1831,(R Z5772 u124 124),Z1831,Z1831⟩,⟨(R Z2872 u127 127),Z6410,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4905 u84 84),Z7434,(R u71 Z321 71)⟩,⟨(R (R Z1124 u85 85) u118 118),(R (R Z5417 u124 124) u127 127),(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨(R u57 Z2089 57),(R (R Z5868 u124 124) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6592,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5053 u127 127),(R Z7633 u85 85),(R Z514 u12 12)⟩,⟨Z1331,(R Z5540 u124 124),Z1331,Z1331⟩,⟨Z2425,Z6104,Z2425,Z2425⟩,⟨Z3471,Z6833,Z3471,Z3471⟩⟩,⟨⟨Z692,(R Z5133 u84 84),(R (R Z7769 u35 35) u99 99),Z692⟩,⟨Z1553,(R (R Z5631 u96 96) u127 127),Z1553,Z1553⟩,⟨Z2657,Z6252,Z2657,Z2657⟩,⟨Z3710,(R (R (R Z7018 u35 35) u99 99) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4319 u96 96),(R (R (R Z7273 u35 35) u99 99) u104 104),(R u65 Z69 65)⟩,⟨Z954,(R Z5310 u124 124),Z954,Z954⟩,⟨Z1893,(R Z5794 u124 124),Z1893,Z1893⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z6452 u85 85),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4936 u127 127),(R (R Z7471 u35 35) u99 99),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5435 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5978,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z6644 u35 35) u99 99),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5072 u84 84) u127 127),(R (R (R Z7671 u35 35) u85 85) u99 99),(R u76 Z577 76)⟩,⟨Z1374,(R Z5571 u127 127),Z1374,Z1374⟩,⟨(R u64 Z2462 64),Z6138,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3524,Z6891,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5163 u84 84) u124 124),(R (R (R Z7798 u35 35) u99 99) u104 104),(R u7 Z725 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5650 u96 96) u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2676,Z6298,Z2676,Z2676⟩,⟨Z3763,(R Z7063 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4462 u96 96) u124 124),(R (R Z7300 u35 35) u99 99),(R u76 Z185 76)⟩,⟨Z982,(R Z5344 u96 96),Z982,Z982⟩,⟨Z1924,Z5819,Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z6500,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4982 u96 96),(R (R Z7508 u85 85) u108 108),(R u1 Z398 1)⟩,⟨Z1212,Z5466,Z1212,Z1212⟩,⟨(R Z2241 u99 99),(R Z6012 u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3359,(R Z6688 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z615,(R (R Z5089 u84 84) u96 96),Z7703,Z615⟩,⟨Z1395,(R Z5591 u96 96),Z1395,Z1395⟩,⟨(R u121 Z2544 121),Z6182,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,(R Z6941 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z782,(R (R Z5190 u84 84) u124 124),(R (R Z7833 u104 104) u108 108),Z782⟩,⟨(R u65 Z1704 65),Z5680,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2714 u84 84) u124 124),(R Z6336 u108 108),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,⟨Z3823,(R (R Z7138 u35 35) u99 99),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3918,(R Z7197 u104 104),(R u65 Z21 65)⟩,⟨Z864,(R Z5234 u127 127),Z864,Z864⟩,⟨Z1756,(R Z5748 u124 124),Z1756,Z1756⟩,⟨Z2836,(R Z6384 u104 104),Z2836,Z2836⟩⟩,⟨⟨Z294,(R Z4644 u124 124),(R (R Z7377 u35 35) u99 99),Z294⟩,⟨Z1076,Z5397,Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R Z5851 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z6558,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z472,(R Z5028 u127 127),(R (R Z7581 u35 35) u99 99),Z472⟩,⟨Z1288,(R Z5512 u96 96),Z1288,Z1288⟩,⟨(R Z2342 u110 110),Z6062,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3428,(R Z6806 u85 85),Z3428,Z3428⟩⟩,⟨⟨Z654,(R (R Z5119 u84 84) u96 96),(R (R Z7741 u35 35) u99 99),Z654⟩,⟨(R Z1495 u85 85),(R Z5617 u96 96),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2612 u118 118),Z6226,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3672,Z6990,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4168 u84 84),(R (R Z7250 u35 35) u99 99),(R u1 Z39 1)⟩,⟨(R Z913 u84 84),(R Z5290 u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,(R Z5777 u124 124),Z1837,Z1837⟩,⟨(R Z2877 u127 127),(R (R Z6422 u35 35) u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4914 u84 84),Z7441,(R u71 Z326 71)⟩,⟨(R Z1128 u118 118),Z5421,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2117 121),(R (R Z5872 u124 124) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3220 64),(R (R Z6604 u35 35) u99 99),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z519,(R Z5057 u84 84),(R Z7641 u85 85),Z519⟩,⟨Z1339,Z5551,Z1339,Z1339⟩,⟨Z2432,Z6112,Z2432,Z2432⟩,⟨Z3493,Z6839,Z3493,Z3493⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5146 u84 84) u124 124),(R (R (R Z7778 u35 35) u99 99) u108 108),(R Z703 u110 110)⟩,⟨Z1566,(R (R Z5637 u96 96) u127 127),Z1566,Z1566⟩,⟨(R Z2663 u99 99),Z6260,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3716,(R (R Z7027 u104 104) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4392,(R (R Z7277 u35 35) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),(R Z5314 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1898,Z5799,Z1898,Z1898⟩,⟨(R u57 Z2941 57),(R (R (R Z6466 u35 35) u85 85) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4952,(R Z7480 u104 104),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z5439 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u108 108) u110 110),Z5986,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3320,(R (R Z6652 u35 35) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z584 76),(R Z5077 u84 84),(R (R Z7680 u85 85) u104 104),(R u76 Z584 76)⟩,⟨Z1381,(R Z5579 u124 124),Z1381,Z1381⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6150 u104 104),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3531,(R (R Z6910 u35 35) u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5176 u84 84) u124 124),(R (R (R Z7819 u35 35) u99 99) u108 108),(R u71 Z740 71)⟩,⟨(R u64 Z1613 64),(R Z5661 u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2680,Z6308,Z2680,Z2680⟩,⟨Z3780,(R (R Z7075 u35 35) u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4467 u96 96) u127 127),Z7306,(R u7 (R u1 Z205 1) 7)⟩,⟨Z986,(R Z5348 u96 96),Z986,Z986⟩,⟨Z1937,(R Z5826 u124 124),Z1937,Z1937⟩,⟨(R u121 Z2960 121),(R Z6514 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4986 u96 96),(R Z7518 u108 108),(R u65 Z418 65)⟩,⟨(R Z1231 u84 84),(R Z5479 u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2247,Z6020,Z2247,Z2247⟩,⟨Z3376,(R Z6696 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z623,(R Z5095 u84 84),(R (R (R Z7713 u35 35) u99 99) u104 104),Z623⟩,⟨Z1401,(R (R Z5596 u96 96) u124 124),Z1401,Z1401⟩,⟨(R u121 Z2551 121),Z6192,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,Z6950,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z791 76),(R Z5195 u96 96),(R Z7849 u108 108),(R u76 Z791 76)⟩,⟨Z1724,(R Z5692 u127 127),Z1724,Z1724⟩,⟨Z2719,Z6344,Z2719,Z2719⟩,⟨Z3833,(R (R (R Z7153 u35 35) u99 99) u104 104),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R Z7168 u108 108),(R u1 Z5 1)⟩,⟨(R Z808 u96 96),(R Z5207 u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1741,(R Z5701 u127 127),Z1741,Z1741⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6356 u85 85),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4524,(R Z7333 u85 85),(R u71 (R u65 Z233 65) 71)⟩,⟨Z992,Z5356,Z992,Z992⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5835 u124 124),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6524,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4996,Z7529,(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5493 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z6032,Z2256,Z2256⟩,⟨Z3386,Z6710,Z3386,Z3386⟩⟩,⟨⟨Z635,(R (R Z5102 u84 84) u96 96),(R (R Z7723 u104 104) u108 108),Z635⟩,⟨Z1412,(R Z5603 u96 96),Z1412,Z1412⟩,⟨(R (R Z2582 u54 54) u58 58),Z6202,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3608,Z6963,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4116 u124 124),Z7205,(R u65 Z28 65)⟩,⟨Z885,(R Z5239 u96 96),Z885,Z885⟩,⟨Z1761,Z5758,Z1761,Z1761⟩,⟨Z2849,Z6396,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z304 7),(R Z4704 u124 124),(R (R Z7382 u35 35) u99 99),(R u7 Z304 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5407 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2052,(R Z5858 u124 124),Z2052,Z2052⟩,⟨(R (R Z3069 u124 124) u127 127),(R (R Z6576 u35 35) u99 99),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z480 76),Z5037,Z7588,(R u76 Z480 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5517 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2401,(R Z6082 u104 104),Z2401,Z2401⟩,⟨Z3446,(R Z6814 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5124 u84 84) u96 96),(R Z7755 u108 108),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),(R (R Z5623 u96 96) u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2637 u35 35),Z6236,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3690,Z6999,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4201 u96 96),(R (R Z7258 u35 35) u99 99),(R u65 Z62 65)⟩,⟨Z922,Z5300,Z922,Z922⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z5783,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u64 Z2895 64),(R Z6434 u108 108),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4920 u84 84) u127 127),(R Z7456 u104 104),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z5427,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z5962,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6622,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u76 Z526 76),(R Z5064 u84 84),(R (R (R Z7653 u35 35) u85 85) u99 99),(R u76 Z526 76)⟩,⟨Z1349,Z5559,Z1349,Z1349⟩,⟨(R Z2450 u127 127),(R Z6122 u85 85),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3505,(R (R Z6849 u35 35) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),(R Z5152 u84 84),(R (R Z7787 u104 104) u108 108),(R u7 Z713 7)⟩,⟨Z1579,(R Z5643 u96 96),Z1579,Z1579⟩,⟨Z2668,(R Z6276 u104 104),Z2668,Z2668⟩,⟨Z3737,Z7042,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,(R Z4418 u127 127),(R Z7287 u108 108),Z141⟩,⟨Z975,(R Z5326 u127 127),Z975,Z975⟩,⟨Z1905,Z5808,Z1905,Z1905⟩,⟨(R u121 Z2949 121),(R (R Z6478 u85 85) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4965 u127 127),Z7491,(R u71 Z363 71)⟩,⟨Z1195,Z5447,Z1195,Z1195⟩,⟨(R Z2210 u35 35),Z5996,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3337,Z6672,Z3337,Z3337⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5082 u84 84),(R Z7693 u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1388,(R Z5584 u124 124),Z1388,Z1388⟩,⟨(R u57 Z2509 57),Z6168,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,Z6922,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z749 71),(R Z5183 u84 84),(R (R (R Z7825 u35 35) u99 99) u104 104),(R u71 Z749 71)⟩,⟨(R u64 Z1624 64),(R Z5670 u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2685,Z6318,Z2685,Z2685⟩,⟨Z3787,(R Z7090 u104 104),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R Z7183 u104 104),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5220 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,(R (R Z5707 u124 124) u127 127),Z1749,Z1749⟩,⟨(R (R Z2770 u85 85) u118 118),Z6366,(R (R Z2770 u85 85) u118 118),(R (R Z2770 u85 85) u118 118)⟩⟩,⟨⟨Z269,(R Z4582 u124 124),(R (R Z7346 u35 35) u99 99),Z269⟩,⟨Z1027,Z5373,Z1027,Z1027⟩,⟨Z1977,(R Z5841 u124 124),Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z6538,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z458,Z5012,(R (R (R Z7547 u35 35) u99 99) u104 104),Z458⟩,⟨(R u121 Z1270 121),(R Z5502 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,Z6046,Z2310,Z2310⟩,⟨Z3413,Z6734,Z3413,Z3413⟩⟩,⟨⟨Z646,(R Z5112 u84 84),(R Z7727 u108 108),Z646⟩,⟨Z1447,(R Z5609 u96 96),Z1447,Z1447⟩,⟨Z2589,Z6212,Z2589,Z2589⟩,⟨Z3613,(R Z6974 u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4128 u84 84),(R Z7237 u85 85),(R u65 Z32 65)⟩,⟨Z899,(R (R Z5245 u96 96) u124 124),Z899,Z899⟩,⟨Z1818,Z5768,Z1818,Z1818⟩,⟨Z2855,(R Z6404 u85 85),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4731 u124 124) u127 127),Z7409,(R u7 Z317 7)⟩,⟨Z1114,(R Z5414 u127 127),Z1114,Z1114⟩,⟨Z2056,(R Z5864 u124 124),Z2056,Z2056⟩,⟨(R Z3095 u58 58),(R Z6586 u108 108),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z486,(R Z5049 u124 124),Z7596,Z486⟩,⟨Z1325,(R Z5530 u124 124),Z1325,Z1325⟩,⟨Z2413,Z6096,Z2413,Z2413⟩,⟨Z3456,(R Z6819 u85 85),Z3456,Z3456⟩⟩,⟨⟨Z683,(R Z5129 u84 84),(R Z7763 u108 108),Z683⟩,⟨(R u126 Z1545 126),(R Z5628 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2646,Z6244,Z2646,Z2646⟩,⟨Z3696,(R (R Z7009 u35 35) u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4264 u96 96),Z7264,(R u65 Z66 65)⟩,⟨Z941,(R Z5305 u124 124),Z941,Z941⟩,⟨Z1879,(R Z5787 u127 127),Z1879,Z1879⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z6446,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4929,(R Z7463 u104 104),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5432 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z5972,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R (R Z6638 u35 35) u99 99) u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u76 Z573 76),(R Z5068 u84 84),(R (R (R Z7660 u35 35) u85 85) u99 99),(R u76 Z573 76)⟩,⟨Z1369,(R Z5564 u124 124),Z1369,Z1369⟩,⟨Z2454,Z6132,Z2454,Z2454⟩,⟨Z3519,(R (R Z6866 u35 35) u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R Z5158 u84 84),(R Z7792 u108 108),(R u7 Z720 7)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5647 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2673,Z6292,Z2673,Z2673⟩,⟨Z3754,Z7054,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z164,(R Z4448 u96 96),Z7293,Z164⟩,⟨Z979,(R Z5341 u96 96),Z979,Z979⟩,⟨Z1921,(R Z5814 u124 124),Z1921,Z1921⟩,⟨(R u121 Z2953 121),(R Z6490 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R Z4977 u124 124),(R Z7502 u85 85),Z387⟩,⟨Z1205,Z5456,Z1205,Z1205⟩,⟨(R Z2238 u108 108),(R (R Z6004 u35 35) u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3353,(R Z6680 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z599,(R (R Z5086 u84 84) u124 124),(R (R Z7698 u35 35) u99 99),Z599⟩,⟨Z1392,(R Z5588 u96 96),Z1392,Z1392⟩,⟨(R u121 Z2538 121),Z6176,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3566,Z6932,Z3566,Z3566⟩⟩,⟨⟨Z774,(R Z5187 u84 84),(R (R Z7830 u35 35) u99 99),Z774⟩,⟨(R u65 Z1694 65),Z5676,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2695,(R Z6330 u104 104),Z2695,Z2695⟩,⟨Z3803,(R (R Z7121 u35 35) u99 99),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,Z7192,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z5227,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1753,Z5734,Z1753,Z1753⟩,⟨Z2828,(R (R Z6376 u35 35) u99 99),Z2828,Z2828⟩⟩,⟨⟨Z287,Z4600,(R Z7365 u104 104),Z287⟩,⟨Z1046,Z5383,Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5847,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),(R Z6550 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z467 76),Z5021,(R Z7568 u85 85),(R u76 Z467 76)⟩,⟨(R u121 Z1277 121),(R (R Z5508 u124 124) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z6056 u85 85),Z2332,Z2332⟩,⟨Z3424,Z6796,Z3424,Z3424⟩⟩,⟨⟨Z651,(R (R Z5116 u84 84) u96 96),(R Z7736 u104 104),Z651⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5614 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2607 u118 118),(R Z6220 u108 108),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3665,Z6983,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4154 u84 84),(R Z7244 u108 108),(R u1 Z36 1)⟩,⟨Z910,(R Z5275 u124 124),Z910,Z910⟩,⟨Z1833,(R Z5773 u127 127),Z1833,Z1833⟩,⟨(R Z2873 u127 127),Z6412,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4908 u84 84) u96 96),(R (R Z7437 u35 35) u99 99),(R u71 Z322 71)⟩,⟨(R (R Z1125 u85 85) u118 118),(R Z5418 u96 96),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨(R u57 Z2095 57),(R Z5869 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),Z6596,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z5054 u124 124),(R Z7634 u85 85),(R Z515 u12 12)⟩,⟨Z1336,(R Z5541 u127 127),Z1336,Z1336⟩,⟨Z2428,Z6106,Z2428,Z2428⟩,⟨Z3472,(R Z6835 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R Z700 u110 110),(R Z5135 u84 84),(R Z7771 u104 104),(R Z700 u110 110)⟩,⟨Z1554,(R Z5632 u96 96),Z1554,Z1554⟩,⟨(R Z2660 u99 99),Z6254,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3712,(R (R Z7020 u35 35) u99 99),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4369 u96 96),(R (R (R Z7274 u35 35) u99 99) u108 108),(R u65 Z70 65)⟩,⟨Z958,(R Z5311 u127 127),Z958,Z958⟩,⟨Z1894,(R Z5795 u127 127),Z1894,Z1894⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),(R Z6454 u85 85),(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4939 u96 96),(R (R Z7472 u35 35) u99 99),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5436 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5980,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z6646 u35 35) u99 99),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5073 u84 84),(R (R (R Z7672 u35 35) u85 85) u99 99),(R u76 Z578 76)⟩,⟨Z1375,(R Z5575 u124 124),Z1375,Z1375⟩,⟨Z2463,(R (R Z6142 u35 35) u99 99),Z2463,Z2463⟩,⟨Z3525,(R (R Z6894 u35 35) u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5170 u84 84) u124 124),(R (R (R Z7799 u35 35) u99 99) u108 108),(R u71 Z733 71)⟩,⟨(R Z1605 u127 127),(R (R Z5651 u96 96) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2677,Z6300,Z2677,Z2677⟩,⟨Z3775,(R Z7064 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4463 u96 96) u124 124),(R Z7302 u104 104),(R Z190 u84 84)⟩,⟨Z983,(R Z5345 u96 96),Z983,Z983⟩,⟨Z1925,Z5820,Z1925,Z1925⟩,⟨(R u121 Z2957 121),(R (R Z6506 u35 35) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4983 u96 96),Z7512,(R u1 Z404 1)⟩,⟨Z1224,(R Z5471 u124 124),Z1224,Z1224⟩,⟨Z2243,(R Z6014 u108 108),Z2243,Z2243⟩,⟨Z3372,(R Z6690 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z618,(R Z5091 u84 84),Z7704,Z618⟩,⟨Z1396,(R Z5592 u96 96),Z1396,Z1396⟩,⟨(R u121 Z2547 121),Z6184,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,(R Z6942 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5191 u84 84) u127 127),(R (R Z7843 u104 104) u108 108),(R Z783 u12 12)⟩,⟨(R Z1706 u99 99),(R Z5686 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2716 u84 84) u124 124),Z6338,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3824,(R Z7140 u104 104),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3922 u96 96),(R Z7198 u108 108),(R u65 Z22 65)⟩,⟨Z875,(R Z5235 u96 96),Z875,Z875⟩,⟨Z1757,(R (R Z5752 u124 124) u127 127),Z1757,Z1757⟩,⟨Z2837,(R Z6386 u108 108),Z2837,Z2837⟩⟩,⟨⟨Z295,(R Z4648 u127 127),(R (R (R Z7378 u35 35) u99 99) u104 104),Z295⟩,⟨Z1077,(R Z5401 u124 124),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R (R Z5852 u124 124) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6560,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z476,Z5029,Z7582,Z476⟩,⟨Z1302,(R Z5513 u96 96),Z1302,Z1302⟩,⟨(R Z2344 u110 110),Z6068,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3430,Z6807,Z3430,Z3430⟩⟩,⟨⟨Z657,(R (R Z5120 u84 84) u96 96),(R (R (R Z7749 u35 35) u99 99) u104 104),Z657⟩,⟨Z1496,(R Z5618 u96 96),Z1496,Z1496⟩,⟨Z2613,Z6228,Z2613,Z2613⟩,⟨Z3674,Z6991,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4179 u84 84),(R Z7252 u104 104),(R u1 Z40 1)⟩,⟨(R Z914 u84 84),(R Z5291 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1860,Z5779,Z1860,Z1860⟩,⟨Z2878,(R (R Z6424 u35 35) u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z327 71),(R Z4915 u84 84),Z7443,(R u71 Z327 71)⟩,⟨Z1129,Z5423,Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z5954,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3221 64),Z6606,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u76 Z520 76),(R Z5058 u84 84),(R Z7642 u85 85),(R u76 Z520 76)⟩,⟨Z1340,Z5552,Z1340,Z1340⟩,⟨Z2434,Z6114,Z2434,Z2434⟩,⟨Z3495,(R (R Z6841 u35 35) u99 99),Z3495,Z3495⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5147 u84 84) u127 127),(R (R Z7779 u35 35) u99 99),(R Z704 u110 110)⟩,⟨Z1568,(R Z5638 u96 96),Z1568,Z1568⟩,⟨(R Z2664 u99 99),Z6262,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3721,(R Z7029 u104 104),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4393,(R (R Z7283 u104 104) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),Z5319,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,(R Z5800 u124 124),Z1899,Z1899⟩,⟨(R u57 Z2945 57),(R (R (R Z6468 u35 35) u85 85) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4953 u96 96),(R Z7481 u104 104),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R Z5440 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u110 110),Z5988,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3321,(R Z6656 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z586 76),(R Z5078 u84 84),Z7688,(R u76 Z586 76)⟩,⟨Z1384,(R Z5580 u127 127),Z1384,Z1384⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6152 u104 104),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3534,(R Z6912 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z742 71),(R Z5178 u84 84),(R (R Z7821 u35 35) u99 99),(R u71 Z742 71)⟩,⟨Z1614,Z5663,Z1614,Z1614⟩,⟨Z2681,Z6310,Z2681,Z2681⟩,⟨Z3782,(R Z7077 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4468 u96 96) u127 127),Z7307,(R u7 (R u1 Z206 1) 7)⟩,⟨Z987,(R Z5349 u96 96),Z987,Z987⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5830 u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z6516 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4987 u96 96),Z7522,(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5480 u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2248,Z6024,Z2248,Z2248⟩,⟨Z3378,(R Z6698 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z624,(R Z5096 u84 84),(R (R (R Z7714 u35 35) u99 99) u108 108),Z624⟩,⟨Z1403,(R (R Z5597 u96 96) u127 127),Z1403,Z1403⟩,⟨Z2560,Z6194,Z2560,Z2560⟩,⟨Z3591,Z6951,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z795 76),Z5201,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1726,Z5693,Z1726,Z1726⟩,⟨Z2735,Z6348,Z2735,Z2735⟩,⟨Z3835,(R (R (R Z7154 u35 35) u99 99) u108 108),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,Z7173,(R u1 Z6 1)⟩,⟨Z811,Z5208,Z811,Z811⟩,⟨Z1743,(R Z5703 u124 124),Z1743,Z1743⟩,⟨(R Z2766 u118 118),Z6358,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z247,(R Z4548 u124 124),(R (R (R Z7336 u35 35) u85 85) u99 99),Z247⟩,⟨Z994,Z5357,Z994,Z994⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z5836 u127 127),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6532,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5000 u124 124),Z7530,(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5497 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,Z6036,Z2259,Z2259⟩,⟨Z3388,Z6712,Z3388,Z3388⟩⟩,⟨⟨Z638,(R Z5105 u84 84),(R Z7724 u104 104),Z638⟩,⟨(R Z1419 u12 12),(R (R Z5606 u96 96) u124 124),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R Z2584 u58 58),Z6204,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3609,Z6965,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4120 u127 127),Z7206,(R u65 Z29 65)⟩,⟨Z887,(R Z5240 u96 96),Z887,Z887⟩,⟨Z1762,(R Z5759 u124 124),Z1762,Z1762⟩,⟨Z2850,Z6398,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z308 7),(R Z4716 u124 124),(R (R Z7388 u104 104) u108 108),(R u7 Z308 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5409,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2053,(R Z5860 u124 124),Z2053,Z2053⟩,⟨(R u64 Z3088 64),Z6580,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5040 u124 124),(R (R Z7590 u35 35) u99 99),(R u76 Z481 76)⟩,⟨Z1316,(R Z5518 u96 96),Z1316,Z1316⟩,⟨Z2402,(R Z6084 u104 104),Z2402,Z2402⟩,⟨Z3447,Z6816,Z3447,Z3447⟩⟩,⟨⟨Z679,(R (R (R Z5125 u84 84) u96 96) u124 124),(R (R Z7759 u104 104) u108 108),Z679⟩,⟨(R u126 Z1535 126),(R (R Z5624 u96 96) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2640,Z6238,Z2640,Z2640⟩,⟨Z3691,Z7001,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4204 u96 96),(R Z7260 u104 104),(R u65 Z63 65)⟩,⟨Z926,(R Z5301 u124 124),Z926,Z926⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5784 u124 124),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2897,(R Z6436 u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z332 71),Z4921,(R Z7457 u108 108),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z5429 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z5964,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z6632 u35 35) u99 99),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u76 Z529 76),(R Z5065 u84 84),(R Z7654 u85 85),(R u76 Z529 76)⟩,⟨Z1355,Z5561,Z1355,Z1355⟩,⟨(R Z2451 u127 127),(R Z6124 u85 85),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3509,(R (R Z6856 u35 35) u99 99),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z714 7),(R Z5154 u84 84),(R Z7788 u104 104),(R u7 Z714 7)⟩,⟨Z1590,(R Z5644 u96 96),Z1590,Z1590⟩,⟨Z2669,(R Z6278 u108 108),Z2669,Z2669⟩,⟨Z3738,(R Z7048 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z160,(R Z4420 u127 127),(R Z7288 u108 108),Z160⟩,⟨Z976,(R Z5327 u96 96),Z976,Z976⟩,⟨Z1914,(R Z5809 u124 124),Z1914,Z1914⟩,⟨(R u121 Z2950 121),(R (R Z6480 u85 85) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4966 u96 96),Z7492,(R u71 Z365 71)⟩,⟨Z1197,(R Z5452 u124 124),Z1197,Z1197⟩,⟨(R Z2213 u35 35),Z5998,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3341,(R (R Z6674 u104 104) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5083 u84 84),Z7695,(R (R u76 Z596 76) u108 108)⟩,⟨Z1389,(R Z5585 u127 127),Z1389,Z1389⟩,⟨(R u57 Z2512 57),Z6170,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R (R Z6925 u35 35) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),(R Z5184 u84 84),(R (R (R Z7826 u35 35) u99 99) u104 104),(R u71 Z751 71)⟩,⟨(R u64 Z1625 64),(R Z5671 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2686,(R (R Z6322 u35 35) u99 99),Z2686,Z2686⟩,⟨Z3789,Z7093,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3864,(R Z7184 u108 108),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5221 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,(R Z5715 u124 124),Z1750,Z1750⟩,⟨Z2825,Z6368,Z2825,Z2825⟩⟩,⟨⟨Z270,(R Z4584 u124 124),Z7351,Z270⟩,⟨Z1032,Z5375,Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z5842 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R (R Z6542 u35 35) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z459,Z5014,(R (R (R Z7548 u35 35) u99 99) u108 108),Z459⟩,⟨(R u121 Z1271 121),(R Z5504 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6048,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3415,(R Z6744 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z647,(R (R Z5113 u84 84) u124 124),Z7732,Z647⟩,⟨Z1461,(R Z5610 u96 96),Z1461,Z1461⟩,⟨Z2590,(R Z6214 u104 104),Z2590,Z2590⟩,⟨Z3620,(R (R (R Z6975 u35 35) u85 85) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4140 u84 84) u96 96),Z7239,(R u65 Z33 65)⟩,⟨Z907,(R (R Z5246 u96 96) u127 127),Z907,Z907⟩,⟨Z1829,Z5770,Z1829,Z1829⟩,⟨Z2857,Z6406,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4732 u124 124) u127 127),(R Z7424 u85 85),(R u71 Z318 71)⟩,⟨Z1116,(R Z5415 u124 124),Z1116,Z1116⟩,⟨Z2083,(R Z5866 u124 124),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6588 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z491,Z5051,Z7610,Z491⟩,⟨Z1326,(R Z5531 u127 127),Z1326,Z1326⟩,⟨Z2417,Z6100,Z2417,Z2417⟩,⟨Z3469,Z6829,Z3469,Z3469⟩⟩,⟨⟨Z684,(R Z5131 u84 84),(R Z7764 u108 108),Z684⟩,⟨(R u126 Z1546 126),(R Z5629 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2648,(R Z6246 u85 85),Z2648,Z2648⟩,⟨Z3707,Z7014,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4308 u124 124),(R (R Z7265 u35 35) u99 99),(R u65 Z67 65)⟩,⟨Z942,Z5307,Z942,Z942⟩,⟨Z1885,(R (R Z5788 u124 124) u127 127),Z1885,Z1885⟩,⟨(R (R Z2926 u118 118) u128 128),Z6448,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4931,(R (R (R Z7469 u35 35) u99 99) u104 104),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z5433 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5974,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R (R Z6640 u35 35) u99 99) u108 108),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z5069 u84 84),(R (R (R (R Z7668 u35 35) u85 85) u99 99) u104 104),(R u76 Z574 76)⟩,⟨Z1372,(R Z5565 u127 127),Z1372,Z1372⟩,⟨Z2459,Z6134,Z2459,Z2459⟩,⟨Z3521,(R (R Z6868 u35 35) u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R Z5159 u84 84),(R Z7793 u108 108),(R u7 Z722 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5648 u96 96) u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2674,Z6294,Z2674,Z2674⟩,⟨Z3756,Z7058,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4456 u96 96),Z7297,(R Z166 u12 12)⟩,⟨Z980,(R Z5342 u96 96),Z980,Z980⟩,⟨Z1922,(R Z5815 u127 127),Z1922,Z1922⟩,⟨(R u121 Z2954 121),(R Z6492 u85 85),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4978 u127 127),(R Z7503 u85 85),(R u1 Z389 1)⟩,⟨Z1206,(R Z5462 u124 124),Z1206,Z1206⟩,⟨(R (R Z2239 u99 99) u108 108),Z6008,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3355,(R Z6682 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z606,(R (R Z5087 u84 84) u127 127),(R Z7701 u108 108),Z606⟩,⟨Z1393,(R Z5589 u96 96),Z1393,Z1393⟩,⟨(R u121 Z2541 121),Z6178,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,Z6936,Z3568,Z3568⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5188 u84 84) u124 124),(R (R Z7831 u35 35) u99 99),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5678 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2698,(R Z6332 u104 104),Z2698,Z2698⟩,⟨Z3805,(R Z7123 u104 104),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,Z7193,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5231,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1754,(R Z5741 u124 124),Z1754,Z1754⟩,⟨Z2830,Z6380,Z2830,Z2830⟩⟩,⟨⟨Z289,(R Z4614 u124 124),(R Z7366 u108 108),Z289⟩,⟨Z1047,(R Z5388 u124 124),Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R Z5848 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),(R Z6552 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z469 76),Z5022,(R Z7569 u85 85),(R u76 Z469 76)⟩,⟨(R u121 Z1279 121),(R Z5509 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,Z6058,Z2334,Z2334⟩,⟨Z3425,(R (R Z6799 u35 35) u99 99),Z3425,Z3425⟩⟩,⟨⟨Z652,(R (R Z5117 u84 84) u96 96),(R Z7737 u108 108),Z652⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5615 u96 96) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2608 u118 118),Z6222,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3666,(R (R Z6985 u35 35) u99 99),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4156 u84 84),Z7245,(R u1 Z37 1)⟩,⟨(R Z911 u84 84),Z5278,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1835,Z5774,Z1835,Z1835⟩,⟨(R Z2875 u127 127),Z6414,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4909 u84 84),(R Z7439 u104 104),(R u71 Z324 71)⟩,⟨(R (R Z1126 u85 85) u118 118),Z5419,(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨(R u121 Z2112 121),(R Z5870 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3206 126),Z6600,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z5055 u127 127),(R (R (R Z7636 u35 35) u85 85) u99 99),(R Z517 u12 12)⟩,⟨Z1337,(R Z5549 u124 124),Z1337,Z1337⟩,⟨Z2429,Z6108,Z2429,Z2429⟩,⟨Z3473,Z6837,Z3473,Z3473⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5136 u84 84) u124 124),(R (R Z7776 u35 35) u99 99),(R Z701 u110 110)⟩,⟨Z1557,(R Z5635 u96 96),Z1557,Z1557⟩,⟨Z2661,Z6256,Z2661,Z2661⟩,⟨Z3713,(R (R Z7021 u35 35) u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4372 u96 96),(R (R Z7275 u35 35) u99 99),(R u65 Z71 65)⟩,⟨Z961,(R (R Z5312 u124 124) u127 127),Z961,Z961⟩,⟨Z1895,Z5796,Z1895,Z1895⟩,⟨(R u57 Z2939 57),(R Z6456 u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4946,(R (R Z7473 u35 35) u99 99),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5437 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,(R Z5982 u85 85),Z2171,Z2171⟩,⟨Z3318,(R (R Z6648 u35 35) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5075 u84 84) u96 96),(R (R Z7674 u85 85) u108 108),(R u76 Z580 76)⟩,⟨Z1376,(R Z5576 u127 127),Z1376,Z1376⟩,⟨Z2472,(R (R Z6144 u35 35) u99 99),Z2472,Z2472⟩,⟨Z3527,(R Z6897 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z736 71),(R Z5172 u84 84),(R (R Z7802 u35 35) u99 99),(R u71 Z736 71)⟩,⟨Z1611,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1611,Z1611⟩,⟨Z2678,(R Z6302 u85 85),Z2678,Z2678⟩,⟨Z3776,Z7068,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4464 u96 96) u124 124),(R Z7303 u108 108),Z194⟩,⟨Z984,(R Z5346 u96 96),Z984,Z984⟩,⟨Z1928,(R Z5821 u124 124),Z1928,Z1928⟩,⟨(R u121 Z2958 121),(R (R Z6508 u35 35) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4984 u96 96),Z7513,(R u1 Z405 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5472 u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2244,(R Z6016 u108 108),Z2244,Z2244⟩,⟨Z3373,(R Z6692 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z620,(R Z5093 u84 84),(R (R Z7705 u35 35) u99 99),Z620⟩,⟨Z1398,(R Z5593 u96 96),Z1398,Z1398⟩,⟨(R u121 Z2548 121),(R Z6186 u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,Z6946,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5192 u84 84) u124 124) u127 127),(R (R Z7844 u104 104) u108 108),(R u76 Z785 76)⟩,⟨Z1712,Z5687,Z1712,Z1712⟩,⟨(R (R Z2717 u84 84) u124 124),Z6340,(R (R Z2717 u84 84) u124 124),(R (R Z2717 u84 84) u124 124)⟩,⟨Z3825,(R Z7141 u108 108),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4050 u84 84),Z7199,(R u65 Z23 65)⟩,⟨Z877,(R Z5236 u96 96),Z877,Z877⟩,⟨Z1758,Z5754,Z1758,Z1758⟩,⟨Z2839,(R Z6388 u108 108),Z2839,Z2839⟩⟩,⟨⟨Z296,Z4652,(R (R (R Z7379 u35 35) u99 99) u108 108),Z296⟩,⟨Z1079,(R Z5402 u127 127),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z5854,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),Z6562,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z5034 u124 124),(R Z7584 u108 108),(R u76 Z477 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5514 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2345 u110 110),(R (R Z6074 u35 35) u99 99),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3441,Z6808,Z3441,Z3441⟩⟩,⟨⟨Z663,(R (R Z5121 u84 84) u96 96),(R (R (R Z7750 u35 35) u99 99) u108 108),Z663⟩,⟨(R Z1497 u85 85),(R Z5619 u96 96),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2620,Z6230,Z2620,Z2620⟩,⟨Z3675,Z6992,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4182 u84 84) u124 124),(R Z7253 u108 108),(R u1 Z42 1)⟩,⟨Z915,Z5292,Z915,Z915⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z5780,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2884,Z6428,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z328 71),(R Z4916 u84 84),Z7444,(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5424,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z5956,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3231,Z6608,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z522 76),(R Z5059 u84 84),(R (R Z7648 u85 85) u108 108),(R u76 Z522 76)⟩,⟨Z1341,Z5556,Z1341,Z1341⟩,⟨Z2440,Z6116,Z2440,Z2440⟩,⟨Z3498,Z6842,Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z5148 u84 84),(R (R Z7780 u35 35) u99 99),Z705⟩,⟨Z1574,(R Z5640 u96 96),Z1574,Z1574⟩,⟨(R Z2665 u99 99),(R (R Z6268 u35 35) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3727,(R Z7030 u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4405,(R Z7284 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u84 84),Z5320,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1900,(R Z5801 u127 127),Z1900,Z1900⟩,⟨(R u57 Z2946 57),(R Z6472 u85 85),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4955,(R Z7482 u104 104),(R u7 Z344 7)⟩,⟨(R Z1177 u85 85),(R (R Z5441 u96 96) u124 124),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R (R Z2188 u108 108) u110 110),Z5990,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3322,(R Z6660 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z589 76),(R Z5079 u84 84),(R (R Z7690 u35 35) u99 99),(R u76 Z589 76)⟩,⟨Z1385,Z5581,Z1385,Z1385⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z6154 u108 108),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3545,Z6916,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z745 71),(R Z5180 u84 84),(R (R Z7822 u35 35) u99 99),(R u71 Z745 71)⟩,⟨(R u64 Z1615 64),Z5665,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2682,Z6312,Z2682,Z2682⟩,⟨Z3783,(R Z7078 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4501,Z7310,(R u7 (R u1 Z207 1) 7)⟩,⟨Z988,(R (R Z5350 u96 96) u124 124),Z988,Z988⟩,⟨(R (R Z1950 u46 46) u54 54),Z5832,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z6518 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4989 u96 96) u124 124),(R (R Z7524 u35 35) u99 99),(R u65 Z422 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5486 u124 124),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2250,Z6026,Z2250,Z2250⟩,⟨Z3382,(R Z6700 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z625,(R Z5099 u84 84),(R (R Z7715 u35 35) u99 99),Z625⟩,⟨Z1405,(R Z5599 u96 96),Z1405,Z1405⟩,⟨Z2563,Z6196,Z2563,Z2563⟩,⟨Z3593,(R Z6955 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u76 Z797 76),Z5204,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1729,Z5695,Z1729,Z1729⟩,⟨(R (R Z2740 u54 54) u61 61),Z6350,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3837,(R (R Z7156 u35 35) u99 99),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3861,Z7177,(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R Z5209 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R Z5705 u124 124),Z1744,Z1744⟩,⟨(R (R Z2767 u85 85) u118 118),Z6360,(R (R Z2767 u85 85) u118 118),(R (R Z2767 u85 85) u118 118)⟩⟩,⟨⟨Z267,Z4566,(R (R Z7339 u85 85) u108 108),Z267⟩,⟨Z996,(R Z5361 u124 124),Z996,Z996⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5837 u124 124) u127 127),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6534,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z436,Z5008,Z7531,Z436⟩,⟨(R u121 Z1265 121),(R Z5498 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2267 u12 12),Z6040,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3390,Z6717,Z3390,Z3390⟩⟩,⟨⟨Z641,(R Z5107 u84 84),(R Z7725 u104 104),Z641⟩,⟨(R u76 Z1423 76),(R (R Z5607 u96 96) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6206 u35 35) u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3610,(R Z6967 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4123 u84 84),(R (R (R Z7231 u35 35) u85 85) u99 99),(R u65 Z30 65)⟩,⟨Z895,(R Z5241 u96 96),Z895,Z895⟩,⟨Z1763,(R Z5760 u127 127),Z1763,Z1763⟩,⟨Z2852,Z6400,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z314 7),(R Z4722 u124 124),(R Z7390 u104 104),(R u7 Z314 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5410 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2054,(R Z5861 u127 127),Z2054,Z2054⟩,⟨(R u64 Z3090 64),(R Z6582 u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u76 Z482 76),(R Z5041 u127 127),Z7591,(R u76 Z482 76)⟩,⟨Z1317,(R (R Z5519 u96 96) u124 124),Z1317,Z1317⟩,⟨Z2404,(R Z6086 u108 108),Z2404,Z2404⟩,⟨Z3451,Z6817,Z3451,Z3451⟩⟩,⟨⟨Z680,(R (R (R Z5126 u84 84) u96 96) u127 127),(R Z7760 u104 104),Z680⟩,⟨(R u126 Z1536 126),(R Z5625 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2643,Z6240,Z2643,Z2643⟩,⟨Z3692,(R (R Z7002 u35 35) u99 99),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4212,(R Z7261 u108 108),(R u65 Z64 65)⟩,⟨Z938,(R Z5302 u127 127),Z938,Z938⟩,⟨Z1871,(R Z5785 u127 127),Z1871,Z1871⟩,⟨(R u64 Z2898 64),Z6440,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4924 u96 96),Z7458,(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),(R Z5430 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,Z5968,Z2131,Z2131⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R (R Z6634 u35 35) u99 99) u104 104),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z535,(R Z5066 u84 84),(R (R Z7655 u85 85) u104 104),Z535⟩,⟨Z1358,Z5562,Z1358,Z1358⟩,⟨(R Z2452 u127 127),Z6128,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3515,(R (R (R Z6864 u35 35) u99 99) u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5155 u84 84) u124 124),(R Z7789 u104 104),(R u7 Z716 7)⟩,⟨Z1591,(R (R Z5645 u96 96) u124 124),Z1591,Z1591⟩,⟨Z2670,Z6284,Z2670,Z2670⟩,⟨Z3739,(R Z7049 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4428 u96 96),(R Z7289 u108 108),(R Z162 u12 12)⟩,⟨Z977,(R Z5338 u124 124),Z977,Z977⟩,⟨Z1919,(R Z5810 u127 127),Z1919,Z1919⟩,⟨(R u121 Z2951 121),(R Z6484 u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4968,(R (R Z7494 u35 35) u99 99),(R u71 Z366 71)⟩,⟨Z1200,(R Z5453 u127 127),Z1200,Z1200⟩,⟨(R (R Z2236 u99 99) u108 108),Z6000,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3351,(R (R Z6676 u104 104) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5084 u84 84),Z7696,(R (R u76 Z597 76) u108 108)⟩,⟨Z1390,(R (R Z5586 u124 124) u127 127),Z1390,Z1390⟩,⟨(R u57 Z2518 57),Z6172,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,(R Z6927 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z754,(R (R Z5185 u84 84) u124 124),(R (R (R Z7828 u35 35) u99 99) u108 108),Z754⟩,⟨(R u1 Z1666 1),Z5672,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2687,(R (R Z6324 u35 35) u99 99),Z2687,Z2687⟩,⟨Z3795,(R (R (R Z7111 u35 35) u85 85) u99 99),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,Z7187,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5222 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,(R Z5730 u124 124),Z1751,Z1751⟩,⟨Z2826,Z6370,Z2826,Z2826⟩⟩,⟨⟨Z271,(R Z4588 u127 127),(R Z7358 u108 108),Z271⟩,⟨Z1038,(R Z5380 u124 124),Z1038,Z1038⟩,⟨(R u7 Z1986 7),Z5844,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),(R (R Z6544 u35 35) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z461 u12 12),Z5015,(R (R Z7551 u35 35) u99 99),(R Z461 u12 12)⟩,⟨(R u121 Z1274 121),(R Z5505 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6052,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3417,(R Z6760 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z649,(R (R Z5114 u84 84) u127 127),(R (R Z7734 u35 35) u99 99),Z649⟩,⟨Z1464,(R Z5611 u96 96),Z1464,Z1464⟩,⟨Z2596,(R Z6216 u104 104),Z2596,Z2596⟩,⟨Z3661,(R Z6976 u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4150 u84 84),(R (R Z7241 u35 35) u99 99),(R u65 Z34 65)⟩,⟨Z908,(R Z5256 u124 124),Z908,Z908⟩,⟨Z1830,Z5771,Z1830,Z1830⟩,⟨Z2858,Z6408,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z320 71),(R Z4904 u84 84),(R (R Z7429 u85 85) u104 104),(R u71 Z320 71)⟩,⟨Z1119,(R Z5416 u127 127),Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R Z5867 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6590,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,(R Z5052 u124 124),(R Z7619 u108 108),Z493⟩,⟨Z1328,Z5534,Z1328,Z1328⟩,⟨Z2423,Z6102,Z2423,Z2423⟩,⟨Z3470,(R (R Z6832 u35 35) u99 99),Z3470,Z3470⟩⟩,⟨⟨Z689,(R Z5132 u84 84),Z7767,Z689⟩,⟨(R Z1547 u96 96),(R (R Z5630 u96 96) u124 124),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2652,(R Z6248 u85 85),Z2652,Z2652⟩,⟨Z3708,(R (R (R Z7017 u35 35) u99 99) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4312 u127 127),(R Z7267 u104 104),(R u65 Z68 65)⟩,⟨Z943,(R Z5309 u127 127),Z943,Z943⟩,⟨Z1888,Z5793,Z1888,Z1888⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6450 u85 85),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4935 u124 124),(R (R (R Z7470 u35 35) u99 99) u108 108),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z5434 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5976,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z6642 u35 35) u99 99),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5071 u84 84) u124 124),(R (R (R (R Z7669 u35 35) u85 85) u99 99) u108 108),(R u76 Z575 76)⟩,⟨Z1373,(R Z5570 u124 124),Z1373,Z1373⟩,⟨Z2461,Z6136,Z2461,Z2461⟩,⟨Z3522,Z6887,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R Z5162 u84 84),Z7795,(R u7 Z723 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5649 u96 96) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2675,Z6296,Z2675,Z2675⟩,⟨Z3757,(R (R Z7061 u35 35) u99 99),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4459 u96 96),Z7298,(R u76 Z182 76)⟩,⟨Z981,(R Z5343 u96 96),Z981,Z981⟩,⟨Z1923,(R (R Z5816 u124 124) u127 127),Z1923,Z1923⟩,⟨(R u121 Z2955 121),Z6496,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4979 u96 96),(R Z7504 u85 85),(R u1 Z392 1)⟩,⟨Z1207,(R Z5463 u127 127),Z1207,Z1207⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6010 u104 104),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3357,(R Z6684 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z609,(R Z5088 u84 84),Z7702,Z609⟩,⟨Z1394,(R Z5590 u96 96),Z1394,Z1394⟩,⟨(R u121 Z2542 121),Z6180,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,(R (R Z6939 u35 35) u99 99),Z3569,Z3569⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5189 u84 84) u127 127),(R (R Z7832 u35 35) u99 99),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5679 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2704,(R Z6334 u108 108),Z2704,Z2704⟩,⟨Z3806,Z7126,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R (R Z7195 u35 35) u99 99),(R u65 Z20 65)⟩,⟨(R Z859 u85 85),(R Z5233 u124 124),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1755,(R Z5745 u124 124),Z1755,Z1755⟩,⟨Z2833,(R Z6382 u104 104),Z2833,Z2833⟩⟩,⟨⟨Z293,(R Z4616 u124 124),(R (R Z7370 u35 35) u99 99),Z293⟩,⟨Z1049,(R Z5395 u124 124),Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R Z5850 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z6554 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z5027 u124 124),Z7578,(R u76 Z470 76)⟩,⟨(R u121 Z1280 121),(R Z5511 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z6060,Z2336,Z2336⟩,⟨Z3427,(R Z6802 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z653,(R (R Z5118 u84 84) u96 96),Z7740,Z653⟩,⟨Z1479,(R (R Z5616 u96 96) u127 127),Z1479,Z1479⟩,⟨(R Z2611 u118 118),Z6224,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3670,(R Z6988 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4162 u84 84),Z7247,(R u1 Z38 1)⟩,⟨(R Z912 u84 84),Z5288,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1836,Z5776,Z1836,Z1836⟩,⟨(R Z2876 u127 127),Z6416,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4912 u84 84),(R Z7440 u108 108),(R u71 Z325 71)⟩,⟨(R (R Z1127 u85 85) u118 118),Z5420,(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨(R u121 Z2115 121),(R (R Z5871 u124 124) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R Z6602 u35 35) u99 99),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5056 u124 124) u127 127),(R (R Z7639 u85 85) u108 108),(R Z518 u12 12)⟩,⟨Z1338,(R Z5550 u127 127),Z1338,Z1338⟩,⟨Z2431,Z6110,Z2431,Z2431⟩,⟨Z3475,Z6838,Z3475,Z3475⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5137 u84 84) u127 127),(R (R (R Z7777 u35 35) u99 99) u104 104),(R Z702 u110 110)⟩,⟨Z1560,(R (R Z5636 u96 96) u124 124),Z1560,Z1560⟩,⟨(R Z2662 u99 99),Z6258,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3715,Z7025,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4390,(R (R Z7276 u35 35) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),Z5313,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,Z5798,Z1897,Z1897⟩,⟨(R u57 Z2940 57),(R Z6460 u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4950 u124 124),(R (R Z7479 u104 104) u108 108),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R Z5438 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5984 u85 85),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3319,(R (R Z6650 u35 35) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z583 76),(R Z5076 u84 84),(R (R (R Z7678 u85 85) u104 104) u108 108),(R u76 Z583 76)⟩,⟨Z1378,Z5578,Z1378,Z1378⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z6148,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩,⟨Z3530,Z6906,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z739 71),(R Z5173 u84 84),(R (R (R Z7818 u35 35) u99 99) u104 104),(R u71 Z739 71)⟩,⟨Z1612,Z5660,Z1612,Z1612⟩,⟨Z2679,(R Z6304 u85 85),Z2679,Z2679⟩,⟨Z3778,Z7072,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4466 u96 96) u127 127),Z7304,(R u7 (R u1 Z195 1) 7)⟩,⟨Z985,(R Z5347 u96 96),Z985,Z985⟩,⟨Z1931,(R Z5822 u127 127),Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z6512,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4985 u96 96),(R (R Z7515 u35 35) u99 99),(R u65 Z415 65)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5474,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2245,Z6018,Z2245,Z2245⟩,⟨Z3375,(R Z6694 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z621,(R Z5094 u84 84),(R Z7707 u104 104),Z621⟩,⟨Z1399,(R Z5595 u96 96),Z1399,Z1399⟩,⟨(R u121 Z2550 121),(R Z6188 u85 85),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3583,Z6949,Z3583,Z3583⟩⟩,⟨⟨Z788,Z5193,(R (R Z7845 u104 104) u108 108),Z788⟩,⟨Z1723,(R Z5691 u124 124),Z1723,Z1723⟩,⟨(R (R Z2718 u84 84) u124 124),Z6342,(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩,⟨Z3830,(R (R Z7145 u35 35) u99 99),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,Z7201,(R u65 Z25 65)⟩,⟨Z879,(R Z5237 u96 96),Z879,Z879⟩,⟨Z1759,Z5755,Z1759,Z1759⟩,⟨Z2842,Z6392,Z2842,Z2842⟩⟩,⟨⟨Z297,(R Z4688 u124 124),(R (R Z7380 u35 35) u99 99),Z297⟩,⟨Z1082,Z5405,Z1082,Z1082⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5855 u124 124),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z3059 121),Z6568,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z478 76),(R Z5035 u127 127),Z7586,(R u76 Z478 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5515 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2346 u110 110),(R (R Z6076 u35 35) u99 99),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3443,(R (R Z6811 u35 35) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5122 u84 84) u96 96),(R (R Z7752 u35 35) u99 99),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1498 u85 85),(R Z5620 u96 96),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2634 u35 35),Z6232,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3677,Z6995,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4184 u84 84) u124 124),Z7254,(R u1 Z43 1)⟩,⟨(R Z916 u84 84),(R Z5296 u124 124),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z5781 u124 124),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2885,(R Z6430 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z329 71),(R Z4918 u84 84),(R Z7449 u108 108),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5425,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z5958,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3237 u61 61),(R Z6610 u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5060 u84 84) u96 96),(R Z7649 u85 85),(R u76 Z523 76)⟩,⟨Z1346,(R Z5557 u124 124),Z1346,Z1346⟩,⟨(R Z2448 u127 127),Z6118,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3501,Z6846,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R Z5150 u84 84),(R (R Z7781 u35 35) u99 99),(R u7 Z707 7)⟩,⟨Z1577,(R (R Z5641 u96 96) u124 124),Z1577,Z1577⟩,⟨Z2666,Z6272,Z2666,Z2666⟩,⟨Z3733,(R Z7032 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4408,(R Z7285 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,Z5321,Z971,Z971⟩,⟨Z1902,Z5804,Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R (R Z6474 u85 85) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4959,(R Z7483 u108 108),(R u71 Z361 71)⟩,⟨Z1182,(R (R Z5442 u96 96) u127 127),Z1182,Z1182⟩,⟨Z2189,Z5992,Z2189,Z2189⟩,⟨Z3324,Z6664,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z593 76),(R Z5080 u84 84),Z7691,(R u76 Z593 76)⟩,⟨Z1386,(R Z5582 u124 124),Z1386,Z1386⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R Z6156 u108 108),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩,⟨Z3546,Z6918,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5181 u84 84) u124 124),(R (R (R (R Z7823 u35 35) u99 99) u104 104) u108 108),(R u71 Z746 71)⟩,⟨(R u64 Z1616 64),Z5666,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2683,Z6314,Z2683,Z2683⟩,⟨Z3784,Z7082,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4506 u124 124),(R Z7315 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z989,(R (R Z5351 u96 96) u127 127),Z989,Z989⟩,⟨Z1957,(R Z5833 u124 124),Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z6520 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4990 u96 96) u127 127),(R Z7526 u104 104),(R u65 Z424 65)⟩,⟨Z1235,(R Z5487 u127 127),Z1235,Z1235⟩,⟨Z2253,Z6028,Z2253,Z2253⟩,⟨Z3384,Z6704,Z3384,Z3384⟩⟩,⟨⟨Z626,(R (R Z5100 u84 84) u124 124),(R (R Z7716 u35 35) u99 99),Z626⟩,⟨Z1407,(R Z5601 u96 96),Z1407,Z1407⟩,⟨Z2576,Z6198,Z2576,Z2576⟩,⟨Z3594,Z6957,Z3594,Z3594⟩⟩,⟨⟨Z799,Z5205,Z799,Z799⟩,⟨Z1739,(R Z5696 u124 124),Z1739,Z1739⟩,⟨(R (R Z2741 u54 54) u61 61),Z6352,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3840,(R (R Z7157 u35 35) u99 99),Z3840,Z3840⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35902 ok35902)
