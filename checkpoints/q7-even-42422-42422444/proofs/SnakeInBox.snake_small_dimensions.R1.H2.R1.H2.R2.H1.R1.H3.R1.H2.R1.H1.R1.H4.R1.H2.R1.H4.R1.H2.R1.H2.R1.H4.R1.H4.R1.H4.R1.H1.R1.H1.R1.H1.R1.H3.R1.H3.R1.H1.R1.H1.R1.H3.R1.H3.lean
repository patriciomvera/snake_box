import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s27833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557292929064) (lf 972886377069412422) (lf 57349)) (node (lf 10625756950164884652048) (lf 116553870114856) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 1116998268757737530) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 5903588682303826657288) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 900799099506311300) (lf 981884783653765174) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786663433) (lf 125351439925288) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 81373255860236) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 1080983766396960858) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 116553870164020) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002018649834406036) (lf 1080987063388291168) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260711) (lf 9932767252) (lf 3260711) (lf 3260711))) (node (node (lf 14564139157) (lf 864776894657544220) (lf 14564139157) (lf 14564139157)) (node (lf 106115691372719) (lf 1117015860944044084) (lf 106115691372719) (lf 106115691372719)) (node (lf 8265136760400524181660) (lf 134702523695130) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3359079) (lf 11006509092) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597575) (lf 1116987274916986924) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 117653516009512) (lf 12953329809) (lf 12953329809)) (node (lf 7896134315035445444742) (lf 112157300195386) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974385) (lf 6493974564656153624584) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136196747268) (lf 116557292929082) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3020251173) (lf 94565113954348) (lf 3020251173) (lf 3020251173)) (node (lf 1695943) (lf 9150503904843137646664) (lf 1695943) (lf 1695943)) (node (lf 3195139) (lf 720652911562194956) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 85765799608348) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 1035933474257109044) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 1103490769484300296) (lf 1777753) (lf 1777753)) (node (lf 3359031) (lf 118757322850326) (lf 3359031) (lf 3359031))) (node (node (lf 120407060603027) (lf 8265006121918684200988) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624272048) (lf 1026920777309962294) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 16442982432) (lf 1843297) (lf 1843297)) (node (lf 3359091) (lf 8781623047872106397734) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483200005) (lf 116557561364532) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 1116998268757737512) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039095364) (lf 1117010363385823290) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1666396739890462770) (lf 828759097586614280) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647199) (lf 136348770959418) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1116987273641410604) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461164236816) (lf 981896876067078220) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3195149) (lf 891789697402585100) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 7895981168451274506268) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 981896874993221684) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 134699570298892) (lf 15101272279) (lf 15101272279)) (node (lf 3195211) (lf 891797393983979546) (lf 3195211) (lf 3195211))) (node (node (lf 86322065875085) (lf 7896161312436369653788) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 8265060179407863906358) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 134702523826218) (lf 15504007363) (lf 15504007363)) (node (lf 9060122635) (lf 891809488611885104) (lf 9060122635) (lf 9060122635)))) (node (node (node (lf 188423) (lf 131950724382772) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 1026937269984591912) (lf 56628540153895) (lf 56628540153895)) (node (lf 113813212455107) (lf 131948912394298) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147495) (lf 891787498379329544) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695919) (lf 1117004867103031372) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 9150666019036560490540) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 8412724221582542372950) (lf 14698569923) (lf 14698569923)) (node (lf 3211543) (lf 6125039689778361270292) (lf 3211543) (lf 3211543))) (node (node (lf 7896026205551422750854) (lf 1026906483658752028) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136352328261814) (lf 1008923970718318644) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558295504352788506) (lf 134700107169812) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342681) (lf 10738073632) (lf 3342681) (lf 3342681))) (node (node (lf 4228112407) (lf 94561490010152) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 8855446061760190873654) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219110) (lf 1103490773510832196) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 864776894657298439) (lf 118759604551760) (lf 864776894657298439) (lf 864776894657298439))))) (node (node (node (node (lf 155659) (lf 126452897726504) (lf 13556645962) (lf 155659)) (node (lf 10805829789) (lf 125351036878888) (lf 10805829789) (lf 10805829789)) (node (lf 56630687883331) (lf 981894675969933370) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856929871) (lf 5682263782215928414216) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 352267) (lf 100064887128118) (lf 352267) (lf 352267)) (node (lf 1333091880732491784) (lf 1117024657037197352) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120960038027404) (lf 8412679173491640680512) (lf 120960038027404) (lf 120960038027404)) (node (lf 25233924184) (lf 6272586616372495335436) (lf 25233924184) (lf 25233924184))) (node (node (lf 1204243) (lf 1080987064931844192) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 125351036928052) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 1103458883646619656) (lf 1761367) (lf 1761367)) (node (lf 3195179) (lf 90170020102166) (lf 3195179) (lf 3195179))) (node (node (lf 14564139145) (lf 963856087936090140) (lf 14564139145) (lf 14564139145)) (node (lf 12953575583) (lf 1080990361923141684) (lf 12953575583) (lf 12953575583)) (node (lf 15101255887) (lf 1103500666297057306) (lf 15101255887) (lf 15101255887)) (node (lf 3359083) (lf 7305703377987562766374) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335443) (lf 9060171828) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 126450682773544) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 981901273039798330) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 202317723467824) (lf 828752500516749320) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 112711552868493) (lf 117653516009483) (lf 112711552868493) (lf 112711552868493)) (node (lf 3020201997) (lf 8412535047308448284716) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434569) (lf 8486457146985404858440) (lf 62127843434569) (lf 62127843434569)) (node (lf 3318163) (lf 7969741114352389636108) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 954848888546983964) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 918844280247222324) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348809) (lf 1103512759717183496) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 828750302701420570) (lf 3547567) (lf 3547567))) (node (node (lf 981870491076804746) (lf 8855301932278463594524) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1597507) (lf 1116992771199549494) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 1103489671851704356) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3252619) (lf 972878685991010346) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 119852807651339) (lf 10000343173) (lf 10000343173)) (node (lf 55528357437477) (lf 954875276826345512) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 1080983764853276730) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007219) (lf 882806691161735176) (lf 2007219) (lf 2007219))) (node (node (lf 1187975) (lf 981890281211904064) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 8412580083304722071596) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 8855401042256591503444) (lf 5704933395) (lf 5704933395)) (node (lf 3326221) (lf 5682272796012252938260) (lf 3326221) (lf 3326221))) (node (node (lf 10256777031044682629126) (lf 8486276978811053899804) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 100617327796375) (lf 112157300195380) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 1103464382010146836) (lf 15101272277) (lf 15101272277)) (node (lf 3490125) (lf 6125057710773940551712) (lf 3490125) (lf 3490125))) (node (node (lf 121506572181645) (lf 954848890023739420) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530505150531) (lf 9150503894947532996662) (lf 55530505150531) (lf 55530505150531)) (node (lf 195719848542276) (lf 134701986218032) (lf 195719848542276) (lf 195719848542276)) (node (lf 126452897726475) (lf 118759067680816) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1237127) (lf 100064618299446) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 1008923970718318632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981896882577490058) (lf 7822320312737077985344) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986798647) (lf 909801896888844296) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 981901276059746388) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 918834384642424884) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 1026938369899003990) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326231) (lf 7305631310497920057364) (lf 3326231) (lf 3326231))) (node (node (lf 14563860629) (lf 1116978477548339228) (lf 14563860629) (lf 14563860629)) (node (lf 483381) (lf 1080981565829988404) (lf 483381) (lf 483381)) (node (lf 14698504347) (lf 1103469879702585366) (lf 14698504347) (lf 14698504347)) (node (lf 3473755) (lf 7305658340891777351716) (lf 3473755) (lf 3473755))) (node (node (lf 10671579287) (lf 954857684640038952) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 9150620988537844842550) (lf 117111478853765) (lf 117111478853765)) (node (lf 127008828350631) (lf 134703462613062) (lf 127008828350631) (lf 127008828350631)) (node (lf 963856091224653852) (lf 891817185193279550) (lf 963856091224653852) (lf 963856091224653852))))) (node (node (node (node (lf 1106053) (lf 136348502523944) (lf 130856380121176) (lf 1106053)) (node (lf 15100813471) (lf 136347495333928) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768226848774) (lf 1080973869248479290) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175194343) (lf 81372987424776) (lf 16175194343) (lf 16175194343))) (node (node (lf 1400971) (lf 105562176487482) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 900814488306352172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 8412724209487914467392) (lf 5436465227) (lf 5436465227)) (node (lf 1121531563521802424) (lf 693631313797922828) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 126453166194790) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880044) (lf 136347495383092) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104419557713788950) (lf 1103469878763061256) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3178801) (lf 96767089967126) (lf 3178801) (lf 3178801))) (node (node (lf 972878684649324680) (lf 1035913683047759900) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1581121) (lf 1117024657037197364) (lf 1581121) (lf 1581121)) (node (lf 14698602703) (lf 1103475377931894816) (lf 14698602703) (lf 14698602703)) (node (lf 3506539) (lf 972878685722574886) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1089541) (lf 105562176487476) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 900825483422728232) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 1080980466318344250) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175186096) (lf 828753600028393480) (lf 16175186096) (lf 16175186096))) (node (node (lf 112711552966797) (lf 123154362794042) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 954857684640153644) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 8412724213885960978504) (lf 62128917192781) (lf 62128917192781)) (node (lf 3547567) (lf 792710505600253964) (lf 3547567) (lf 3547567))) (node (node (lf 10537312403) (lf 1116978477548240924) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 1008916274136809524) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 1103469879031496716) (lf 66526963769429) (lf 66526963769429)) (node (lf 3342661) (lf 7969714100451206758426) (lf 3342661) (lf 3342661))) (node (node (lf 18143888236557) (lf 8265042150715703230492) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 7527172402059630149686) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 1103500666968145956) (lf 1859683) (lf 1859683)) (node (lf 3449251) (lf 7969903260431649685546) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 125353386082356) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 1026932871938015272) (lf 125905692565667) (lf 125905692565667)) (node (lf 972888033719779464) (lf 123152416636986) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1859795) (lf 12349145096) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 1080969472745799744) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 8265096202707324796972) (lf 7449600047) (lf 7449600047)) (node (lf 6107586579) (lf 8486511196778003169364) (lf 6107586579) (lf 6107586579)) (node (lf 3260687) (lf 6272586620770541846548) (lf 3260687) (lf 3260687))) (node (node (lf 10671546515) (lf 85765799706652) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 981901273039798324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 1103473178103300116) (lf 16711950553) (lf 16711950553)) (node (lf 3342673) (lf 7305658338692754096160) (lf 3342673) (lf 3342673))) (node (node (lf 990878240020267148) (lf 9150548916650155622428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 9150539923744552026166) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 134703329247300) (lf 125909316706469) (lf 125909316706469)) (node (lf 85765396856839) (lf 909834889216999492) (lf 85765396856839) (lf 85765396856839)))) (node (node (node (lf 9740061023700435124228) (lf 900819990092513334) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 1026940568519524392) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 8486403099391829803072) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130775) (lf 118756383326216) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473609) (lf 1117009264881107028) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605737) (lf 1008906378532012084) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531270608053633044) (lf 9150666042126304673878) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178785) (lf 7305658332095684329492) (lf 3178785) (lf 3178785))) (node (node (lf 12416376969) (lf 7822239228152575868956) (lf 12416376969) (lf 12416376969)) (node (lf 532525) (lf 1035947767908483124) (lf 532525) (lf 532525)) (node (lf 14832853197) (lf 1103489670912180246) (lf 14832853197) (lf 14832853197)) (node (lf 3440993) (lf 93469494558756) (lf 3440993) (lf 3440993))) (node (node (lf 1302679) (lf 1035922479140667432) (lf 1302679) (lf 1302679)) (node (lf 125907840311429) (lf 954868679756480570) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846534) (lf 1103500669518282826) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3489988615) (lf 118760007204926) (lf 3489988615) (lf 3489988615))))) (node (node (node (node (lf 1597573) (lf 94567328596012) (lf 1597573) (lf 1597573)) (node (lf 15100813469) (lf 105557411708968) (lf 15100813469) (lf 15100813469)) (node (lf 127007486189767) (lf 981896874993221690) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194287) (lf 7305604282303086018568) (lf 16175194287) (lf 16175194287))) (node (node (lf 80999653353768227677749252) (lf 109955995090955) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95668988559498) (lf 981879282806980652) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 9150593972437638709312) (lf 7449731143) (lf 7449731143)) (node (lf 2023615) (lf 6272613637970259607564) (lf 2023615) (lf 2023615))) (node (node (lf 10403111059) (lf 136348770959466) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 963875879145439284) (lf 3691421747) (lf 3691421747)) (node (lf 14564384919) (lf 1103478674856214536) (lf 14564384919) (lf 14564384919)) (node (lf 3391797) (lf 891795194960723990) (lf 3391797) (lf 3391797))) (node (node (lf 50029725442067) (lf 7379562406379015110684) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389089) (lf 954863182198292534) (lf 106115691389089) (lf 106115691389089)) (node (lf 1794207) (lf 1103490771094913056) (lf 1794207) (lf 1794207)) (node (lf 3441009) (lf 7969885243834116915238) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630585349) (lf 109955995041803) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 1008911876090232872) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 1026938369496236090) (lf 48933703852101) (lf 48933703852101)) (node (lf 974899) (lf 7969741112153366380552) (lf 974899) (lf 974899))) (node (node (lf 7527046286980976582794) (lf 7114014731) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119165653132) (lf 1026915279751823404) (lf 95119165653132) (lf 95119165653132)) (node (lf 101553310987325458780586000) (lf 7896161338824648720460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260681) (lf 101164465651724) (lf 3260681) (lf 3260681))) (node (node (lf 14295474325) (lf 7084324429206577840156) (lf 14295474325) (lf 14295474325)) (node (lf 11437512780695877238806) (lf 1080973869248479284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509781) (lf 134702523580428) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260743) (lf 855785094605422618) (lf 3260743) (lf 3260743))) (node (node (lf 18143888187405) (lf 8265060165114212745244) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 9150485880549023481910) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 1103489671985922086) (lf 6913024035) (lf 6913024035)) (node (lf 3187075) (lf 972878686393663536) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 126450682724363) (lf 13221798021) (lf 13221798021)) (node (lf 125355399856260) (lf 1117004865827602472) (lf 125355399856260) (lf 125355399856260)) (node (lf 118760746287240) (lf 1080989262411497530) (lf 118760746287240) (lf 118760746287240)) (node (lf 2040053) (lf 882780299124572168) (lf 2040053) (lf 2040053))) (node (node (lf 1433735) (lf 1008918475777507404) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 8412679162496524402732) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1080980466318524500) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 7305604288900155785236) (lf 3195157) (lf 3195157))) (node (node (lf 14429708439) (lf 954848888547082268) (lf 14429708439) (lf 14429708439)) (node (lf 12953526455) (lf 116555346772020) (lf 12953526455) (lf 12953526455)) (node (lf 190221619183690) (lf 1103486372243030036) (lf 190221619183690) (lf 190221619183690)) (node (lf 3490133) (lf 12349341728) (lf 3490133) (lf 3490133))) (node (node (lf 2214846487) (lf 1008892085552283676) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 9150548930943806783542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134155788124324) (lf 134704671424600) (lf 134155788124324) (lf 134155788124324)) (node (lf 819740903416971292) (lf 972886383511928902) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 9740205152083120300038) (lf 954863185621057590) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1035927981061849222) (lf 123152416636968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495239061920104460) (lf 8265060184905422045248) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023607) (lf 828743704692031500) (lf 2023607) (lf 2023607))) (node (node (lf 5436219409) (lf 1008923973604081750) (lf 5436219409) (lf 5436219409)) (node (lf 62125695639569) (lf 1116992771199516724) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510599237781) (lf 8855464095949909688410) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326241) (lf 96766955749396) (lf 3326241) (lf 3326241))) (node (node (lf 12416458901) (lf 8412535038512355262492) (lf 12416458901) (lf 12416458901)) (node (lf 368669) (lf 1026943867054456884) (lf 368669) (lf 368669)) (node (lf 15101304989) (lf 16442900502) (lf 15101304989) (lf 15101304989)) (node (lf 3375461) (lf 12349374500) (lf 3375461) (lf 3375461))) (node (node (lf 53328528777233) (lf 3892740136) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412634141899923931268) (lf 1026926274868150330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 16443441240) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9060171816) (lf 972885277557784644) (lf 9060171816) (lf 9060171816)))))) (node (node (node (node (node (lf 155653) (lf 117656804573224) (lf 13288210502) (lf 155653)) (node (lf 10625756967207516225564) (lf 117653515960360) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 47833655337027) (lf 918844280247222330) (lf 47833655337027) (lf 47833655337027)) (node (lf 1630361895557480490) (lf 7305541231908302716936) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1138699) (lf 1008906381149601846) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 1117018059967332392) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 8412670166292385923136) (lf 121509793800333) (lf 121509793800333)) (node (lf 206716307161176) (lf 5682272791614206427148) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456905) (lf 1117012563684425818) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 117653516009524) (lf 132503030849709) (lf 132503030849709)) (node (lf 9002984002601856041108) (lf 9150666047623862812768) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3309863) (lf 118757188632596) (lf 3309863) (lf 3309863))) (node (node (lf 12416458889) (lf 900805692213379100) (lf 12416458889) (lf 12416458889)) (node (lf 106115691372703) (lf 125351439925300) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101288663) (lf 1103489671180615706) (lf 15101288663) (lf 15101288663)) (node (lf 3424615) (lf 118758262374436) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204363) (lf 100064618266676) (lf 1204363) (lf 1204363)) (node (lf 15101075617) (lf 119852807700520) (lf 15101075617) (lf 15101075617)) (node (lf 8486430125394151096454) (lf 1080976068271767610) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856716849) (lf 7305631303900850290696) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95117487743109) (lf 116553870163979) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 1080958476085526572) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 7896161336625625464904) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 7969714092754625363980) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 864776894657396764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 105560230330420) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 134699301863432) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522871) (lf 130851950936086) (lf 3522871) (lf 3522871))) (node (node (lf 711654513434574986) (lf 8412580074508629049372) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115624272032) (lf 1035927976698921014) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332287299617) (lf 1103475378200330276) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391859) (lf 130853024677926) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630683653) (lf 117656804573236) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 918844280247222312) (lf 1351717) (lf 1351717)) (node (lf 12101460469257547055112) (lf 1008926169741606970) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2023669) (lf 7305703361494888349704) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 900825487650652224) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 7822284272944942678060) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 8855464088253328293964) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 108861046964236) (lf 3244301) (lf 3244301))) (node (node (lf 47832446984211) (lf 8043555121041219354652) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107859607) (lf 1008918473160097844) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043081) (lf 1103500665357533196) (lf 136903762043081) (lf 136903762043081)) (node (lf 3375437) (lf 108861986488346) (lf 3375437) (lf 3375437))) (node (node (lf 121506572230797) (lf 8265096193911231774748) (lf 121506572230797) (lf 121506572230797)) (node (lf 8338874188302428700867) (lf 8412634131997808754742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 1103500667370799146) (lf 15504007331) (lf 15504007331)) (node (lf 112159246352395) (lf 108863462883376) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 319495) (lf 136348502523956) (lf 319495) (lf 319495)) (node (lf 30239724199971) (lf 116555346772008) (lf 30239724199971) (lf 30239724199971)) (node (lf 8043708269824413548682) (lf 136347495776314) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147479) (lf 7969885227341442498568) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842271574581133446) (lf 963886877550231636) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 100059450884148) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 8486511197877514797142) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 6272613642368306118676) (lf 3227927) (lf 3227927))) (node (node (lf 10805764245) (lf 1035913683047710748) (lf 10805764245) (lf 10805764245)) (node (lf 3959775259) (lf 1026938369496236084) (lf 3959775259) (lf 3959775259)) (node (lf 14832853203) (lf 1103500665894404116) (lf 14832853203) (lf 14832853203)) (node (lf 3359067) (lf 118757993938976) (lf 3359067) (lf 3359067))) (node (node (lf 10805829787) (lf 94561892663336) (lf 10805829787) (lf 10805829787)) (node (lf 117111747322053) (lf 9150593966940080570422) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400238163494748198) (lf 134703328395332) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 900805696709787676) (lf 1507408) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 548875) (lf 126453166161960) (lf 118760812511306) (lf 548875)) (node (lf 106113677910173) (lf 126450682724392) (lf 106113677910173) (lf 106113677910173)) (node (lf 98530627489893313900199942) (lf 1008916274136809530) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929839) (lf 5903624711100845686792) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 614411) (lf 1080963975456096310) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 819749693805723692) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 9150548936441364922432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905708437720) (lf 828747003226963980) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1543675923) (lf 1117015861950873696) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 126450682773556) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 1103463281693196296) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244331) (lf 7305658333195195957270) (lf 3244331) (lf 3244331))) (node (node (lf 828750302433935496) (lf 981870486714007580) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819292335) (lf 1117019159478976564) (lf 12819292335) (lf 12819292335)) (node (lf 1843415) (lf 16442933274) (lf 1843415) (lf 1843415)) (node (lf 3391851) (lf 7969786164642314584102) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597587) (lf 3892740107) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 7114014760) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1008922871206674490) (lf 1646665) (lf 1646665)) (node (lf 1974510) (lf 7305649318299359805448) (lf 1974510) (lf 1974510))) (node (node (lf 95118293049477) (lf 117657073008698) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 864785690750566444) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 9150539933640156676168) (lf 62128917192783) (lf 62128917192783)) (node (lf 3326211) (lf 91268860657676) (lf 3326211) (lf 3326211))) (node (node (lf 46732801122309) (lf 963856087935942684) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499191) (lf 954873077803057204) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1103463281961631756) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195205) (lf 7010483408616565243930) (lf 3195205) (lf 3195205))) (node (node (lf 981871590588432522) (lf 9150449837458353291292) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4765294659) (lf 7896071254737473241142) (lf 4765294659) (lf 4765294659)) (node (lf 15101305049) (lf 1103490771363348516) (lf 15101305049) (lf 15101305049)) (node (lf 3375481) (lf 12349423658) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074084997) (lf 119856096297012) (lf 11074084997) (lf 11074084997)) (node (lf 55528894308389) (lf 963882476215304232) (lf 55528894308389) (lf 55528894308389)) (node (lf 119310502125705) (lf 1117012562409111610) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023651) (lf 891813890416492552) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 1008911878707740736) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 9150449846254446313516) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 9150548947436481200212) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 82473304375316) (lf 3162383) (lf 3162383))) (node (node (lf 10256777044238822162438) (lf 8855211860285916020764) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 1080976068271767604) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 1103466581033435156) (lf 14564368585) (lf 14564368585)) (node (lf 3178833) (lf 6493992592248802672672) (lf 3178833) (lf 3178833))) (node (node (lf 720662262378037388) (lf 9150539909450900865052) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021443) (lf 7896161326730020814902) (lf 55531042021443) (lf 55531042021443)) (node (lf 195719848542244) (lf 1103500667773452336) (lf 195719848542244) (lf 195719848542244)) (node (lf 131950455947275) (lf 972881985465417790) (lf 131950455947275) (lf 131950455947275)))) (node (node (node (lf 1368199) (lf 100059450884107) (lf 1368199) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 117654858416168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 7896107289032050409536) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986667575) (lf 111059801817096) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 1008922873824018516) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622121) (lf 954863182198259764) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 8855464093750886432854) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162395) (lf 720657309608706068) (lf 3162395) (lf 3162395))) (node (node (lf 10805764233) (lf 819740897981153308) (lf 10805764233) (lf 10805764233)) (node (lf 483373) (lf 1117010363385823284) (lf 483373) (lf 483373)) (node (lf 990912328639266970) (lf 1103472078725873686) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3318163) (lf 747687703466000420) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 963864884028997672) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 9150666024534118629430) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 1103500669249847366) (lf 135805726941351) (lf 135805726941351)) (node (lf 1008892087498440732) (lf 108864402407486) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 1138821) (lf 136348770959400) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 100059450884136) (lf 123708011454623) (lf 123708011454623)) (node (lf 118210990497987) (lf 1117002666804314170) (lf 118210990497987) (lf 118210990497987)) (node (lf 132507192058063) (lf 7305586267904576503816) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1663115) (lf 105557411708939) (lf 1663115) (lf 1663115)) (node (lf 783720904639398026) (lf 918828887084269612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 8486511185782886891584) (lf 5436465223) (lf 5436465223)) (node (lf 2007261) (lf 7969687071156861091852) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 1080990363466727526) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 900825483422728244) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511405016791359471638) (lf 1103472077786349576) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211569) (lf 972878684648833046) (lf 3211569) (lf 3211569))) (node (node (lf 972878685320429704) (lf 85769020981276) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 35738356162593) (lf 864791188308705334) (lf 35738356162593) (lf 35738356162593)) (node (lf 1794263) (lf 134702523744288) (lf 1794263) (lf 1794263)) (node (lf 3285391) (lf 12349390886) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 105557411659787) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 918839882200645672) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 1117009263874179130) (lf 48933703852103) (lf 48933703852103)) (node (lf 1974448) (lf 7010510420318724866056) (lf 1974448) (lf 1974448))) (node (node (lf 6346382602072256233604) (lf 123154631229498) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 963864884029112364) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192777) (lf 9150593976835685220424) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178761) (lf 96766418878476) (lf 3178761) (lf 3178761))) (node (node (lf 14295408787) (lf 774704901304713244) (lf 14295408787) (lf 14295408787)) (node (lf 11437260579116744491030) (lf 1026930672914726964) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426865737) (lf 1103472078054785036) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162439) (lf 87971265249306) (lf 3162439) (lf 3162439))) (node (node (lf 2214830107) (lf 8486403079600620503068) (lf 2214830107) (lf 2214830107)) (node (lf 13624713411) (lf 7822320307239519846454) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 16443015204) (lf 6913040483) (lf 6913040483)) (node (lf 3473785) (lf 111062083518506) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221601413) (lf 125351036878859) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 1035940071326973992) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514207752328) (lf 1080987063388209210) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859763) (lf 7305766411889671651336) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 1116998270033264704) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 8855392013067104190508) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 8855446078252865290324) (lf 14430150867) (lf 14430150867)) (node (lf 3293455) (lf 6493947549655459119124) (lf 3293455) (lf 3293455))) (node (node (lf 12282159251) (lf 864776894657495068) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 1008922871206674484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885001) (lf 1103475377126588436) (lf 16711885001) (lf 16711885001)) (node (lf 3375445) (lf 91270202834976) (lf 3375445) (lf 3375445))) (node (node (lf 990879889489035404) (lf 981870487788011548) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 8265105215404137693238) (lf 55531042086981) (lf 55531042086981)) (node (lf 134155788370116) (lf 134703463465030) (lf 134155788370116) (lf 134155788370116)) (node (lf 85770967089180) (lf 107764488208452) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 9740205138888510980100) (lf 900819990360948790) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 119853881704488) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 9150485886046581620800) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 130851011411976) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957257) (lf 1117009265149542484) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672361) (lf 1026920777309929524) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531272257522401300) (lf 8486511200076538052698) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211553) (lf 91269397528596) (lf 3211553) (lf 3211553))) (node (node (lf 14563860617) (lf 7896026204447548293148) (lf 14563860617) (lf 14563860617)) (node (lf 532509) (lf 119853881704500) (lf 532509) (lf 532509)) (node (lf 14832853149) (lf 1103490770423824406) (lf 14832853149) (lf 14832853149)) (node (lf 3473761) (lf 828759099465662500) (lf 3473761) (lf 3473761))) (node (node (lf 1564831) (lf 1080958476085461032) (lf 1564831) (lf 1564831)) (node (lf 125908377182341) (lf 963875879145439290) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 16443326538) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 9060122664) (lf 891820483728162884) (lf 9060122664) (lf 9060122664))))) (node (node (node (node (lf 1138823) (lf 981879285827190828) (lf 1138823) (lf 1138823)) (node (lf 106113677893777) (lf 109955995090984) (lf 106113677893777) (lf 106113677893777)) (node (lf 127008023060679) (lf 1008918473160097850) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911055) (lf 84671522357256) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000833945388945089052676) (lf 109960491499578) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1008900880973856812) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1026926275271098432) (lf 13893198023) (lf 13893198023)) (node (lf 1958079) (lf 828750301761896460) (lf 1958079) (lf 1958079))) (node (node (lf 12013723795) (lf 1117024658043895920) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 981890277923356724) (lf 3959873587) (lf 3959873587)) (node (lf 14430134471) (lf 134702523547656) (lf 14430134471) (lf 14430134471)) (node (lf 3473717) (lf 108861718052886) (lf 3473717) (lf 3473717))) (node (node (lf 85231410240267290920763402) (lf 7527136358968959959068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691323553) (lf 963870381587251254) (lf 106115691323553) (lf 106115691323553)) (node (lf 1761487) (lf 1103492970118201376) (lf 1761487) (lf 1761487)) (node (lf 3457393) (lf 108862791794726) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409392645) (lf 112159514787892) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 1026926274868150312) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 1035945568885194810) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 91268592222216) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 9329000506) (lf 253969) (lf 253969)) (node (lf 96768634421388) (lf 1035922479140782124) (lf 96768634421388) (lf 96768634421388)) (node (lf 101553901283135817486237712) (lf 9150539935839179931724) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293449) (lf 972878683977744396) (lf 3293449) (lf 3293449))) (node (node (lf 14295408773) (lf 7379472334386467536924) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503480342) (lf 1117002666804314164) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441764553) (lf 1103489670241091596) (lf 119311441764553) (lf 119311441764553)) (node (lf 3342663) (lf 972878684917268506) (lf 3342663) (lf 3342663))) (node (node (lf 2214830101) (lf 8486421093999130017820) (lf 2214830101) (lf 2214830101)) (node (lf 14161600707) (lf 7822338321638029361206) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 134701315129382) (lf 15504023779) (lf 15504023779)) (node (lf 3219847) (lf 12349472816) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 126453166161972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 963886874261880872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1117018059967332410) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 7969876220142187741192) (lf 2007269) (lf 2007269))) (node (node (lf 1695879) (lf 1035940073541779532) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 9150548925446248644652) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 9150666041026793046100) (lf 14698602707) (lf 14698602707)) (node (lf 3227925) (lf 693635711844433940) (lf 3227925) (lf 3227925))) (node (node (lf 14429905047) (lf 963856087936040988) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184567) (lf 1080980466318344244) (lf 136902151184567) (lf 136902151184567)) (node (lf 190221619183642) (lf 1103489670777962516) (lf 190221619183642) (lf 190221619183642)) (node (lf 3359063) (lf 104464342564896) (lf 3359063) (lf 3359063))) (node (node (lf 4228128799) (lf 8855446047466539712540) (lf 4228128799) (lf 4228128799)) (node (lf 125907571876035) (lf 8412724203990356328502) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 2007224) (lf 1892455) (lf 1892455)) (node (lf 85770967138332) (lf 13289062470) (lf 85770967138332) (lf 85770967138332)))) (node (node (node (lf 9731907717) (lf 954863185889493046) (lf 9731907717) (lf 9731907717)) (node (lf 1035927981531652230) (lf 1080987063388209192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495237412451287052) (lf 8412634137495366893632) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577781975) (lf 7010429357724455305228) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 1080981567373705302) (lf 9731940489) (lf 9731940489)) (node (lf 91880723694654925561987088) (lf 105557411708980) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307415701) (lf 9150612004428334268512) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162407) (lf 12349243412) (lf 3162407) (lf 3162407))) (node (node (lf 14563942549) (lf 8486322014807327686684) (lf 14563942549) (lf 14563942549)) (node (lf 1564735) (lf 1035951066443415604) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1103469879971020826) (lf 14832804045) (lf 14832804045)) (node (lf 3391845) (lf 7305766427282834440228) (lf 3391845) (lf 3391845))) (node (node (lf 53330676293661) (lf 105557411659816) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 1035933474257109050) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076801099) (lf 16443621486) (lf 61030076801099) (lf 61030076801099)) (node (lf 105562176487464) (lf 13153992772) (lf 105562176487464) (lf 105562176487464)))))) (node (node (node (node (node (lf 286725) (lf 123154362794024) (lf 118760544075846) (lf 286725)) (node (lf 10625756967207516225552) (lf 119852807651368) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 47834058006599) (lf 954873077803057210) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 630578719991365640) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 1008906381418037302) (lf 106507) (lf 106507)) (node (lf 1333091880732508196) (lf 126450951569448) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120960038027460) (lf 9150539929242110165056) (lf 120960038027460) (lf 120960038027460)) (node (lf 25233924214) (lf 82472767504396) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879587985) (lf 1026943869403299936) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607919) (lf 119852807700532) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002017000365523092) (lf 1080989262411546724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3408169) (lf 5903651740395191353366) (lf 3408169) (lf 3408169))) (node (node (lf 14563942537) (lf 918820090991296540) (lf 14563942537) (lf 14563942537)) (node (lf 12953575607) (lf 1080989262411497524) (lf 12953575607) (lf 12953575607)) (node (lf 15101288655) (lf 1103490770692259866) (lf 15101288655) (lf 15101288655)) (node (lf 3457383) (lf 130852890460196) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335435) (lf 100059182432267) (lf 1335435) (lf 1335435)) (node (lf 123708011454609) (lf 123151745237032) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486466154191170060422) (lf 1117004865827602490) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 202317723713616) (lf 720650712538939400) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 95118293082253) (lf 116557561364538) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288703013) (lf 1116987273641361452) (lf 3288703013) (lf 3288703013)) (node (lf 1958095) (lf 8265096218100487585864) (lf 1958095) (lf 1958095)) (node (lf 3260675) (lf 87970325725196) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 900805692213231644) (lf 1220629) (lf 1220629)) (node (lf 100067571941522) (lf 1080969471201902644) (lf 100067571941522) (lf 100067571941522)) (node (lf 48934106603593) (lf 1103500665089097736) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309887) (lf 6125039693076896153626) (lf 3309887) (lf 3309887))) (node (node (lf 8043492070650799079562) (lf 8486367050803601473564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115624206496) (lf 100062672142390) (lf 106115624206496) (lf 106115624206496)) (node (lf 193520556769360) (lf 134702523777060) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424627) (lf 96768432144426) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630814725) (lf 117653515960331) (lf 4630814725) (lf 4630814725)) (node (lf 55528088969251) (lf 954873077803057192) (lf 55528088969251) (lf 55528088969251)) (node (lf 12101460473106039078920) (lf 1026940568519524410) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2007267) (lf 7969786148149640167432) (lf 2007267) (lf 2007267))) (node (node (lf 81605370723245044590002182) (lf 954868683447631936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 7896071249239915102252) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 9395896332) (lf 3260685) (lf 3260685))) (node (node (lf 47832447049751) (lf 8264916049926136627228) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 1026932871938015284) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 16442818572) (lf 14564384969) (lf 14564384969)) (node (lf 3391821) (lf 7969903251635556663322) (lf 3391821) (lf 3391821))) (node (node (lf 88521223348365) (lf 8412670146501176623132) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 8486421108292781178934) (lf 1613893) (lf 1613893)) (node (lf 1035953273856082082) (lf 16443064362) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 117656804573195) (lf 111062486171696) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 581639) (lf 136347495333899) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 1117009263874179112) (lf 56628540137507) (lf 56628540137507)) (node (lf 927853687049044106) (lf 1117024657037197370) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147447) (lf 108860778528776) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 963886874261880843) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 864791188308672564) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 8855446079352376918102) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3277079) (lf 828750302298767380) (lf 3277079) (lf 3277079))) (node (node (lf 10134659209) (lf 85769020932124) (lf 10134659209) (lf 10134659209)) (node (lf 34638576050203) (lf 1035945568885194804) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853195) (lf 16442884116) (lf 14832853195) (lf 14832853195)) (node (lf 3391835) (lf 130852622024736) (lf 3391835) (lf 3391835))) (node (node (lf 12819112095) (lf 864785690750451752) (lf 12819112095) (lf 12819112095)) (node (lf 125907840344261) (lf 1026920777712959542) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563297027211302) (lf 1103500669115629636) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 918820095219302428) (lf 14497022040) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 548883) (lf 9329000488) (lf 14496235600) (lf 548883)) (node (lf 123705863954589) (lf 7113965608) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 1026930672914726970) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503521126143666798638) (lf 7305577260705321746440) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1155211) (lf 1116992772206690358) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 94561892728876) (lf 58827831877675) (lf 58827831877675)) (node (lf 120960037978252) (lf 8265123235300205346880) (lf 120960037978252) (lf 120960037978252)) (node (lf 136905708437688) (lf 7010456379322219577356) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1812111379) (lf 1117015862219309152) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 7114014772) (lf 132504104607889) (lf 132504104607889)) (node (lf 47834326425623) (lf 1103464381204840456) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309867) (lf 91269531746326) (lf 3309867) (lf 3309867))) (node (node (lf 972865490509791368) (lf 1008892084880883740) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819292319) (lf 131948912394292) (lf 12819292319) (lf 12819292319)) (node (lf 1843407) (lf 1103472079396962336) (lf 1843407) (lf 1843407)) (node (lf 3441003) (lf 96768163708966) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597603) (lf 9328607284) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 131948912001064) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 1035944469373550650) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175186096) (lf 7969732104954111623176) (lf 16175186096) (lf 16175186096))) (node (node (lf 112710479093893) (lf 119852807700491) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 900814488306401324) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 8265105225299742343240) (lf 53331750395977) (lf 53331750395977)) (node (lf 3482023) (lf 7453250294686092181516) (lf 3482023) (lf 3482023))) (node (node (lf 10182836931262867980292) (lf 1008892084880736284) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307680279) (lf 963880277192015924) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426882121) (lf 1103464381473275916) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227973) (lf 7305631313796454940698) (lf 3227973) (lf 3227973))) (node (node (lf 1286173) (lf 7527172387765978988572) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 8412580088802280210486) (lf 5033730115) (lf 5033730115)) (node (lf 15101304993) (lf 1103492970386636836) (lf 15101304993) (lf 15101304993)) (node (lf 3408249) (lf 891806190077001770) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221568645) (lf 123154362794036) (lf 13221568645) (lf 13221568645)) (node (lf 55528088969221) (lf 981896874993221672) (lf 55528088969221) (lf 55528088969221)) (node (lf 119310502109321) (lf 1026943867054456890) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023635) (lf 101164197216264) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 1008911878976176192) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 918828889097732140) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 9150566961834990714964) (lf 5839151171) (lf 5839151171)) (node (lf 3211535) (lf 6051225691885624573972) (lf 3211535) (lf 3211535))) (node (node (lf 10256777044239291965446) (lf 9150359765465805717532) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7010591510958326464662) (lf 1117004865827602484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 1103469879568367636) (lf 16711885013) (lf 16711885013)) (node (lf 3211601) (lf 90170691190816) (lf 3211601) (lf 3211601))) (node (node (lf 990879889489084564) (lf 8265105201110486532124) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412161093) (lf 8265096208204882935862) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 16443113520) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 85770966990876) (lf 12752191550) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 1630343) (lf 100064886734902) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 1117010363385823272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 2040055) (lf 972852292208951304) (lf 2040055) (lf 2040055))) (node (node (lf 5435957261) (lf 1008922874092453972) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688745) (lf 963870381587218484) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531272257522516036) (lf 9150621006130030886998) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195163) (lf 7969714097152671875092) (lf 3195163) (lf 3195163))) (node (node (lf 12416458903) (lf 7379517370382741323804) (lf 12416458903) (lf 12416458903)) (node (lf 483357) (lf 1008926169741606964) (lf 483357) (lf 483357)) (node (lf 15101305051) (lf 1103473178237517846) (lf 15101305051) (lf 15101305051)) (node (lf 3375457) (lf 7969741127546529169444) (lf 3375457) (lf 3375457))) (node (node (lf 1302683) (lf 1008900880973791272) (lf 1302683) (lf 1302683)) (node (lf 125908377247941) (lf 900825483422728250) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 16443293766) (lf 131407143297191) (lf 131407143297191)) (node (lf 1116978478555529244) (lf 111063425695806) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 1204357) (lf 94567060111404) (lf 1204357) (lf 1204357)) (node (lf 10805813393) (lf 864791188308672552) (lf 10805813393) (lf 10805813393)) (node (lf 127007083520195) (lf 954875276826345530) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192058031) (lf 82472499068936) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 105562444922938) (lf 1155085) (lf 1155085)) (node (lf 95669055742090) (lf 954857684640104492) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449747535) (lf 1008911876761583680) (lf 7449747535) (lf 7449747535)) (node (lf 1999068) (lf 84671790792716) (lf 1999068) (lf 1999068))) (node (node (lf 12013707411) (lf 1080990363735162982) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564880016) (lf 918839882200645684) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14564384979) (lf 1103473177297993736) (lf 14564384979) (lf 14564384979)) (node (lf 3244337) (lf 12349259798) (lf 3244337) (lf 3244337))) (node (node (lf 972878685320413320) (lf 1080949679992553500) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4362477601) (lf 900819985864540214) (lf 4362477601) (lf 4362477601)) (node (lf 14698602655) (lf 1103486373048336416) (lf 14698602655) (lf 14698602655)) (node (lf 3342703) (lf 104464745218086) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409359877) (lf 105562444922932) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 954868679756480552) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 981902372551442490) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 7305658325498614562824) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 125351036928011) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768634470564) (lf 981879282807029804) (lf 96768634470564) (lf 96768634470564)) (node (lf 53331750363153) (lf 9150611991234194735176) (lf 53331750363153) (lf 53331750363153)) (node (lf 3211529) (lf 882806691430170636) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 6715389547731715719196) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 1035937872303685684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 1103473177566429196) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211591) (lf 91269800181786) (lf 3211591) (lf 3211591))) (node (node (lf 15944730714125) (lf 8855337961075482624028) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 7896107283534492270646) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 1103512761596231716) (lf 7181475939) (lf 7181475939)) (node (lf 3506553) (lf 11409162282) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074183301) (lf 125353654517812) (lf 11074183301) (lf 11074183301)) (node (lf 94569074278532) (lf 112157300195368) (lf 94569074278532) (lf 94569074278532)) (node (lf 972888033719779464) (lf 1117015860944044090) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1728691) (lf 104462731952136) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 1117002667811340360) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 9150539918246993887276) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 9150593983432754987092) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 828747003763834900) (lf 3326223) (lf 3326223))) (node (node (lf 14429642899) (lf 900805692213329948) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 1026937269984591924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9150593986187843240136) (lf 1103478675661520916) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3391829) (lf 96767761055776) (lf 3391829) (lf 3391829))) (node (node (lf 1302559) (lf 8412724189696705167388) (lf 1302559) (lf 1302559)) (node (lf 55530505150469) (lf 8412679167994082541622) (lf 55530505150469) (lf 55530505150469)) (node (lf 134155788370084) (lf 134703731900490) (lf 134155788370084) (lf 134155788370084)) (node (lf 85765396856843) (lf 13154844740) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 79791760605864921497911300) (lf 918834388602028086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 1117012562409111592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 7822338327135587500096) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023655) (lf 6124985642184786214924) (lf 2023655) (lf 2023655))) (node (node (lf 3288604689) (lf 981902375571374166) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 1035927976698888244) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 1008926170412744794) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244321) (lf 8781397857995132813332) (lf 3244321) (lf 3244321))) (node (node (lf 14564139159) (lf 8043600157037493141532) (lf 14564139159) (lf 14564139159)) (node (lf 434221) (lf 1080983764853276724) (lf 434221) (lf 434221)) (node (lf 15101305045) (lf 134700241387542) (lf 15101305045) (lf 15101305045)) (node (lf 3490145) (lf 7969786163542802956324) (lf 3490145) (lf 3490145))) (node (node (lf 1318945) (lf 1116987273641295912) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 981890277923356730) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108012517094375590) (lf 134704670638160) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3489988619) (lf 7969885260326791331908) (lf 3489988619) (lf 3489988619))))) (node (node (node (node (lf 1204359) (lf 1026915282100977708) (lf 1204359) (lf 1204359)) (node (lf 123705863938193) (lf 112155286781992) (lf 123705863938193) (lf 123705863938193)) (node (lf 127008023044291) (lf 1026932871938015290) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911023) (lf 6051252706886319079432) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 112159246352442) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1026915279751774252) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695947) (lf 1080969471202246720) (lf 1695947) (lf 1695947)) (node (lf 16510730430) (lf 7010483400919983849484) (lf 16510730430) (lf 16510730430))) (node (node (lf 14161207443) (lf 774704900767809564) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 1008911876090232884) (lf 3691405347) (lf 3691405347)) (node (lf 14430036119) (lf 1103486371437723656) (lf 14430036119) (lf 14430036119)) (node (lf 3506485) (lf 111060741341206) (lf 3506485) (lf 3506485))) (node (node (lf 85232590831888008332066826) (lf 7822284264148849655836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 981884780365168694) (lf 106115288670369) (lf 106115288670369)) (node (lf 1761439) (lf 134700912476192) (lf 1761439) (lf 1761439)) (node (lf 3482023) (lf 11140726822) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 116557292929076) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 1035933474257109032) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 117654858416186) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 8781397851398063046664) (lf 811059) (lf 811059))) (node (node (lf 385041) (lf 136348502523962) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 94565114003500) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298487312) (lf 8412679180088710447180) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326217) (lf 12349177868) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670533) (lf 7527046286976412385308) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 954875276826345524) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043093) (lf 1103490769752735756) (lf 136903762043093) (lf 136903762043093)) (node (lf 3457353) (lf 12349292570) (lf 3457353) (lf 3457353))) (node (node (lf 2214830093) (lf 918820093004709916) (lf 2214830093) (lf 2214830093)) (node (lf 15235342531) (lf 7896125297933001785398) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 1103500667102363686) (lf 15369789635) (lf 15369789635)) (node (lf 3416479) (lf 104465416306736) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 9060565044) (lf 1105927) (lf 1105927)) (node (lf 125355869642884) (lf 981901273039798312) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 126450951569466) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007253) (lf 107761266884616) (lf 2007253) (lf 2007253))) (node (node (lf 1433759) (lf 1080976069815566412) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 8412724198492798189612) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 8412697199984778100822) (lf 14430134467) (lf 14430134467)) (node (lf 3277077) (lf 7969687075554907602964) (lf 3277077) (lf 3277077))) (node (node (lf 100615985488019) (lf 981870486713958428) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622839) (lf 1117009263874179124) (lf 16711622839) (lf 16711622839)) (node (lf 190221619118106) (lf 1103490770289606676) (lf 190221619118106) (lf 190221619118106)) (node (lf 3424599) (lf 108862389141536) (lf 3424599) (lf 3424599))) (node (node (lf 2080595991) (lf 9150593952646429409308) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 8486511180285328752694) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808365639) (lf 1103500668712976446) (lf 61029808365639) (lf 61029808365639)) (node (lf 85765799510027) (lf 111063023091786) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 13490004101) (lf 963870384875814966) (lf 13490004101) (lf 13490004101)) (node (lf 26940786663461) (lf 1117015860944044072) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920055308) (lf 8855355995265201438784) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16577781943) (lf 7305577262904345001996) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 1117010364392734806) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 109955995090996) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510330671253) (lf 8855473106447699329120) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211559) (lf 104463537258516) (lf 3211559) (lf 3211559))) (node (node (lf 12416360585) (lf 819740901202378780) (lf 12416360585) (lf 12416360585)) (node (lf 35738356244535) (lf 123152416636980) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832803997) (lf 1103472078994309146) (lf 14832803997) (lf 14832803997)) (node (lf 3457381) (lf 891802891542118436) (lf 3457381) (lf 3457381))) (node (node (lf 53330676293649) (lf 109955995041832) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172895966150788) (lf 105560230330426) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 5460866824533992112136) (lf 61030076604459) (lf 61030076604459)) (node (lf 109960223064104) (lf 118760409858116) (lf 109960223064104) (lf 109960223064104)))))) (node (node (node (node (node (lf 548869) (lf 125353386082344) (lf 130855172161606) (lf 548869)) (node (lf 10625756967207516209168) (lf 123151745187880) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 56630687899719) (lf 963880277192015930) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929895) (lf 76974940848136) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 221195) (lf 1026920779927552054) (lf 221195) (lf 221195)) (node (lf 1333088032240467976) (lf 136347495776296) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 112713499443340) (lf 8265105220901695832128) (lf 112713499443340) (lf 112713499443340)) (node (lf 206716307161176) (lf 6125012663782550487052) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 792721505079361672) (lf 1035951068658057312) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751766673) (lf 123151745237044) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834291348) (lf 1117024657037197418) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3457321) (lf 84672461881366) (lf 3457321) (lf 3457321))) (node (node (lf 14564139169) (lf 954848888547131420) (lf 14564139169) (lf 14564139169)) (node (lf 12953575599) (lf 1117018059967332404) (lf 12953575599) (lf 12953575599)) (node (lf 1843419) (lf 134700509823002) (lf 1843419) (lf 1843419)) (node (lf 3539303) (lf 828759099599880230) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1597579) (lf 100064886702132) (lf 1597579) (lf 1597579)) (node (lf 8265006124671624773776) (lf 125351036928040) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8486466157489772093574) (lf 963886874261880890) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 202317723713584) (lf 87970057289736) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 112710479126669) (lf 117656804573242) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 819749694074175532) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 8412670170690432434248) (lf 53331750412361) (lf 53331750412361)) (node (lf 3285391) (lf 90169349013516) (lf 3285391) (lf 3285391))) (node (node (lf 46731190509587) (lf 918820090991149084) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557072917) (lf 1116998268757737524) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882133) (lf 16442785800) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 6272613645666841002010) (lf 3350935) (lf 3350935))) (node (node (lf 981871590655615114) (lf 864776897476165660) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115221553312) (lf 1080963973643714614) (lf 106115221553312) (lf 106115221553312)) (node (lf 193520556769312) (lf 1103486373316771876) (lf 193520556769312) (lf 193520556769312)) (node (lf 3506547) (lf 855785095679164458) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9463472261) (lf 119855827861556) (lf 9463472261) (lf 9463472261)) (node (lf 29140078370853) (lf 1026930672914726952) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 119853881704506) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007251) (lf 96766150443016) (lf 2007251) (lf 2007251))) (node (node (lf 1187979) (lf 963875882433953856) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 8265006130714777223212) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 8412679184486756958292) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 118756651761676) (lf 3293453) (lf 3293453))) (node (node (lf 10256632915856606773254) (lf 8412490002516081475612) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 1035940071326974004) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885015) (lf 1103512759985618956) (lf 16711885015) (lf 16711885015)) (node (lf 3457357) (lf 118757591285786) (lf 3457357) (lf 3457357))) (node (node (lf 121506840682637) (lf 8486457122796149047324) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530236715075) (lf 918834386655871030) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876069) (lf 1103489672657010736) (lf 1876069) (lf 1876069)) (node (lf 123154362793995) (lf 11811815472) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1122439) (lf 136348770959412) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 981902372551442472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982156300426) (lf 7527172407557188288576) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7986798679) (lf 8781541966586139164680) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 963886877818667092) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 900819985864507444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 3293463) (lf 7010483405318030360596) (lf 3293463) (lf 3293463))) (node (node (lf 12416376981) (lf 1080949679992504348) (lf 12416376981) (lf 12416376981)) (node (lf 532539) (lf 117654858416180) (lf 532539) (lf 532539)) (node (lf 14698569883) (lf 1103466581167652886) (lf 14698569883) (lf 14698569883)) (node (lf 3440987) (lf 828753601907441700) (lf 3440987) (lf 3440987))) (node (node (lf 1319071) (lf 918828887084204072) (lf 1319071) (lf 1319071)) (node (lf 125908377215173) (lf 8855464076158700388406) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 16443277380) (lf 131407143526567) (lf 131407143526567)) (node (lf 954848891969896476) (lf 15973417070) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950724382760) (lf 15972810832) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 131948911951912) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821732469624815622) (lf 109958276907066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503521126143398363182) (lf 666607517010395144) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1269899) (lf 1116992772475125814) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 864785690750517292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 8412697187890150195264) (lf 1695823) (lf 1695823)) (node (lf 1121531563521802424) (lf 7305604284502109274124) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812127763) (lf 1117018061242564708) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 131948912001076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104419557713788998) (lf 1103466580228128776) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3326251) (lf 93468555034646) (lf 3326251) (lf 3326251))) (node (node (lf 972878685320429716) (lf 1026906483658801180) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 864796144030826654) (lf 136347495776308) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843359) (lf 1103473178908606496) (lf 1843359) (lf 1843359)) (node (lf 3457387) (lf 891813892429758502) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7158066364012550996100) (lf 105557411659783) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 136347495383080) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 116555346772026) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175186096) (lf 90169080578056) (lf 16175186096) (lf 16175186096))) (node (node (lf 112711552835717) (lf 119856096297018) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 918828887084318764) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 9150548940839411433544) (lf 62127843418185) (lf 62127843418185)) (node (lf 3514795) (lf 93467883945996) (lf 3514795) (lf 3514795))) (node (node (lf 10182981046450943836164) (lf 1026906483658653724) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 981894675969933364) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 1103466580496564236) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293509) (lf 720660608143589402) (lf 3293509) (lf 3293509))) (node (node (lf 18143888236565) (lf 7822320292945868685340) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 9150449851752004452406) (lf 5033746499) (lf 5033746499)) (node (lf 123709823844512) (lf 134701180911652) (lf 123709823844512) (lf 123709823844512)) (node (lf 3424633) (lf 108863060230186) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000375941) (lf 123154631229492) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 1008918473160097832) (lf 55528894341157) (lf 55528894341157)) (node (lf 118760746303684) (lf 1035951066443415610) (lf 118760746303684) (lf 118760746303684)) (node (lf 2023603) (lf 972878683709308936) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 1035933476472012864) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 7896161321232462676012) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 8412724220483030745172) (lf 5839151123) (lf 5839151123)) (node (lf 3244303) (lf 6125012668180596998164) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 819740897712701468) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 963886874261880884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 1103472078591655956) (lf 15101272265) (lf 15101272265)) (node (lf 3244369) (lf 6494001599448057430048) (lf 3244369) (lf 3244369))) (node (node (lf 990879889489084556) (lf 8412679153700431380508) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505183301) (lf 954863183674900534) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848296484) (lf 134702926594110) (lf 195719848296484) (lf 195719848296484)) (node (lf 774704907143184412) (lf 891820490707484740) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1122313) (lf 864791193073483830) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 1008926169741606952) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921925) (lf 8412616123096857378880) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 9127460872) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731785) (lf 1080980467862077524) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446959) (lf 981884780365135924) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531272257522515988) (lf 1080981565830152278) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244315) (lf 87970862596116) (lf 3244315) (lf 3244315))) (node (node (lf 14563942551) (lf 7527091322972686172188) (lf 14563942551) (lf 14563942551)) (node (lf 532533) (lf 1026940568519524404) (lf 532533) (lf 532533)) (node (lf 14832853205) (lf 134702523662358) (lf 14832853205) (lf 14832853205)) (node (lf 3408225) (lf 91270471270436) (lf 3408225) (lf 3408225))) (node (node (lf 12819095703) (lf 1026915279751708712) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 918839882200645690) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 134703731048522) (lf 135805189808295) (lf 135805189808295)) (node (lf 94567328481320) (lf 12751339582) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 1335429) (lf 94567328546860) (lf 1335429) (lf 1335429)) (node (lf 12953329821) (lf 963870381587218472) (lf 12953329821) (lf 12953329821)) (node (lf 118211393167559) (lf 963882476215304250) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194319) (lf 5903651732698609958920) (lf 16175194319) (lf 16175194319))) (node (node (lf 42334217805837) (lf 109960223064122) (lf 42334217805837) (lf 42334217805837)) (node (lf 94569476931722) (lf 963864884029063212) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 8855446067257749012544) (lf 5302214727) (lf 5302214727)) (node (lf 2023663) (lf 6125039685380314759180) (lf 2023663) (lf 2023663))) (node (node (lf 14161191059) (lf 1117019160485757030) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564863632) (lf 954868679756480564) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14564384967) (lf 1103475376321282056) (lf 14564384967) (lf 14564384967)) (node (lf 3309873) (lf 104463671476246) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 1116978477548388380) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 918834384642457654) (lf 106115691389105) (lf 106115691389105)) (node (lf 1794255) (lf 1103489671583268896) (lf 1794255) (lf 1794255)) (node (lf 3408241) (lf 891803991053746214) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483101701) (lf 109960223064116) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 963875879145439272) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 1008923970718318650) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 747672310303211528) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 126450682773515) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768634470540) (lf 1008900880973905964) (lf 96768634470540) (lf 96768634470540)) (node (lf 62128917192721) (lf 9150666034429723279432) (lf 62128917192721) (lf 62128917192721)) (node (lf 3227913) (lf 909828289194442764) (lf 3227913) (lf 3227913))) (node (node (lf 10537312389) (lf 774704901707366428) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 109958276907060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691792317210438565960) (lf 1103478675124649996) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227975) (lf 93468823470106) (lf 3227975) (lf 3227975))) (node (node (lf 1946378261) (lf 9150485866255372320796) (lf 1946378261) (lf 1946378261)) (node (lf 15235326147) (lf 8265042165009354391606) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 134702523793446) (lf 7181492323) (lf 7181492323)) (node (lf 3539321) (lf 118758665027626) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221666949) (lf 126452897726516) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642914) (lf 1080976068271767592) (lf 125355869642914) (lf 125355869642914)) (node (lf 118760746303624) (lf 125351439925306) (lf 118760746303624) (lf 118760746303624)) (node (lf 1108019663920054450) (lf 7305793433487435923464) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302663) (lf 963882479503720524) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 8265105209906579554348) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 3178773) (lf 7010456383720266088468) (lf 3178773) (lf 3178773))) (node (node (lf 12282224791) (lf 918820090991247388) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 1035944469373550644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 134702523645972) (lf 1794139) (lf 1794139)) (node (lf 3473749) (lf 972878685319921696) (lf 3473749) (lf 3473749))) (node (node (lf 2214846491) (lf 8486511165991677591580) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 8486466144289054965814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 16443179088) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 85771235524636) (lf 108863999836230) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 9740205152082650513412) (lf 918834388870463542) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1035923583015338118) (lf 1026943867054456872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104516) (lf 7896125303430559924288) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023639) (lf 6272559594774731063308) (lf 2023639) (lf 2023639))) (node (node (lf 5436088337) (lf 1008923973335646294) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446953) (lf 1080963973643681844) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510599237829) (lf 8855446081551400173658) (lf 121510599237829) (lf 121510599237829)) (node (lf 3277089) (lf 93468420816916) (lf 3277089) (lf 3277089))) (node (node (lf 10805747849) (lf 8264961085922410414108) (lf 10805747849) (lf 10805747849)) (node (lf 434205) (lf 1117012562409111604) (lf 434205) (lf 434205)) (node (lf 15101305037) (lf 1103500666028621846) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 96768029491236) (lf 3514795) (lf 3514795))) (node (node (lf 53328528793629) (lf 100059182432296) (lf 53328528793629) (lf 53328528793629)) (node (lf 7822338331541218279556) (lf 1008911876090232890) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720617126) (lf 2007120) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 9328558120) (lf 108864805060676) (lf 9328558120) (lf 9328558120))))) (node (node (node (node (lf 1335431) (lf 94567328989228) (lf 1335431) (lf 1335431)) (node (lf 123708011454621) (lf 116553870164008) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023109831) (lf 1035940071326974010) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080995317645164718) (lf 6125039683181291503624) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000834017453136398098442) (lf 112159514787898) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 1035922479140732972) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 9150666030031676768320) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 7305631306099873546252) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 85765396955164) (lf 12013756563) (lf 12013756563)) (node (lf 3691405331) (lf 1026926274868150324) (lf 3691405331) (lf 3691405331)) (node (lf 9076770979996205891734) (lf 1103489669972656136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522869) (lf 10066984982) (lf 3522869) (lf 3522869))) (node (node (lf 87421711769747) (lf 8043645193033766928412) (lf 87421711769747) (lf 87421711769747)) (node (lf 869299194036617376) (lf 1008906378532044854) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1008926177661403294) (lf 1103500666699710496) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3506545) (lf 118758396592166) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630618117) (lf 116553870114827) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 105560230330408) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 1080981565829988410) (lf 48933703852041) (lf 48933703852041)) (node (lf 679987) (lf 7305676339897124077576) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 136347495383051) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 1080958476085575724) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 8486484170782192386124) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178765) (lf 104463000387596) (lf 3178765) (lf 3178765))) (node (node (lf 954848892909928580) (lf 7822194192156302082076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 963882476215304244) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 1103492968776024076) (lf 14564384981) (lf 14564384981)) (node (lf 3490121) (lf 7305793443383040573466) (lf 3490121) (lf 3490121))) (node (node (lf 88521223397517) (lf 8855355975473992138780) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 8043699250522946633782) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 16443031590) (lf 15369789603) (lf 15369789603)) (node (lf 3383707) (lf 107763951239216) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 9329000500) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 1008922871206674472) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1117019159478976570) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 7453376393276635529224) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 1117004866834595916) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 9150611975841031946284) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 9150566962934502342742) (lf 14430134419) (lf 14430134419)) (node (lf 3162391) (lf 84672327663636) (lf 3162391) (lf 3162391))) (node (node (lf 118209782145171) (lf 1008892084880834588) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711688377) (lf 981902372551442484) (lf 16711688377) (lf 16711688377)) (node (lf 1558295504352788506) (lf 1103492969312894996) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490135) (lf 111061412429856) (lf 3490135) (lf 3490135))) (node (node (lf 4228112411) (lf 9150611967044938924060) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 1008906379203444790) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 16443228222) (lf 61029808136231) (lf 61029808136231)) (node (lf 85771235573788) (lf 13557497930) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 13490069641) (lf 981884783385329718) (lf 13490069641) (lf 13490069641)) (node (lf 22542605918217) (lf 1035953265466703912) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849541) (lf 7896161332227578953792) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577650871) (lf 7969660049559096819724) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456909) (lf 1117010364661170262) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 112155286782004) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406084) (lf 9150621011627589025888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227943) (lf 108861583835156) (lf 3227943) (lf 3227943))) (node (node (lf 14563844233) (lf 9150404801462079504412) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893667069982) (lf 1080987063388209204) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832738461) (lf 1103473178505953306) (lf 14832738461) (lf 14832738461)) (node (lf 3506533) (lf 108862657576996) (lf 3506533) (lf 3506533))) (node (node (lf 10625612834976808796176) (lf 112155286732840) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172896167501956) (lf 1080969471201902650) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545429098570) (lf 5682227753418909384712) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 112159246352424) (lf 111063962566726) (lf 112159246352424) (lf 112159246352424)))))))
set_option maxRecDepth 524288 in
private def p27833 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c00746a18d42003a34fc69f001d42ee077805f2175426e031909aa25b043c856c06121591c4e0eb8712a1a301ac868505b8122416a348c6590d21118e0498462816f023405b45d58cb6175213ac06b04e91196049846488d3024c234427980d609e213bc06b04ed09ee035827a8533024414c429381220a4a280c65d0a01108e036842282c301a40b040b5811a02d2059c08d016502e604680b88bb3196c2ec45d78cb6175a283c65d0a0d140e32e850289ff197427f45058cba1412040c06701011a3632c868c8d1f196434741a5811e06920d1c08f034506a604781a8884b01b4212442780da109a210c06d0841437604890dca0870ee482150ef809640b2874c6f503fd42ee87780708e27021c08681af03351a2e07890ba8a87150c338868a8e131c4c38450d783be1dac86b81fe8dc71c2c3d486e30ed7077c031833121d110a603684288e4b1dac39246eb8f721baa895c10b028d44a601583fca24f092c812512583ce038a891c23104b144860a98122a23f056428f50a78836147a813c091204d1b46033804b01010a5604890a70529031636880c4a23b15042d750fd80c643f288dc54f0b5d42ce859809c8dbb1e4c36e511981c603fc08281d2a22f1ccc359509b858e426a3a0c7bb0e81445604882d301c5119e0498466a2270c2c07146d3818a1b4c0a4446b812611aa888c06b05aa038a887c43b0971443611183a4a17b077c043810f066242f2885c0cf06294426019809ca20f124402f83af086a10323a5c74b09751b5636a80c4a20b017c0a4510386fa07fa880c6b70e9d1b2e36580c48f471ef43d18640a1ff017c13f803700e143f608781dd01120d94198819b21d21bbe38b86eea14b003c06290a50d410a5e11982968e5b1ea439650fb84660ada39dc7270e7543e61b48982a16742cc06250f780a20abc87ac23304a91b3636680c4a057031425f902b0d9543ce16c862aa1a7024486950f181fe0c3a14bc09105560a5a877d0bf03fd427e118909ea1db017c073809900e643ae35b86c2a1d3043c0a3428f86ca0a3a84ac06b2129439e26384eca1cb022414750e386de2bf25fecbfd06de0d9c58650c78e0e1eca630cb8d06d231825fed0c717f9436e86d8b0ca1c30dac58650df86d22af286ec2d30531436e1b38b22a1b3017c07781d903fe051c86bc7170de91c363a887270d911b1e386876b0d8d435607f82b1061d264e1b48992a173023407f82b12171434e11c82db0531434616a82748e0f1e7438350cf8d0e132c3d687650ab5433611185ae8d5f1abc3ac509585aa4252865d0550b4d432610c85aea18f0da459147658f7a1d92862c5a720aa1a1a3d7c7b10f5d1d563de8754941b28ac1b48a0ca187087c1d250c18462095249bc369126d1bfe3d486fea17f1bd435bc7a90d6d42ee0318281217542f603080c50da6053a85dc03500e11b063dd86c0a173014405950b78f761c2285ac21f074d42ce36587b90d7d1b3e36780c48e6f1ea439b50b1821e1a9a17fc2ff01891c4e3dd8712a15f1b4c06246a78d4e031238bc7a90dc51b4e37187a90d9d1a9e35386d085ff1b4c17f86a98d521c5a36fc7b90dbd427e170806b067e09d2372c24b19c11a9e35386e5028d1bee84f86faa15b07740a350ab85c20d4a854c7b90df51bb63dd86eca14f0aec11982988e671ee439950a58f761b3284cc0c521321bc20d3c08f034d428e065830e8e031b943c98700a1431b7c84fc7b90d6542760ff812d0de61b663dd86d884bb024412e47038d521c0a3c5c7bd0f15097616e829484af095c00b825c8357023c0d5509b845e099a0d5c11903551c4617d80c50e2242663dc86caa12f01ac1709095846209d23cdc06b05c208c413b46ad8d5a1e6a849c06d07624232848c019005a0952847c08f035542362508422a117184434e50898cfe0d640ad832106a1421e29a84b320b11c8e32e83e30af613fa358c6b10e4508f611d823d0cad41762bf905ca10b13bc3ac86870d5f1abc3da508382b60d4a840c0a7091941fe092818ca0fb1eb438cc7bd0e3141ee33384070a1d41e655c8369153941de11b802e8e431efc39050758b4a1d543de876ea0e704e40e650718996156a837c65d09a614fc2be81390a0141b626384eea0d715c434a50698ce2151c83050678632098419a47a58f4a1902832c66d0d391d8e3df8762a0c7041418750618cb21a2a3adc7bf0eb5417e186830501c5417610d80a7039d416e16d8292a0b31a0c82bc5a520ab1ebc3d887708ba7196c2e950538a4a414626284eca09f005401583f6a09b024c24d83b908d5412e2198e64a08b40dc822851e8003001c0018001092610cc285840b0292412639c90478f261b92822c677206d08de11a82370cad410e036849b08414106049849d08d540fe315903d8c660b6481dc4a501c540e62bb8488a06f079c2cf46918cde1a4281ac491097940ce2bb848ca0631964336868ea05f0374113502d80ce040c040502b8f721d2a814c57f0d29409e16f8294a04b1a142e590238f5a1dee3de877aa04315dc34a501f8caa19340f481eb06a1339622e855e99a7194432685f50be20b8c13a4cc99992334c2938ce4999314ac2988cc8a03b14d4344501b8cca1a1a4d4c9a906da2ffa80cc4d709b200ba80bc4cb0ab1405680a852b0a5a31b280acc6b0a6a321a809c2610509) (q (ReplayFast.packedGroup 6 0x1cc87587828037058c01180d102c2485490b88d306fa234c01180d1242a0584837816301aa034c00d808d011e0e3c10b918b110a073c2b98362904f0da4413436386d2210441d884f109614c442f80930122023c22e8fb106c63d12466c53106d221021bec37d118b085c1d1437d9f5241bc048808f110a0df47d383631e712216046808f0af208640e7437d910a14c4462837d10f52216466837d11093ea6048808f1e763ea41b28fcaa42f0234047816d02ce072a469c02301a248540b081632436085c0b6921706ce234a90dc02301a248540b0808d011e072c0b3921724330da44334163804603440b08ed70fbe485490c816702c6485c46041639dae1f7c01180d12432058c092816120de2294436808d011e19940e785730af222bc45984c70a62421290cced70fbe023404781cb042e225644a836f1059485e338868ea42b0234047816902de072a748c1b9035e3a42909c0d3018e0c4a908c6710a8e1a3a76bc37710593a3676b81b91d1939ee0d781b11cf53a8e0da8ea2a41f0b6c11c8276a41b0b549044a6180a602da522ca6114920f3c522520b847e090432b5209846209da903c10f0da548160f581a2a40704140f280e2a403041489244278946109a8ffcebd00763bea8fec5b5204947ee263855aa3f3173c859d0230d0932a66558ca92166329a8fbc62723eb1ab43d9433b8ec21af2199c3330c720cea8f9c03308e2026a8f8c1dd021e066a8f7d0eb0131443e021910ea3db024416e80e2a3d70b8413a46d380c21b4a377c1dd03361bbc0a451e980b200ba8f3c5c123cb19f432b4709857e0bec38490e4a3c707a408c8160a3c31284213474389361d0a857c1d9215e053218bc0ff016d0c4618b80cd0621477e2bf80b103a547763218694a3b715e434a51d986be153481851d78aa243262bc90c8a3ab261c1b98bf0a3a707d42d351d1898a148c27751cf842e15e42d751cd8aea1a528e5c57509fd472608981a2a38f19442e951c589aa13fa8e1c35f0d1d1d0e1dc842287ff1d0c23d43f587ea00641ff51c18ade135428051bf8eaa1dec2e4863b09d946f6262875509d946ee33f8350a3730f9c8dbc4d30a0546d61f38506a36704140f3903e876b19442ea85d300b20ed41fb51b189a614028d7c3ed0bad1e2633f815b06a11d0e3c48742a35b1dbc2d251ab8b7e00ba8d4c7b50d0d469e1ec872b0e9946963d68686a347196c34a51a18b7e16f401751138a6213b41e2848c843b0c0c889420d843a0834071519f827214028cec3090749466e1848632916f06040e6485990b20da445b51998e8e1da28cbc3090c5d0a4e1198292a32b022c0449190a3271ebc3c64479896211e28c8c5b50c05157e263855ea31f023407e80e2a31b005412a518b8afe4174071808d039d46261d88447084145160ff91450131461e02980b4a067119c23583b32065461602a82589d6303cc07380f11d61460e01d806101d245fc3ca91818dbe1afa8bfc1b9013145f632d8258a2f715e40e951798ada15dc0d28015016945de02380b4a2eb19dc34e517381324514100517183c20cc40a3516f8762147489f4291858e08bc148516d81da00fc23a809ca2d700dc03a51698b8a195a8b3c57b22cb197434a5163811a07428b0c27f21350ef62be869487770ef41dd86568e030cc43b5870100c51dde3bb87670ab1457e16b810507360c3a8aec4c70ab1456e16c869ca2b308ac87f86fb00c5455e2508428a2ab43ac04d515388ea12ea8a8c2d9061d453e1b281df0335453637686f303fd452e0f9903aa29314ec2698722a28f04440b051458d821bca81dc2e52075450e09686db0d85450685f8200a27f1284210513d88ea026a89dc57b0a0144e60198070a26f168c1005135846e0962899c3b107ed44c601683f8a25f196434a512b82921b7c36b474b8d961d2a887c4eb025d0d5614d8354a2130524377819c8d4b1b743525105876210a2876c4a3217b0ec421150b38b664092846c57f0399412e3af86408f7f1d8c2ac47bd821e075c36186c50e2e1bdc0a381ff06560e441c746c787620fea148c0990d8e0a423ddc1c70d290ede1db83b50cad1ee6850912c8f63131c1e684ec86ab06b4059434d869a193c1aa47a9810a42ca147c089051d1e9e079910e8f4b0b3485e47a1810a43b23cec06d21191e560ec912a8f2707648824783810a4422133c43f209501d602f807480e3017c038407780be01da039c05f00e501e602f80788337021c0cd406380c6099a04ec0850139028604280a085230224148419d810e0672207c065081d1036032840c8133021404c440b80ca102a208c065082109ae031826a84db018c136426980c609a20a7c061029d05260308148829701840a5414d80c205320a3c061028d117e045845e8137021404d409f810a027a2a1c6590a851dde3d887a48ebb1ec43c147458f621d72394c7bd0e891a8e3d486a28db71ea436d46cb8f721b2a34fc7b90d3d1c7e394871e8eeb1ddc3ba475f8eee1d7a3acc7770eb11d263bb87488e7f1ddc39f478f8f3a1e3a3c2c79d0f091d1e3ce87468e7b1e7439e477d8f3a1df2355c7bf0d551e263df87888f031efc3c047278e4e1e523b0c7270ec11d4639387508e631c9c39846f78f261bda350c7bb0d411cae3dd872a8c831e9c32046ab8f421902007c6ab001d1a96352800e8d47) (ReplayFast.packedGroup 6 0x42c0358e350da61f1616782cd1cce1a6c72947c380ce01b4690808b010e1f0c72f8e190ad2232a3d2c0b1091917de3fd84b30f4a246c21986890f5a1d5421a84a7096a019c7288e710ffe0604708810b0f8a019c03584351c761ffc2198e710f9601b429f818711f61ff420381d91226236c33a85f7059a37f23e2c067086610d4738842d094e12b4259842b0ff61554477850909da241426389008f4b10b421a84a7095a12d421587fb00d6019c01080111ca2349c3ff8e3b1cba1f142848dff07ee241431588cb0d36386c3d28e549bff019c21984351ce210b472e84f71a4e1a526fec69b1ca9241621a8067086639c40c08e110ffe24140c387fc920b07642ab810b2212052470d86e10ad21d044688e6a8f8b019c03584351c761ffc2198e71085615540c081871c221ff408581d911ba1f1472a87c98d3618aa3e2c05d06620b3435387c5080e1f2246ec6751ee5236e033806b1c76017435386d506621c9c72a860f0d3639ca46bd0cb0d1123461d7845e919f077490348cb81ae007481481a4910704fc0c548758ade1a52437c86f1c1637f40d88e0890df21bc70081b51c2d21be0dc81af1bfd1f16369853f0f8920267c48e4a900f019c728480580ce38423ffc06900ce38523fec0671c4d1fee929924d0ffa201c336921d0a8e0d743ff88cb10de1fec46384b311a23dcc92b88ce8fff1ff440380db01ae49342a3859f243a0d742a6866d0856494c06c80c9004200443ff88eb100a23dc40488031ee60fec482831512120f4417b8fbe9013241c44188088fff12cc256925511ae21d446e87ff1ee6236c92bc2611011495632c906a900f494c9268553100d494e1af921ca0f711b41fe472b807201cc1ec872b0d693f3e262907a912f20dc1b488969f1310d421d8fce86b719cc1ad868c9ed338d47b482831f111ff63fe924c9c8b09f413f8e44a4a301b403484d30a3d220e441890704c22012926c66d20c148b613e8e469ee701b403586110bed20761b488a0902b48b440a824704962072461c5730d2922c64588369109922461b4889090e30a0413f8f728ffb19b434685470a9a154c336852100d60d7c1ae87fd1f392026036806b080e3e6a403c8c306de20da3fec7fd1012201c1308871110621f492688789013019c008801f100609647c0827f1cdd201e467836f10ad200e036806b249d1ff6036806b100a200c3fe8801098a16943b787710eaa1d14829907b07a22024403924f8b7617d2825c667209641ea926c4c520f61db62d2875b0ed9492e0358069070a0d32924c01704e9491e33f83baa48b15cc0e949cf939e14ac4ea52438946108a920c3b308c548fe33c869c8acf159c847523d8b26423a91dc23d04e9053e0ee810f029d48e61e0865684db0b1c136510983ba043c0d79108a46f03ec040523586de2c3a919c1cf22f648c6089908ea45f1e3c3b4522da45a201c1238850a45b093c12487f2a4571eb43bd85c8a453134c33f8656a44f0f44912c5b50b9141f61e785c88c7318e43be85cb0c6a18f4342907d065118e638d87b3065218e43425223839e073402780b6a25316ec2e949158e921dfa488c6070b6e17fa445c0b1056d22261ed83eb005d21b600a9128901f15248e0480d85d2189a405c0d3004a09d440c87b70e3e202c445880f10822452405c8190f6e1c7c436880b01aa034c406861f0c0e3f9a436c8190f6e1c7c06a80d3012602444368fab1fbe187c48885fd1fcd21b606988190f6e1c7c06a861f01a6009413a88411fce181c444484184c23e4a416c819011a024415c886d105a0c6412192231182199434283770f5a1f7c38c8841024a0ca2911c71f243b19b43464841811a023c10b81ca9033210490e8818a4433f2c457521f9f563af414f8fbaa3171d6c288508b8cea422a7a2c4af0c493b96337868c9dab0c9432b484186d62102769c5771d313b363208e8d8eb213b2741c45d202d39e62bf8488904f3b9476a81b11cf11c7e00d835f2316487c413871e91a73b4c13e8ecc904f209c420c369102d209e4138841119b02340098091004a096415c48419dae034c0128275073a0e5c046808f0cb61a5442081cb1cee0df2420c12511a6199490c81d10ae621044668f4490831a1c3d6875506d22104836884a9cef39dc74683651d053b5e0468091056d1ede046809106120ada38fc35f231621b490f88190e3e3b5c3ef471f9f52090c9108125105a0c64194871f0f6e486a910c08d0122023c0e5839d056d487e1b5921c83a30234047857d0272074290cc08d011e486290ec3751059486e33286849dc719ec8534e83811a023c7418e8c9d33024c04684889d1316d42e54e7781223a2473b81b1036a3b8a73bce89011a024473b81af1d3148662bc821f039d485e22e85588a7b14f490ac67120c13f2e049808f0ade3f2a8c5d21911813f2e26a856a9f53023404882b89e0b004c764c02504a93a0e7d483311d923c140dc8e829f63050419b4fa9811a023c7928ecf03723a1a793c08d0026024401286951da345f415c4e89811a02440478e891e4e06e47684fa7856e034c06383149e730ae4795c013004a0962773c3371d3b3ce43424e8d811a023c73dce8d1cf63b9c0da8e9c9d1b3a347954f4586d2213a79cc6b10f6d058e26384ef0eb21ed480d401b8036058c469c36d06fb0da43eb43638066))) (q (q (ReplayFast.packedGroup 6 0x43641988fea852f12a406284cd01de0494215806d00d601a4033818b031a1d7c3578f971e323d0414b8391072e435c7f4429780d201b478c80350db201a40368f1900d63e5c07780d901ae032487f8f7d061e0ac414b829b1d823eb404c90fd0f7a3fa2357c521018a10ec22185490a8215443f387e90fda131433186af0d051fae036806b1f351d7e00e80d703451b660ec810b01de00d435986b50d721b7c36c86f70f2604bc100850909ce16843fd85548953133406b806d003a06b40d784a903463d02254c4cd035a031421d84a9037201b43af8ec28f7713dc1fb475f818a1d7c0648011016a035c00e81a50ae201b424088bd0d291d7e0648011016a035c00e81a50ae210ac6ff8484895306bc0d6806d019200446c286d51e7e183c05a44a78a1e1d7c8d4444384ca1faa17ec4cd024a01a4033818a855f1b0404c40c580da019c2668e4b08861eec71180c51cc21684033806d00d2384c0ec810b02921c5c37a8d2101ae032407b8201035a06e40d78e031c3245e434a40c580ce01b40348e13099a392c22187bb1c46076408581490e2e1bd473080f704ca08040d681b91c0603dc033806d00d2384c0ec810b02921b9c354904700d638d4064805d002202cc17e8e3f055e0ab425984a91c861f1c16080c485fb03dc033806d00d2384c0ec810b02921c5c37a806b1c6a035c00e8089058e1b4c2538201034606bc70c42af81920044059829b00d601b40338e35055e0ab47158e4304fa0b0407a82fc9ccf06e473342af8192004415780b29ccf03a404d47bb80da019c3dd81871cc5397e33f83568f77019c036842b01ae032401080110f76139c29784eb0a66395c1fb8e671d1e397c2bb822706be242a747c06700d2148483f4e6788561eec2738021002201b403384eb1cae0fdc2bf8e5f80da019c69086948f77019c03681251cce397c7018d21019200443dd80b50d2a01b403384831cc210e472b47bb80ce01b40348e5f1c061484092818d00ce01b469087ba9cbf019c03680691c26042c7478e1903ba44ac72f4e8f81ae00748474e678a42470447185830ff623ac29a88f08887019c0368e610886099c7314e5f807606d4097491b804200442ba891a8887110c2a4844300ce01b469090210856008400883f71c351cfe32885048887019c0368e6100da019c7298e630a121334092842b01b6035c3fd82650b3e155448584d50ade198c28283c50d061cfc2214e538a5214b43fd890a9c3701b40338e651cba10b47374e17a3ea189270ad14100e1383e153809c9c171ecc3444e098456018a6ffc7c30d2937f633186868d5f1abc2764de180da244a306c067100a18342198e6e917b37a421d8de0900b10dc6fe460d80ce39c2266c42b100a133430688bd1c1610d421884371c1237fc7fc4e09917a382c40284cd0c1a10dc21a8e091fc1382e40284cd0c1a22f4215806d1c1e10f421f8ff31c163f5a707c06d08563f64800843b1c163fd2706c27f22b122f630684cd100a10ac0368067117a38347318e610872382c72b4e0d917a019c2158e0d1cda10b47058e5a9c1b22f4033842b086610bc72c8e0b9bfe38260bc85ae9bff008400884fd123715dc1fb48bd80da019c7258e4f08663932426c1d904091f0e01080110cba196c1fd460d900a133430680670b56060468d86948e4f0da445e460d900a183421d83c500da1c9a306c4cd100a10ac01080110b5606042a48fd523460fea266c4cd0ff6242c48d884d0a42183448384070cc223dc34187ad0eaa1f0c21885210a7e37fa3e1c84d0f8620126ffc4f311d5183642688050c1a1f0e03381811ca118363fd842b00da008400881810f8613ec2aa860d07f51c9e0c08726909b213426687fb1216019c47585331ce213343fd890b11d614cc48d8dfd886a403248dc4cd100a21343fd890b00da019c4758533123601b40c08fda909b133440281390fd60ddc426491b9cc6244e801843f200920160368eff100a10d478049058d06232e35587aa899b019c2d08265099a232c70740098e721cdc82386cf00120522465c5a111952046130881091971fec46584cd00ce3944266826500ce060473648fb8b761752477c6510c96147a46fd22d1c751cfe39f87b491b742a413448cb8a6a14bc47881391007218c1bb87ec899b099426687cb80da400a266c437099a1f2c0c0826520191f2e1328f008f8b15ec8d847c39faa10c47ed47279fae17de2188fd2899b3f8c132c06d0bee09947ed44b58a121552132c265096a10ac3fd85f7099a155432e80db01ae21d42cf46d58daa3cb40da8e9e8dab06e40d78e8e899b10fc0369004896b09942fb84ad096a1334284843f00da01ac0348011003e3e6c78d90051dfe061c0858f5d0f261b8482386c10d7243fc3458f7f1f86095414d82b10f063b0a307c4830d29183633d8802899b099421f85f700da060480242658bee12b43fd806d00ce099429085350a5e168c29488df11fa23c4711857b02f246c2132c4b3095a17dc033806d0f8601ac71a80691c26129c25a842b0ff6036c06b805d0042398c0c081871c1a388c08581d90f9614242aa859f0aae13542b785050f8a1a9c36786cd0daa0cbc19887410e4e394c34d8e670c1a183c2db826520961334351845f0076397c701848108c91f16035806d00ce1f1471a47cb80ce01b40348e1303b2) (ReplayFast.packedGroup 6 0x26ae1bb836f135547564b48373164d46c63d68688964716ec59151a98f161e5c31251938b6a37fa02dc07d00b545fe1b98b1a964719bc2f849a7934e2c8a651c52b0a6a328a8bcc4df0cad45de8df87aca2e70ddc4d151598aa641823a5c0f90e95451e2da9126a28b006412c514183c60e9289ec53109e518e6125863881b3007c06c8298a2570c1c15d5109a2120da41b78bf0a2132c041b38b16a1ff16a482a86889d8b264c76250fd87ca175a86cc96706e62c92860c3f1215f094c2eb507f87ca114a82dc37706de2682825c061215d40ee1ac834c9fd3021441b49b78a5e14c44db4fe18a5e14c465a4f4193023d027e0c36d12a53efe0c7844d03153eb658f837312c12c8e4b2837316453e6e587836d12cd32be29785310a4632ba7cbc1e3044d3df67be8f7f86ee0da44c64f7d960e0db44af4f7b9ee6261e1b48377130d3dce4ac836d16011f9e3f383771079264e1bb899293030dbc1bb83691301269e1b78377134d3d86584836d12c13d067988ec09e7f14c42918b6a9e630dcc1b389509e5b0d846ec4f198a5e14c459d4ec5961a0db44b24ec192a60db457d4ea396260d9c57e4e9f92aa0db457e4e938af248ca747c0e922e539ae0f6923c9cd303bc1004701859a1c02497c105125d1ffe33187fe8f8702343e14e0f807a383a733c65d2451394e076913c9c8f0b5c90146ef821e1bba721c03b22fd0a3e164828e8f4300cc3d0499d84762672709c1ed1c2538fe01d8e668f4b15fc3d2479580c21e523c1c0e70f05159e0f685669c6f011c91b4e2b86be4842712c0e108c9388e2db86029c37129416f80e29c3312c42d24e1586de0da44494e01846209d26ffc24b0b95378629d84fe9b0b0e1491f4c5b85aa09ea382c77b0e09290e014801504b1267619e8278925f0e74113491b846209e2489d1930d0d242631491f50d11241e32a835291ef428403948eb80964302207c3ab081d23768a3819491b3127c16f861e84db08bc13648cb80aa04fa45ed1d506ce0db44ce48059fbe3f9c2fe8faa8fff149c26285128dbb1b747518f3085fb10d417e47fd8cfa16ec2f847cb82060c52133c7cb1cde099c73847cb900a244a3e3c3d307a2290a2b3c1210acd1f0e03380fb20751eee07d91768db303b424a87a88d5f170c017468b970e0da462d460d8472416a266c4cd0c1a24cc12589468c1b091c1248960899b2474497824f123d12f616a8276896b021c08781dd2149110e33085b324561a12202c40511d614ac47144058a62149c47b440391961a12062c57f03a5021604287ff018a021403484351e3d099632d902084c71d543b785a8810b1834266868b018a061c25a88bd080a0214131806b00ce01743fe8e3b1cd611c42014263885622f4131891b1c29098e06284cd0d16183425a88bd080a02140c3810b0886142425e81d901ee09940a487170dea098a25ec42b0f86019c70086af0d29110e221860d0d16061c25a87fc88871334062868b0c1a12d445e8405010a099447b8407120e110c25788dd1211110e06284cd0d16183425a88bd080a021413287c7021601742218de10db1110e26680c50d16183425a88bd080a021413288d901ee07642498187024a06ec221820123be1be43e587510c4212f236cc0f703b23614131c20506e60802042c187021610ac035806700ba008400886d9010a00ec7348e371c4a125c1d781d9037203a4201846d07ee139c2a4854d025e1eec36b86df0d3e098c3ca44038076021408581d901d2100c73346d98856019c70286af1bfd1016008842b117a0084202860d07ee13dc70a4405917a11fc70a44038d861b0438b84050292030c20186d89c2b10ac6ff88bc9c2715a40d24e0384aa175a6f0c06b00ce391c1608e3a880b1b8420286cc8f77042c36986cb0a121b5c3dd4d858dea1bc438b86cb080b10140a448bd896a386a400c1b901d245123e5c0d901920c4a3ddc7bb025d12d606284b5085610c421a87cb0d291eee2738554896b0314345860d0f7610d40c38f61018a10d430684cd021610ac45e84f70d5e20043c987fb09692006010801107ee11b401a88010dc122f60628435100f10c47fd47bb8b561eea400c6c11cce3b123f5c843080e215a3e6c8010f9a04a43f947cb8f86378a3ddc4351bee1a523afc4e50cad183630680c48dbb06e40d78e928d171a2c40346d98076021408581d91cce03a436186bf0e2e1a8c3658263028d1abe010801109061eea345c0c5086a3f8a062c06d018a3f6a14bc4f70d29031614b8de101890a5e0c3829685fb3fdc21d9002852f0a5c17e44a986e60bea17ec06d1eb90a5e036806909520a5c17e81d91e350bf606284cd01de00d4215806d00d601a417e8f971e323f04085868b05021acc70a86df0b421e4c72986d920010bf606284cd01de01b4035826504021bd435b82fd0d163e6a17ec06d1f850a5e17e87cb04ca031421d8297095213340778035024a10ac06c80c900da0084008875f02160764357839704021bd418786db23be04bc27383f71fed09962d082648d5f0a5c06287eb099a1d7c08584a901de00d409280d900da1abc1c888bd09ce15f409781d30dae1b7486a86df0d7245c487f8f7a917b10ac26680c509521f2c21d82970fd61d7c08586af0722049406c80c900da00840088ff707ee477c187475f80da01a478d46af80da)) (q (ReplayFast.packedGroup 6 0x16a2718c3f70b7a1752448c28304fa38c2418c83106de22429c0c3611fc94dfe7288fbb05023e4a104c19f026208240e5537d8cfe137c1918656943328641b3836f13f1286650c89faa6f70dbc636537998262cee1b48b3aa6ef11c480652ff9422420e1b78a409cf349c45ae4caf8cfe420a64cc0b11cf10d360ad834c990b4bfc5e84c738a622e62636cc6d18e632142978c9898db32bc299853118d93e1e2998c069c833e1c4388e4098030c941db4b27964e0dbc1b38b10964f30045935375822a045c32b525d8afa14040c381d2842b085492e53738afe122a9b8d08f03954dbe339933ca6db39c43d08ec68ff30da43fc483190520d9c418536b8236147a67fca7d04c233fa106c20d01c60294749536986d2319250cc36914314d9e1308ae2a6cb2d2c2568b38a6c70dbc63f5361814a0c1c15b503380220084033806d07fa1152230d03920661184820535f98d214b463f535d8cf617ca9adcb1326b316d483e46038516116c30153578b5e16341065355876210929a9c5b50bfd299e2628a66a69f0f4c9a753518aa2470a9a7c3d119414d3626384cb19954d2e2958cc68d5f19ec32b85c18b821aba9a4c665257316d495c4e0b9c16172a9a3c4c525792b3e2958531159d462e8c587aaa19f14ac8674e0b8efa382a811d0230d114af633292bca68b184431552b78d06408e8118e888c8319ac18c86408437086c07147798f7e1de2056c0ad01892b1e56392b6a29b1c4c0eb80f722994d0e0cb81cca683134418f87a2a67f16cc3d1533d86ba1a32300c5b50c011c163828288a67716dc33486070bc309842f0533982ce05b40e643e387c64b7a917d22f0bfd4cde01684e488ef117423b5335877610a294ec3d325394cce87785d4a6630b8c91d532f8ba64cb602c8254a657154c92650cf8cc6433a3c6c6610f1a2442994c7670ed21ebc3c786850c6a1802993c2f712111e7e3cf85a4a64b19d434e532389ba4a02990c49d08cd4c7e26e8656a63b116c1e28484a0eb41d4873531b8aa640c23cfc7750f3d4c6644485d2916f061c45b5317893a1192829c3cd20a54c563d987850bc14c262dd93088d4b0c7c18e86a502594c4e30b862aa51b4a34988c2e304e94c3e20d8456a1cb08b4351870b21c94c362dd85d6a6170d643c4530988364a32983c4c708ba14bc1e684ad09da11dc3a38756a60b466423b4e5f82b6397a981c017005a0fda94fc15b1945479632d85bb23c93c6694f8f18a6030dd456852ff97c614bc5dc52fd8632199419a4caf995e320278cca9506e22c5a673cce716762e042978b5c99cf339c78c85351655339e598853316a532be29a8c68995b2f342998bb6994732b46578ca325f932b697f8cad19cd4bfe6628cd50a5a3292656c5270a6632b2673ccb30a4a339a97ecccb0a5232aa97dc54d24994be625884b316514bde2958b2ca5eb16dc3038600a5e719943318aeca5e32a5c1b88b18a5df12bc70b52ed93f60dc44f052eb894a40da974c4d32501458e0479162a5cf08540e980fb03192eae332866317554b9607080cf06254b8e22e91aca5c3129434e503186be40c28d6d1ad202d42c603090b0a5bf15f409c854b0a0d086e10d83a4a58704e496152dd832e339296dc5f50be6128c21052d987da174a96bc23704a92b1e1ba836f158d4b562a98690a5a7131c93b52d1876611a2967c375128127b6127824b13d94b36127824b13e94b2e25685a4a593408c34152c78cf6195a53bc24714ed4a8e2a58500a16742cc912529d8efe4892746c3d1244e1dfe746877e99bf131466f493992724a724f2c24f0496279294ed29d254524e61b783771271251e1bb8946a10315fc84052c586ea2b5a93fd27f0d054b0e10b81d2a58301641fd52bf86ea250a95bd2b716394af618c8904a5770f4c8df52b98492409295bc37115354ad658d837115314ace32186450be14ac654a837912b14abe00b90d0a55b0de44a752ab86f225823c0c7810f55179619785e4a55316cc3309024a54f0c6433486aaa35717642ea83f1235543ce8798632a54b0dbc4b0493986ea24e2951c93306e2254a91cc6610d090efe1df9238a543149c2988ce09c0700b400c8e02a53b0dcc94e493f86ea24fa94fc36f06ea2b0a4a3c375128d4a761bc8a8e9c070f041d98e02a537014405a529986de257a94bc37716394a56302862a934b0dbc4d2529392ae0dcc58a5207a40e1192948c24b12454a3e1e99050a51b19ec2f8528b8772126c23252898a4e2732943c4c708054a1694187dd86ee0da43ee52838faa0db441552818cee195a93fc7ad0eca405a87cc369132d17e633d85f89d3f3a7c1bb90f8a3ab0db44aa49ab93564752751cea306de0da45f64bff86d22ffa93ec21f1d2546b63b291aca4f714848e15279898e02c493bc53122261a2293acb0724e70d9c58e527186d230ca937c36f06d22fda600c369180149b61b7926b86d22fd2934cb0506ce2c6a623c369188d499e10b83a48f1b1e343d78684a4cb0c64194526389ba00ba930c36f1905497e2bf912ea4bb0824071525b8c6a1a0a889c57f0f5a1d5488944038b6e198420152598cea16ec2fc52578eb21dfa92ac6750bf148de23592078782481a120c24104661752489c66112262442919c96306e62c82916c4df005d48ae1f29128a4530f1489452078766174a901c63f09dd) (ReplayFast.packedGroup 6 0x1de626385b507a6172422e8778a44f489c29992c89e53015c27f4e8ba8263ca474554178afa14126f0c4d31bc1505634981cca82706e47454e87837206bc7434f378112021c79b541184620d2c8f54eed8a164fca774c0e700e93b86252861e9dbb0b7c14c4ed99ef23eec13e8f929d373a6c6bd81b91a5d3a6e0da81af1a6139f676c8e7c9ceb3a6c73a4e7f9cfe3b740d88eec9db33ba40d88ed89d373b3c0d88ee09d173a6c0d78e8a9e5306d47944f33837206d4799424f9506284412789f4a81f091c1248b86a3eb47d4314540d80964b5a487c90f1042093c433540b806e01caa03c27b04ee0d1411e5405804e0fe2a01c3590e3d45962ba9164a79b0764a045335875e125c20652a3806601ca8d4c66316592ed6332866317693e8600a8fa0a33f0da455f513783da068a7f4c6ed0de53e8601583f8980300b40158c009f331cc43644f8f8096174c12c4f5181ee44da785ca4302c13bd64bb892d04c2275a16dc23905b609d2778c10305aa0c5224dc49b077210a271ec3b3262d38d624a85a49c670b8c13d499d82b6064a48bc491097523de85993530f1f11bc312460189be147a2e5c5b50efa1e3c30085ca91e346a42ff48d580b24e92463c5df1fb522360f181a286ab453c1aa828e801f1cec00747ef8122023415987ee90af00d408681af01de06749e68072906f26742149335005a0d1413c4811892e0ebc20547fb86b2492a3f6c1db28111fae07880748f8303bc3ca803511ed177639388628b731264208810b03c21ce482381488a1f0dbc1bb88c7042e1fa218ec31d1085143629084430809017602e8830899f042c2678510888715f48cf405d80ba19dc06b80db0b3e102432188c288130da41bb87da865b15f409c92a2863b0da4453414586360cd202ec145116219dc421852b0cbe01b403587ed00ba3e647f48dfd0a961eac41e875b02871314287405d916219dc0a287ed0cf2208c33a8857108614ac32f806b00ce1a1c3d587210eb6050c288805d0d2e1a6471e8e330bba0cb435541438c7e143419c405d8cbe05144588677108614ac33a88570cf2208c3f588370d0e1eac3ad84090f820174288814308860c7441e44438cee051433a885701b6035c2a5859f238a0f14221431d8a561eb43d587b50eaa1dd482885a7007203bc03986b30d3e0c742dc86aa8fdb19e4411867510ae09843f94145828a1fec43141458cee22c406d80d728061fec47e890b028a167c34b8699280e19d448b840711aa19e4446831911e2131432f806d00d6019c71a87ed1f421774a028ecc8fdb197c321806b0302204409488c30fd92046262881123a138d647884c500d600740088ef1118a474409f88118ea63bd42ee86aa828b19dca0187fb0cf2223433a891711fa242c478839100da01ac03488111f323c2c2aa8145085638d47c74ef180d2019c09281290316085c3f64e3580da019c0358e350302061c7788f51025204aca04c0ef03fe42fc03954078cea245c33c8811111950161e28450a8071fec04288d510a3152c9ff444387ce110c42854018a6243129ffc06d00ce115a928c53b24a12036356880ca3eb47d434246018c02090c14582b4a37b46f43d653fd8cfa321432983568e7f1cfc2eb53fb8d6e01ca9fcc3e72251242e284840511e2148c48553f7a4160a629fac5ed27114dce05893728f8707cc3e14f3186de3cc2707c0eb1c1d390e0748e42a38b15bc8e246a780c21a9a004c06100114fce0ec939ea7e310ec01c807280e301c40028268919f021c46753ef809641da9f6c54508ad4fae183830101c54fa633a861d0d394f9e9f1869d07460e849f2c2d924014f8e1c4838701c54f8611283a4a7bf056c2a28190a7bb0aec15c8301053144ae052912a89170234049848aa7b7023c049856aa7b3057c3ce851ea7af057c1a9538da7164e329eac0fb016d4f4e2de83e10ba54f4600d81929c6338c42ec53cf8ca6192c1a853cd8dda1ad22f5c5eb0cad45ee10f917a990b19f42fa4bb3976632129e5c4d509b2423a9e4c5bf04a21752120c24105314f1e30a8298a78b30249e1c369165d4f062df85d4878713741e1531f8cfe4c7a890c13122413e0e7c18e7104fe3e7a9dfc2b905760c0c14c53bd86ce2a329afd35f0a4e14cc63553bb9ef23af41518faaa77327f429a8a06a76f02040c653b583da072a8bcc67b22f14e9604993a4a7670da45f953b1818e034c18753af8aaa3f92701ce0308c94eb607093aca147037485153ad819e0c3a729c03f1ca54cbe3298235265d4eae0f5908ea75307b4847518d805246329d3c0590ba54e961d9802ea72b4e54605853318554e562989394a74711a42de83b30bad39061ba8e40a7432ddc1b48c4a99a3297c1308cd0a73f042c0a4539d86120aea9cdc5d900a638c29ccc309056a498e1d28fb985ba0a62656c06903de04749318160976732b429a8bb29f23393c7dc82811f214d360ad8caf23763d9e170827699bf0d5c1b04ccd8cb6230a0d0c57309c6068498b856a97734d3466f8ccc97672ecc5db8531177138a633e938b0cad22461b58a2e90e3224471488711ecd4e5e58b836917e14e5629a8c04a7272d4c1b48c2aa7230d4c08e8656a71f15fc8d1538d8cfe45e29c5c321271539061b48ab691232244720538b864600ba9c4c2e304ed4e1e1588632a70b18dc2765383895a)))) (q (q (q (ReplayFast.packedGroup 6 0x50fc6f6450d886a37b219cc0250122004c0468ed11031046619c81191bb50ce619c85210cb2191ca1788e30a1a23f208cc7ed02560ce408c8521024a190c32386b1136e079c28f84170ec126de08c86b1073a0ce432e815926c60ce40ac81190d620e7432c8cd106720464358839d2875056632c865d02b22d3a498c4170a3d1e1e07980f11b911ac608c81830d6204ac32c8d271af2373401a810b01e21e1a3f6c6b10672046432e865919ce1fb44db8377135d1fb632e865919ce085c9bd47618d2624bc08291630ec11e1e03986b30dbe4e7c0a58ddf06560e641b047618c86192432c8e47073a444466f46b18232376c0c18d27087e37da2fcc10b029509ae115827f04d5162666b824b14c90ce619c81190432088c4c0433b86c2376a19cc58b023208641118b1906e6256a095c11902da376a08cd44502320cec29081250ec2063432c812b02b6056679f8b60825714840928761031a006c32c819506c20cec08c812b0b12197467384eb00d21a4c32d85f91a4e056419c81d3282a477c0558a0716c207a4141841708264fac1fe8dc68bf314843b086590232197422b8ce68b13196c32c85890a622e1c50882491549162632d8401940e2de41248a9a8257046419d81250a421d840c6865b080204ac66344018a421a4c32c815b1e7e16bc5b0412b8a421a4c2d787610cb2046432e8ce70256148422b412b824a14843b0818d0256056608c8521024a1d840c6833b0cb21974673833915e22e04332865b16f2100400d819506c201a40a0942b2232056420b841b27d62dec1d282610b660dec2f186b106650ce632c851d1e7d04aea0a851d23c504660928761198a04ac290818d0232505219bc9ed14ee2b7208cd1e3023239aa095ccc50f0e14843b0833b13a204aca188129066e27541259118866f19642d0853113aa092c498412b8cb204a4095853121f104ae18c81290a4204940c68141032a0ce4332812b1d3a24b419b837b0b110ce632c858b13b904ae2908125031a056418c8659032a0d841c8801b025604a403481410cb6191429986651d3a0cdc19c837b04be09841d285890fda275c4db8257083617e425293ea93a30cec290869313a214c42d7942a998b04942908761032a0d640c6815b067619646628cd18a620dbc6454cc5824a14843b0819506b206340ad8cc48dcb1b945344cc58d2614842d79438922b11f448a85ce8f0f0cec0948521024a1d840c681950d261e1c8f1933912e5162632c8361074a05640aa801b00d21a4c32d85890b064fac668908f26721332654c2b104ad1fb66898d8d0fda369a3c3c6590f0e14c4652c36917511e1e0928521032a04a432c8361031a0e44095851d1b42349c6f680ef086e01cc85f82068a6f0da45cf433b8a4204943b0818d032a0cec3c385370cba0da45cc45378cba056c29b47878cba2d3c0ad8aea867714840928761032a063419d8ca50f0e01a40a086590cba0cac1b0801b19522d3c5ae81590cca1a143d5872119aa0e9432e865b16aa2804321859b0d3a4faca218cc499ab197432c8b5d0cca0dec19b831b160132a665486590cba49c2662c65b094a4fac12b8daf0b463632654c3190a4204943b0818d032a0cec6528787028214d433286850f561c8419c832704be331432d86590cba115c6544cd18cb64fac663c2571b65331632286430be91e1e03481410c8a196432e88ed19aa33145a9815902b60d845e683190cca3a7419c833704be33441bd85f9074a12949f593008d631ac43c34ca58a4204943b0818d032a1a4c32d865d03e214746638ca523c6058499c8a43138236340d78d7c994b19745a7853786b24d8a19dc33b0cba2d3c1b48c26867714840928761031a168428e87611b42349c6f6803501de10dc039833b0a6d1d8629086930c86191c3b084eb1b42376c6f381711af216bc6fb93f303b2168c38b86f51ea206b44db942b0892147a4dbc6590cba339c09489b713ba14cc65247619b4251143b0944b2881331e32d865d14b6331c1258b4e8ec336846d994490856376c0b88d7927e61ba43b085372897168c6fb54498cb6012c12c823304ae511e71b90ef056d51162909430a887092454a54418cb619746678a5f04962d4a10dd3eb043550fe6f38059286550f61158269858209a2652cca5025226c24efc48107f9275632d865913aa277a9cfc1e1273d50ee5b0943986de321aa1bc0f327e1332e236886c93a319645b586590cba332c09489d0a86b101447e4fe199ae3f8467d4cb18a6650d2653ccb11fc2329aa1ac535199d50ce32d865d0d8d50c634985ae93ab196c32e89c50a622752a17c6430c8e01a4036851ea85b1a4c31991b30b5d446650381291259317e349911897172e2c1b48c5e8e4b1a4c32380d527b6167a1bfc6e706621c941bf542b8cba27345b081291989238e32e88e30fd204a442154298cfa0d5a2f0c6690bc1509e7198c5b0c5924467c98f1506623f323c7c6070f1e2442a12c0a50575172e17485caa84719741de5421a6ea00baa0fd1bf234944c600b9130a7cb15ec1f684fea71b4e340174f8d894a4f920a2c2610289237e7c688df1c5d3e367c6828104fe3dda7c6cf6f05063e32569c9e905ee2b4a8c2c23123095076269941b8cfe056c28f48758cba21d2a0cc66320b14f5602393d4959b11cc1518acca8272ae4546824b13c5) (ReplayFast.packedGroup 6 0x197423340c186060c2406080ef01ce363486a8d30818350bc0b4865b0cba0c0c184829b018236bc6f190d5055601646a08ed1097741ec1b140c182d2054432e829b033a1c4c0608d971a761e840d681b91196356a060c2ab1da21a4c32d865d053601641fe846d091203041b18d308183196c02c8259003e19741558ed107fa11b40a8829b0c42368c46583631a5600d403986bd0ea212ec6a380c11a5e41042ab88569b470a6c0d687a11a89351e31084bb1a7f123c4efc1ed0f711c4e32e8d8d1b5234cc3d081ad0372353c380c057027d119e1d989de833b0ac46d9416986060c2414d8621078a00e488a8701056236bc21d80730d6e1af43a78169122e36b20b4c2b100e61acc3758daf055a368c0a8865d0c421d4424e816908ce11b43d280af097604fc70984951a9e35f46da87130d360d946d341698aae15a46be81d70cba01cc42b86b30d72353c37586f7009e04fc0d68f51033a36c408781691ad51c0614d83090606445401c83c502a21a4c32e8621091a1c046a08d3308760aac76880730d7a1d446a384a5122e34fc23185570ad234bc0e781d710ae232c695491788de245a6a3cd47092a4c5c25d846f1a7d1c060a8829b285e00e498087011b5d4c0601c865d00e61e8435a81ad03721b04465916d1ac1445601c8d8d1b3a435421d8d310e031c048b64f399a92390c6964ccb94160da451447b98cb60c2c10e9115011a3ce2380d3fb0d85054632d865906121884521815128860444089870106c205e40c0832b0f7236c46b58d7d1b1a44b437490470ea21ae46d780ef0cb6197421f85a32602332c26047b9a8861c040bc8151288a197432d944110da005401583fb0d26510c32c83090e0206040bc85af085611b41b0832b0222054408486210f72502c67d86b30d7a1b7c3a8814b1ad235d42d184c0a8830544380944302f25114a208de6a88b03cc0778d9ca8830c2432c870106c20caca21818102f204440a881090d261ee421e940b0d661b7c2d78cfb029635e23dcc3090cb21c041b0832b28860604089811102a23624a178d770f72502a3c9cd79225a362a380c1510e0203cc6eb4701a88604446b7815106120c2c32d8a431b4a00dc380801d00460874a208d93091e01bc084802b002a196432e86210326375ca2683fb1ba2511421d86b30d7a1b7c3a88793097e14242d08554a883123c310813102f6089c6ec85a12882375a380d4430222044c6c0865b148636940a88029060607cc6b786430c920d446e782751b6e09fc1158700a8a7411c35c9451a85e01caa27d3f50c5551360a88037091e01bc01580150cb61974310842b289a01cc35e8751097611b466a544d894618aaa22d42f281502fe19580bf017607847068ddd067e36f2796c6591e5937a601a8119288237a42858d74a88303cc21f84bf220201caa14cda51aae4d8e67d81189a3f347c67d8d6b0a1636aa67dc6590cba33ec9b185230a562d729b1ccfb0cb25114a204cfb8cb619649b194410a4e33ec1258a7ca6c7196c32c865d0a4614ac2c44d1f8cb604640ac8d4f1ac235342d186e482a30c2c00a8d1f01020c2400e8023060618ac9b1861301c605440ea85db085604246fb833b1af20cac0a386e90e7650a42f68ded09261044206850b075637e42268de6a853190c324864728520d4c0f5817d02454d8e1848303061618ac00e80230052190c32482770676054c8a583569a3f348c68f801d004646ca68fd3631a220c24a25832b0616042431094430222044c6868d0f03ba051c37487511a3d512e32c83611a35347e0988d1f01ee13042d18d250302346a68fc02b002a196c32e846d07fa02d468f84751a11510e1859442a88b149c5c05443803a008c3248647207e07c40f68122a87f1c3425d4d9b88e206e46cd543b8cb6197415c8ed1258150e6907920d05710cee32c833a9da300b400c8ed0a30346040a6542f9bee4d8e9b18439087637e4693942b8312376a9b1c42b26c638dc28693f19bce4dee0299432a6c710ac349865b0cba0c0c6f383f526c6122415c83b307f6005c14c53638d26196c32e83f500b212241d983faa60303cca0593f11b514b263698009001a102a938cf791f2609fc728522fa65e095a51dc9fb13ca28ea914c37306ce260a638cc7106de2cd2881d1190c65066e08786c30d7e1b1438b86eb0dee44b4881819aa23b10d42168e5ca233040c2b2c04d010111fe23f856525a139fe1b38369106923b62bc82192235205e06980c7011a024418a82b68f9f205c1bb87ce902f205c3eb48e791ce149c29888f891cf239c29588ec8b5312c42d444ef898a149c277481786f2205a36ec6dd1cfd1f3e1ba87ce891715ec1f6848aa1f30f9c6f04e998af63a6285fc45d245e1562857c093011a0f942434e9da452414274bc2c90d4d39de76b8254913702340118013011e04fc0bc81ce90e7193c32985f08fc721cc44d8e770fc539f60da8e968dab1b5473e4e6ba49a062490e4cdf8362080266bc4fb07f533561fe845299a300b40158324998f04cc0aa853f032133162be91a281b30ae415d80d92229248e4a98dff124532a69649224970f085c09c91de95bb0fcc8574a77857227b607f80b493a3196c65449b78d26447247ec3d324491436693850d1bed238e87587828d6310d421d86b08fdb024404682b710311d863db88188d63)) (q (ReplayFast.packedGroup 6 0x59c3608d0b1c864d8c68482b11a2501de000816502e2355c0fa8001061205940b9943102e201cc1818dd903ea1a4c174829b26c6369486a82ab03a634e46e080e90372390c01d829113aa1b0c37f909b0e0a3a22000c29b00ee0d8c00080bf031235bc8c1817f0312355a05fc1891a7100061b180bf00ee0544184829b0c420ee4000819d0dce34f46b991831ab91b9e07b83410e9e1d3438b86c11e7216160ec850b0299000632e817d009204fc0d68d391ade374c6eb81d90b46000474743b98c861924796821102fa0d4a1b1c0bf00ee01cc321864906120a6c310944b1a1a3484684835303b203a48c18d0b03023494285814d0dd21d4469183418926168c21984be817f01dc03986930c86192432c865d06160c2414d806d017e0d841ab83411a1a34248c18d0b113603021a0c6490c860c2432c8077017e0d841ab817d03120a6c10881f50d26074c32c865d0b5e06742d183411a5a35240dc81191386149c4ee434183ea1a4c2d78d6500da196c185829b26c6460c6998f2b018108466a18d772306358a0cecd411ac2460c6ba40bf83ea01cc34986430c920c2c184829b06a6512c69c8d6f2306355c024817f0102376488d84491bae12346e885a308ea2f0203bc6430c920c2403b80bf0c92190c32c830906c20d5c185819c837f01b40468693008e38dc0be8449005e50541dc84850f750676036808d0183452c3154077855a01cc18480c11a4e37146bc8df71bda05f404482c703b203dc24980771ac903063218649017f0d4c19d407782161a9a039c07701de376c184865906c206741a0833f065601cc15680c102a250bca0586b30dbe42a405f827f2136371205fc65d1ada1e548968d511afe070423340779bb60c2432c8361033a0cfc05f832b00e60ab406080371b22363c13f909b21521acc03b419d817e36846ed819d02ea35e46ed819d0302359407780c1061219646ed8361065600dca298794833b01cc1568dc500e601bc32c83091bb602fc06082ad06c206740df818d0cba054423381c106560a6c116836301de08421b1cd951ad2078c6bd421180e619641848ddb017e03041568361033a06fc6ef80c1045a01cc03786590612376c05f818d0cba054423381c106c20cac14d82111aee36240f1c1e322590846060822d00e601bc05f818d0cba054423381c1006e0a6c1088d67051e1c2c35b94508423076c039806f0cb20c246ed80bf031a19740a88467038206b41b0832b042239a437a87170f2508460ed80c1061219646ed8361065600dc2d08cfb28a605320dfc32b02ce0d0c6a68d531ab2354407782c91c19067605f83090cb2376c1b0832b00e60ab4060806f0d2604940c68343033a16bc9b1419d9b3e370c6de80ef058e383205fc3090cb2376c1b0832b00e60ab404680c102a2190c324830b053618840bc818702da06742d08211043206fc1b183572222123c2508de91aee02fc6ee8df5021603cc6e183a981123a5a1b1c65d067e351c3e6858d1c8d06fe6a98d49037e22346a541bf845a0cac89686e10dce42dc381828f075106766ed8659061205b40c3817906c20cac03982ad01820c2c14d819d1ac6354c6a48cfb045a0d8c0d681bf1a9644b437786e706ca1c0c1d4cd59067e45846a84363925e3e5c0ea81e51a9605346ac81e38dc242dc147419d9bb61964184816d030e0d841958073055a030401b805f06160a6c9b18dc31aee0224116810b017e051c37090b70d4206744978f9703ca36241478ddc833b0ea432d865d015602c41fe8de507560eb46f5928b1be101dea17807680e7030401b824302a20c2c18482b9285e161407980730d661b7c0f18d390cb20d841b1832b1a5606740c381751a621e54696419d86c634ac3498d43023233ec2d782190cb20d84195816d033a34b48968d2e86c719641b0832b0d2606040b381791a8634b42d78d871a61078e2c280f3285e030401b80730d6a1b0414d836322da11b4238871306120c2ca17829b0f4206b42c280f3018200dc03986b50d8245b41b186b30dbe090c15c81510d26196432e83610656078c6af813f0302059c0bc80570b5e365c6f28d711b0f33ec6c1c1d90299357ea17829b0b0a03cc1b1847108da030401b80730d6a1b048b68d5b1c7a357a0f1c1ad08da06e40da81e31b3638f46cb41e38122196c32e8187033a360c6c483f5023233ec819942c833b024490281e31f2e06740d247139ba238f46ea4585a85e054432e829b0b0a361c09f801900ae3514073836308da1c4a6c3c1ad0f4235022c2cd61285e030412182b902a20c2c184829b0b09351e13f8dbe90af142c08c4585812235043d081ad037206d46ce8d87240a078c0d28f971bae067632186490cb20d840b683570b0a4442060d42f018206746a244bb80b20ff2060c857033a03041558ed1053612ec6a384751bcd351e0798362897703cc32d865d00b212ea42bc19d01820aac768865b0cba0a6c42b943b00b210ac1fe846d1a8234ee073836290af50bc0ce8d410536039c1b1819d1a8211b40ce80c105563b44389d3171bde11cc6f140c19b5e06746998033285e039c18480730d7a1d4414d87a1035a0d8c23680c10cb61974185862108e211d46d68da907661c4c1fe8dab00ae124c6a784bf036a16847cb8d7c8e2701b40ce82b9012246cc0604467809e04fa0b4c0530cb6) (ReplayFast.packedGroup 6 0x2d602780b49a1f0eec2124d0b8a8a429a63fcc7f1a16388413f8f4e9a170a0c13e8e1e98ff3d2c70e82811e912ece258862487830f04234468f9f463e1413f8e728ce7154c339868e850f1a14863828695570f4c2e443659f9a3eac1b28f3c93bf106c92749dd876611aa4eac5750b5d24be4978bf49137162c44d492f86da267a44dc663186a0da45af42a381261274892429d85463acc753829d1d5d2236326865506a1215e0ac843b1cc5209e22e93051d051c1603587048f9b0f9c8e385028f87149c94747b9a1661e4e1e287a48e9f04c48ef474b86d62c1a392c0ff00a202dc81490b885471c947d282a31eed1c96153829f1ee11c4e118920d04ae4cb4894448189022982385c0cd04e91c16118835488cf14ac2988c7e85a70ec42104239807210ec11c42ab85a60aaa135c2db212a0ae2031c26b006e119a005c23d04ed002624981d90866142c004800b2591002621981d90a160022002c2810dda001403146fb8bd217bc32b45eb8bce17aa37cc67d04e217ca377c49505a21b3a376c2810fd50026004840a8dcf428403c42ab85560c4a0f7c4a3085105860f781608dcb07841b846a181ee16141a087510dd1130603583490cae0edc08e901909c912fe17184a30c3d10361d7840c891f188c3a544678df601d21dcc0670206038a1b8c08905921b3a1b1c0630df601e21aac3b723d10a460678080847303cc03a422da4920202108d2af010107962b4904c83c702940e941c18a02110c8e4419da07a18ba0acc1591cb610d47fc4159885a10c47364157992214c4641415180e60dac1b88afa82573a2c41340c1a71646ea05fc4cb217d01ce1b7837506d22aaa023c0ed08e21244a1f8098800301cc00080471a2203040bc818702da342c6928d0d0232142c690806d017d03060398d1b008f000432c830901820d846c98047030a3cb2023c3090cb203041b080011b2605ac6b780471aae019c08c850b1ba602fe0f380be8183011c03380010c8619240608183031205c46a68d9f1ad20a4408c850b06ae36640f980be818300046c980c1030a3762060c0471aae00046c98067023205ac0008d930c8619246b783510a1607946e980bf89421ee203ecdb11ad636ac42b8d4e808f00040be81771b25000603981510cb2197418583090c42000419583612896011c0248165010204fc0bf8d6f085606b479681d91bae03dc2d18f510df21d441a084bf0982374c248846d25163752023c3090cb2000419583611aae0a6c0238d391c861b1437b81b900e6512c0fa86930cb618846eb807d1ade05cc79685af025650a47a8850903aa3c2a03ece430d921d4436286f70d861c5c0dc803b01d219641b0865d03b24fcc7478f510a1216847968555089611342158dd31ba2124c8a9404786121964000832b06c2355c039944b00ce07d4349830b055a0ac471b80471b82369488d8089045a4d8c0208f2d02e6112c2268d6f02ae375c6e98dd100c207640858dcf01ee124c1d582c9214900060fa807306120a6c000806b017e0304a258d231a1a03dc0ec807d0316342c19f918302161e5468e8d090dc20ab415890b71a2e344c11683a9051e123c4ef8d0e80fb0c2403980c1017e3434691944b00fa000403581510c861924185830303020d440ac81c1287209dc0ce802d091e108c2a28428838309c4a2741598c86192405f830900e60304a25807d03020d446868d23000201ac0a8830b1a42124c0ce943904e2056402a917c82b3000418480730182512ca1c827102b106fe0d887bc833b076407b865d011a0ab423381c11a2e343c044810f0d4e0b2c8a58d28818301f40bf8001018201f40c480bf033a0b6c8688d6f1b4a355c15c8dc1045201840858795008238dc04486e1089611343508dd3075637420cec001018201f40c480bf00d6190c324830b06060d440ab8017008e09dc0acc19d0571055e0fa86930102446c2a2862b229607cc39240c18096059a05fc07d00e605cc0ab407d83ea1a4c2d78159017e000406081651bb206fc03e8167285106fe32c865d253e2eca060c1f50d2616bc0ac80bf0002054432186490cba0c2c184818f009204fc0b38fa9037e0ab40e080c106a23cb46eb8dc11b02373c2d18365173d030603580c0837f059ca1c82b9047206769e3862a817f07d405f819282b300040fa807302a21a4c32d86430cb2191c184836106860cfc0ce8d0d1a4a063468e91851a2606fca1c82710b5e348ca278cfb0b46147c3728158837f197414d82ad08ce345c0e0822d03c6343a0cec17d00020c2432c8361068608446a481d9067e35646b1806b03ea05443218647061635840ce85090a3e053425086e10e2e1ee485b86ed0dea07b47a88d4b0362043c69582ad008e06fc6a9822906a908460be8659061200041b0833f068601ac0fa829b052235dc1088ddd03b2042c3ca82ad05621b846e18db1216e08b41478d891bea03dc69f83a8852305f4184865906c20d0c08c8509033b1a4c32c865d0b5e328c03e81671a3e18ac03bc4a300ed059e32d912280ef4fd42f6802d0851000603986430c921964184829b000234546db836102fa05c41ab8d511ada460c69a87c30c550006039800100ee02fc0abc1751a3502fe034830900e6512c0ab87b9091e056c0fa86590cba0a6c3108d252862328c2158d2301ee168c25f8d1b0e9a))) (q (q (ReplayFast.packedGroup 6 0x336e1b6836912d133266648d0319e2148c66d46e78dce052255fc075171a00d4740494b957e0db44a54e7380d600bc13b827509c64792736c49f2712490427185ea9c37024470d4bdd976e2f742038bd29cd311bc2ff4acd9fbe3af47d58fd51ef220145664e639e42168c78f470b8e160202730c0670092508249bc37706ea24da72dc1310395231e7f388c71f2539664cb836b1299123e24a848e835706ac0e54e578396074c2b993aa835749140d54de99bd24f244444e3d8c9e194c2f94e3587164fa2710d3e50ca246ba70fc1ed034d1c461628e350e21387625886289c2f14c48364e1382021b42706d23f2712397a6fec01328091ea607687a89be3090c2eb4def86c2063a6f4cde90ba504fe008801d00ce04fa6f5c79d11dd37a68d082530bb137769e493188183034c9c580c09bb32b8c4b58129173104fe09f8190818319fc85580c09b87039c89c47a988e21ea26e0c4d323951ea624887a89b6f048c2e040e981d202726dac3150565366e60a85311835364632983232631363e90788de93370ddc4cd4d738c9e192432a93f6932b3e6c1b48377132935c6329864f0caa482c8698edd0be515ae89b856a9a2b34546b4cb0306da256a68ac37706d22622253c6630996129a687c133027600ba4d3c1d7134d342e33d8d0a801303dc004434181ee0d02468c49711a10fa62a583e8827b191409e467386ba19ca25fc5ed097d0846081821082a30a6c0a84cdf81ce4a8a5c7c30905692e360198ee896fb14fca0e41e98a7646e20e2c1c51a2906ae0f481aa96e7019c9f74b6786464e4225ac06109692d6609c925c969315dc88d4b37a0861222586c0fd230d2a8602a9076934f03a466f496584f209dc19582bd0d4d1c961588724920f15dc2d748578c9a241a0acc85702b210dc219842f1cb1215e42b8965087a10e473049659fe610fc72b485790ae3fd2404c8091fad04f632586531a1d04d609e81350b81217e170827a8f5f16cc2938d708ee30f4c298941e8e4714d4965876f0ee21dec3d7925b20f914462a591b4872b0e5487f44cfa2ee1a22021c04321b512de3568bb2836f15f48394043896e2d240db8b7d134e2e3425884cf00862e3c3368d6916ce16943b7875523b2470c5ac855320a62cda267c043171e19b493d44b780862e3c32c8b0d20522592021c4cf0086191c25b906b1691133e6b48b670cc606dc5be852b16e612dc5a486830f5a1ed43b28775202e41c42d3845b154206cc64c8964896f06dc5be89a7171a12c442f404390be1c8c6b48b670cc606dc5be852b0d061ed43ba85a7036e2df46b48b670a56269c5c686630d061eb43aa84b3166e152c5ac9051098a421402187ab0eb612dc1c88511099e07640dd909c8e4735a45b38663036e2df429589a7171a1c8c5a484b120b1217e0db8b7d1ad22d9c42ec52b28311c8e6b48b670cc606dc5be852b0d061eb43da87650eea363c59b872316b21314842812510ba2dcc2d3907103ea065c0d7908d12c921760db8b7d1ad22d9c29586630d061eb43aa8d731b1e2cdc3918b5920a20f1442e885f0ae21a54321869d0b2e4f8c8408ec49b1f269c5c681b716fa35a45b38663210d35ce6b48b670cc606dc5be852b134e2e343028d8f166e12cc6b94d8f9ad22d9c1c881b716fa3b140d6832d1b3535a66b48d8f036e2df42988d909b1f38ac5c78db51b1e25942c98b73154206dc5be80b128464b4c5ac41458cd205126dacb491b2206dc5be89a7171a36b625890570d1136ae18686329b4718446c24d9b825a2d626ccd0cb1bf9365e2be8de09b2b0e141d04d919c562e3a6c7c1ad1d8936263378b23249e23ec1718e009ae335c48284d87a0e206cc2d3412d898a198c298868728021eb43d587b50eaa1d6c3ba84ef20a2144426785a50086076409680f70db643a26c0c459220a115a26ac4d506590fa609d83e90a05269e8cd8aa0836f361c6c081b7171e4d444d34d87836e19b45c74d81836e475c5c74d7fa3161a0a5c1c549088506de762858716e6162c5b384cb0cc62a8434287ad0eca156c0cb81b716b215d42c6858f10ba217c86d93eb043e0e940e780a527c506de6bf8b490b0e2dcc2c58b670996198c29386870f5a1d543b2906d0f86156c5c181b70cb6476c4b24d7f8b0e2dcc2c58b670996198c2bb90210cba196c5ac8b830a4e1a1c3d68765237e4c742ac4d7ba3ee1a126bac4c720da156c0929342961b0db45864d739c2e1a0a6b8d2570b9135b61c5923e9ad32d648378ec49acf02a4230485790ae4002550d0e11541358633d851e9abf170c14c4d5d82360c926acc3e50ba5355e8d986329aa715ec27f4cd780ae335a6a8c5bb258d353666883ba80170d441a982e100152b061b48ac08f330c6c3d1475d8f321d742f043d7807e0f5c7cc809a9a970d749084d498a564ada6a3c52b1bf9350e12b90fb04b134fe83483609a7b0da45164d31a6d22e42697cc111a5b0da459c420183b20802695c1d9217534a6329832306424c62690c59d207929461f285d8948b0e8c1d089dd9f1a1a7224ec49d13b91f1e3e38a4514a1347e1dd84209a3b00a4016930323560fea523cb3316520f4c5954a45948a1f1c1e68a468f8f1f1c5224d17891a15c423584868dc708bc371828e998f104c33f84d30cba0fa4224938b198e32bc11e802e834b044c0d24d1581fa) (ReplayFast.packedGroup 6 0x11e0238231021f012c12c85bb1f1d030e3288db6817b149c2988a68813f08c43fe825881072a244fa82f51481011e05e80471e3e05c47f14047809608c412c90d307ce0f6c11881472712176c023810f0856112404f80bd0186124c08b808f011a020c7658f1d1e223c3c7838e85081a03e401d829f036a0abc39a40838096008c1718e0104624e242ed816702d650440b8815b069217ac27285571f56052c7aa8fc51f7a03dc1648082829703e415f8fdf01070234041808f0926019420687350e6e1d0436788d108e23afc0ef8e94822f0f6c0a382e31c0208c49c485e7008e043c22480bd0186012c0b380671112045c08e8e28822f4e242f385db092601942158f1d1e223c3c08b808b081a03e415f8f070e6e1b3c0ef869b1e2d051e023810f017a113402581670462019c31881471da2483c13b80d304b219cc2e883e711124df40a98f211e3a3c447918f0f0bfa188c6838cef0a4e33620a3c2311236112402582590ba219d42f8410f8462012c087814b04ea038412c83b3028d052e1d9823100963b4413b80e104b2051e1f28464821f0ecc025806704624e94049816705c638049c58e6d07ca3ba2023c2310096019c906909505aa096476883db07ca0b0c025844d017a051c0a59095013e08c412c83e707ca0f6c389829b241a3b442f3867305620b54224816700ce011c31087cb021e0e74111839b02d622347428f1d1c52358423888e711c1011e2158067050e05ac7658e851e3a045c01d8f07036a011a143c42b1dde3a947af811700763ccc023414b9ec605ac7904147a12a027c9068ed103ea1844087d09505aa1f2c1ac8fbf28220e8a061cf1b02e23f6a05ec09f089a11242158231018602f416d909504ea425c48d82e3021e3d740c18fda821f176c03081470926052c143850b08221cdc1518ef71df2043c77e42a3a73e3d6c0c18fcc850f3d8c0c18fe48297124c37487170e760a1c2858410828f3c048068fef201e142c2dc40bd813e1134224842b0096059c1188067065602f4780900d2006142c2fc82590dd20f6c1f2873b1022402404993a51b2239b43fe8e2504ed02f6195844d089210ac118804b00ce02f425e920f04ee3d9c9c480d301c209641ed83e5111211940848147200e3f0c7d78feb092a03e40f083a8828f0a8c0a581470a1607847f842a38926018437487170e760a1c28588111f663f140878fec850f01847e48fb71fe2043e07c86e4817b030c226842b00ce176c139810f09260a1c374873b017a10442858f6302020a8a143ced10bce0cac04f844d0096059c1188067225a096414385f90a16045c7a34287822e3b7a087ced10bce09cc2ed832b0186027c22684490856012c0b3823100ce3d7477f8101030609641ed83e5021e045c7a182c303ba44b4374873b050d0b0e049849f08c6364473942878216019c252869b03ce463c17f80ed1d85045e1ed808f11120484714410f8cfa05040488d9122960d42061d0d308561124226810f050e0cac0fa8141013e08c402581172412176c76880c304b2063c1ac83db07ca427c3e586210c2611941618f030d423bfa161c0f703b2042c3ca904905fd030e2158449089a043c14381172412176c19580f703b207d40a0809f0096019c0c7909f0586042c3ca86e90e76030c17fc0bd1f5e3fac7ff8491075102f624980bc822f10ac224844d021e0a1c19580f703b207d40a0809f0096019c15e82e305c20b5464582c30186045c085900b200a3edc7f8849707510a1e07b81d900c208c416d909504ea425c48d80cd057a0b8c2ed8c8b022e40147db8ff12022124c04483930c461bbc17f873705360a7c05e84811d8d045e07b81d900c2168c0048faf1fd6401c0448393092a4264426410f83b2027c226844904623c0480690030216142c08782db212a09d47da8fc7057a0b8c04480f50da61264807410f88561124801844d201a142c04f8f011dda1ba439d8811201207d40a0804b00ce030e11893a50646059c12c818f0ba20f941a2865709c64b4204fc09f02fa3f8a04fc09f022604247968bab03b20a1c195844d089208c402581470e2e1bd406190051e86168c7a889a7035a3b0c07d80b507ca0962061c10903b203dc0898323009608c42498117241e3cdc4b2409f80ce08c446a8bab050e0cac796844d089210ac0258f0b011e034c90485db013e400c80484970b09027e04f8083011e05f45d5828706563cb4226844901ee043c7ed409f81a648242ed80d1011a02440478bab050e0cac796844d089210ac06185852006027c14d88ea8b0b02f439c90470b0a44b47a340bd88221034285900a813f02f47d78ec31ffe3d0c164847103623fac3de809e821f076424980090d4e043c7a34c8b99163f0a08bc11723ca09625d5c16502fa3c52143cf2d02ee1134224842b0462090c12f806f00ce0b6c84a8275212e246c0b28cd3057a0b8c0be839f25aa342c1438f231e3e3c6c78b8e631e223c3c24a80f70c4601940ed808920550a1e7ed8bab19160a1c2858fe499173f1c0048fc897573fbc0048ff0850f0e4c51b8c8b17560a1a796c17702fa3d62785c88904b13b467688ee885873bf47818f011dfe3be416180089dd3012c8914ed18ffa11248944eb3a49a148470c4e978b6e181c85f4e8b91961c042eb4d038906461a678c05104b1266e949836f1335)) (q (ReplayFast.packedGroup 6 0x4e54293858b180d01b6602806b86d22caa034cc0306d22ca2033c36916650176655934f196900d61c288c480430f746a9401fa5de1a0a008c83100220d7c90e8010803b00dc695401180221fe43f94011810a138c01a801d0ade164c035801110620d642b98803083e1a1c3d687550192007c1e2856b0fcd007e036806708a50076271801110620d6402e803511620e4400f801d10c620f441188470a62406c3d687b50eaa1dd470b90e7078a00842a28843219e169c0d7812c804301b40338450803f01b403392510a96035c27e8454803b1c9c01a801d06d222741bb857f0fb5007641884e300220d64458801d10fe23a4332853120b212c448083752336206a00ec831006a138c2368581042e00441ac805d0d2622c4010801d003e01a4272806b064a195c2d88369114221a49a388a680d301a40338545031a04941b488a110d214c40b1401189c601740089251106201a42a284e1042e04fa008c03509c61774418924b1162107c06d86870f6a1dd4101854b23a620c4925841f0d0e1eb43aa806900ce00440c58573024a136c2c2420380d2019c8e9819281b722c403480670a4214ac0c9850f1085035e06d80d72382167a01ac851006900460348067003a004444140c98fd20ddc421406b921650d201ac0350406102201ac831042e1774036806727da138c18e84050aea06040e980350b7220c40e98207019201ac0338011016e146c1cb88de8a37081c5288695102a369a01ac83103a6081c0d6842b0722019c2dc91a30d2a146c40a81db1a9e344c01a94088b7301b40338021002202c434a865b19a915d634a806b00ce004400f917d1a4a36f413f8db0863b138c2ba88b100d2019c27081930316148409285dd0d1216e43d688790eaa0c722dcd01b0f5a1d5418e8585903a20f218ed1d1063915d63fd8830881310243e942078022007c8be869484070db41bb88288177081c05d82028ad7242c82844dba0da136a28dc06b00ce3d34713827f1ea5141e85486b30dd914162958d9889eb02c415d44e38a9e4ffa270c06900ce15140c944db89de23d2042c085112d13063328d7a897316cc98a4499898a2412240c6070c49118e1418e3888c3251c9558a9c883f198c332887c85fb0bf4737880720051046329864f0caa17d49988872881b0b746b942fd85fa447473244018802300c2588c10880312b42598c22876715f428343a98c0e39a431243518cba4dd427a8aa08693098497e43458b7e08c42ea43379a424f8c8ba42f5959e2b5c2938ad0842311c43c1410f8422043a159c337080108ee11d81b503623baa11dce81035e3a82108c5ed0c55043e11d821104e6043c0818ef1062602040098049056612840c2806727d60e0c1d142b38476019c250842127d6056c107818e847b15b42ba84e4821f027c11e810f1c6e410c24385ed04760acc3068acc856738dc04f82ba847b027c08785ed047638dc20f823d0576183211ec2b31a2e4a2c566422d9d7a06e47ac42118476084411683a1047608441708275002e020408083a6845b08441168e37013e0b6c087823b08420a74159823d0e1601247dd85171df63f548db8fe509d62b4c561423d813e043c11d822d08420cec2f682111c6e0b6c15985ef047a136c8268487159908b607080cf045908ee11d851b227d0a461b48ab084770a4411d8017002a1bec19e8324852308ec00a8e37030605f404f810f261a1a4c0e9829105ea0ae40d48d651d3613346d942f59c6e0b6c1ac860d013e0aec0008ef085231a4c2b5848d251508ee0c4817d00ce020406380cf0842142411d802909be1c2c9c582f4847706240be8081019e108428480c700ce00bc11d829105eb1bec6b281191bf10a4628d8420821f027c02684490762043c04080cf02fa062421182f50841043e22483b10f3a11240878211009a027c03382910762052c2f785ed28661084269853f05ea04cc11e802f274a024404682b3053a201440f42f582961f1447d83f8829723ec1fd410f809a112404083b108920134a198067018e033c9c58423084209c42f482be813f019c025823102ce011c040870b018e03340679209013e17a408783b127160afc21041179ffa4014216900c813f052c033804b0462059c023870b0102031c0669209013e179c087867d068a095414d81170656384c71b817d03123c847b18ec723063c0a0a5c231008e012c04080cd2412027c087806702ce1c2c063867d0bce0d140a58e131eb2012c12a829b065638dc78a91831d79052e0a5817f1df5052e7f28117808e012c040809f019a48242f382310e1619f40638e1302ce019c2908259021e0d1417a8349022e052c714833d06464f4c348818f0e02476c651434980ce012c1188167008e1c2c04080c70a420334904867d013e179c0678e13021e0d1417a825904aa032c71b8349076e195c7309019076a063c1ae846119450d26290833d27160c8c348818f27a6232c1068ca2868b0d240ad814b0981027e118804b008e1c2c04080cd013e482217fc0872161011e023891b04624e247b3923e85eb19fc28f88ef0caa0afa178cd0519d633e47418cc285930bc417b8ae0813b124423884b90e1a0272161d0190a090afe98f938c855f12f49c48630854723bc7c7429f9a1e140a143c6631a91052e32b811789c6045a0a3cd0b09ba48b208bc4e1005d) (ReplayFast.packedGroup 6 0x4ef45474bb586f22eae1b68a8c93bf152c8e2467b8cf6277a5cac37525592cee331866517ad2cce0aa88e891eb23d415a4afd89ea0aec0558e309547286c51c40fd81fa0ada23cc45d08f127764ee8aa295c32bdc1b48ba695a716ec96c4aa395460dac5874ad188ba0a3404b8eac948330041fb494b929629041bc89668c6313843184ab986d20dd455c417b82f606041d14acf8b1a038a566c3df0ba52b0e07f80b490ff483c43f434f8cf20d3a55dc5e727c10d3e1ac834e955b08540e94aa18b76493c1d892da94d307c41ab4a5f8ca616fc706490189be2402523c38b0c3248fa522d12911170f844454a4186ea252a51cca9f06d62c2a50dc37506d22aea4f1cb4b008611745ba49dd86ea467a4eac6870f5a1d5438c920306511c1672f937d0e09270e1f385d8936703740658312928f34f4507487f928e09da05ec0bd10fd011e02385d6911716ec1f9888a936317bc2e949ad87ce4b7a4d3ca3906de281a4cccb73130715ac22949318a8a24c24b2cb1906ce2c0a4a3c2d5056924ee0be8458924b309c2958c2a8c2b19f430a82730be5242e9d98b1888cf119c6438527190106469ba8190920b4a244e141ef83de18aa24dd07f00a2126c24349018cfe4f6247ad29b056d23ae32988ea8aeb17641ef857491d74cbc2ea48e98b7a37aa46ac2d5280d23461b3836f161115b62b686949163087431940b7802a02da453c54904462752450c8a106d20dd44f148a193f20dac4f0489d80a6074a44bc2d70c591406280802e9117197420285f8808f011c2294889878a4142441d34b199d21fe52d852b14bd21f61b38b0090f301cc976487380a2072a434c2b519e20ada431c00121451406794850090a312946c2403586b200d2423c54f239d09c61388c848c3b187430d80e2903f0e1440f484386e60ddc58f43838706038a306c4dd0c1920f639092fc8a7314e46e04831816215fc0e74829905224923bbc4cb0eed20a61bb89fc8813163420448238ef63a2202ec05d1d3d207e33c83590d9d2076770869c9037033481748158b36038a408c39b0ddd20361b48a1a88e711cc406847108de3ad2406cfd108ea3ada239ceb91fba11cc7e9480790321772401c1d9007250223fdd2eb0d391fe62ce908e80bb508c02e47f3870e08323f4cc0107f11f9e97b8b308fb70ad415c87d381fe0c523dfccd11a3d1ef62be8b83027208642b381cc8f5f163c39393e10b951e561bb896c8eff0ddc4d843378b360cda393c58d09c11c4e1bb89ac86a30d441bb837915210d464aa8375127501a62bc8068817303fc05c401180220d42161c01105851c360088e1a8e1700449f340c38022030a15fc011057d0a7e008829e828f00440a3470180222a82377c01113b91ba60088d0e8dcb00446f440c180220302369c0111bb904d600881348d9f004452246af8022355a350c011198d19ce0088d288c27004468e45c180221702306c0110d5d0cde008833686ab00441aa419d8022067210dc011043517e60088e288bdf00448d045e98022317a2f3c01127d5177600893e28b97004481e4215802208522dcc01127491616008938a841b00441064575802246aa2b5c0111111154600892008a3700448f6450f8022391a10ec011043913f6008918e89c700448a544e18022417a26dc011207d038e00880e2805f004401744058022406218ec5512499081e914899906ee2c4a034c01126ad017602e84e080cf2cd41bb89b280bb01a402e8573225d017618e820709b60174202806689b7136c270c2070639136e034859300d20c742c38ca30aaa15cc1fa86951bca0da4523406b80d6319a0b1c3d30f5d01ae3e18c6a80cf058c18e405d80ce494c02e406780ba0c74034865906ce0db4461899880bb0c7459d831d1a5a0174033831d00d2138c751859319460da40358b3109b60e146c286052352138226dcbb50d06081c0b187ad0f2646fa02ec05d00d60c7202ec3f509c6136c6508cb700ba32cc2588ffa89b7138c033831d09b60da467344db86d2136a271c58700d1136e0648b2880cf019c18ec0db063a136c57e8375155a10141bb898289b701a46068c13180a300c2c38c0b272a11561e987710c6a18dc3bf85c8863b304c606806918220c7422a84db172a0e146c285870b2618146059395180e198c270d0c50d0607d43d9880d0749136e602866515fa1a141ba87ad155a1dec1bb89830162161c60592770c7637fc50d4455982630446028c0d00d20fd460183d30b0e164c60593950aaa12c47fc441fa5764692204c0111da6163c10e862f1ace40f2202d0290c8600041eec4f5111608cc16ec2991dba0b7434e431da1c62fb2036c06d02c70dac1b48a9080db2ab41ba8afc80d301b432c80692052058c103c36923a9058e32c902913060ddc57e406d80da3a8c0348207167601a4751820706d22cbc1b6836906d601a42638a9112aa02c40b192771661081e6098c09098e2bf41ba8377155a260c05892771816058e10f858f1d2504fe05882b8810b1ab42e5862680d301a409f93c3010a058c103831d00d604fa18ec45d07a6131c926852121ce1efc3a94207827e080e1b4804282c7019c09fcc0f181a30143bc8c08810b01a403680852786021403383690ef2010a042cc0f181a302460984c7010a4a7206dd2531d45035e014933681934aec8d84085980a))))) (q (q (q (ReplayFast.packedGroup 6 0x267c1b492bd08ba1344165d19526a6464416590e4827f193c76e840d0d3901ae51b832f027e01ac2f183170f860dcc45e852712b51f0e2f18b2b0a4e14cc4768b2c8bc72c842f187e7135a1f0a2f1c5350a5a2d821e0cc050a5a309a1cac219120d0cbe09f839504ca0cba1d4c21916910cbe1ca880f027e01ac1d48a370d020cbc1b085e2865f0f0433286850f5a1d544118b3f1d3a0cba411c37312b6414c4aa43c186e625621d4c13f0a220e5609f806b07820ea41ca8a370cca1a143d9878521b20dcc4af88230966255491589632676247a1d4c3c1101e04fc332806b0d0a1eb43aa836f169e2d4c82883c5225219945a786850f5a1d545a9905106ce2c3c33286850f661e145aa83a90b6e28c25aacb47267627fa1d4c6850f661ab43d6878b075228c65188b7a96a72d8459f8a3116d12d3e5a98b3d14622d6a1e0c073027e28dc1ca806b27924d14340836104f233ac42089a2872b04fc9c78394865f199434287ab0eb61ecc3c28b3d167e2ca41978b46872b04fc0358a37101e3334340836706c22bfc33286850f5a1d545aa8243072a0f149688b4e872b199434287b30e0e44a47ea85d307823f7c237845d16da2dc4502839520252d562ec93a3078a2d3e7ef8cab19410c5e18b8f30946312c441146a58af6468a09fc06b101e28c41b7813f16c6149c5aa413f8cca1a143d6878b0ef616d48599025232a0f140228243169e149c5558b3f0d4a04fc9784b4f8cca16d481290b3008a1a143d6878b232a1a94595cb4f0a5a2cac4768b2198ce2d3c2958b52958b199402e922710f928c6407806b146228dc7d686650d0a1eb43c585b519524adc8ca80450d4b199434287ad0eaa1eac1b988bd0fa21a944ad4a3194622f4a352c4c5079613bc35286aa9463203c332806b0d0a1eb41b792b7048632a41e2878b0b6a0d9c039813f146128de1b7806a90470e548fa480f80d6508c79847c386e633bc295895a8bc7153c7f2406b80d633622adc20719a6210a233c1bb0b5101ae233806b0a2315e48d143178af2086409c85490a2207341d991e307e64b9c9db406b8cca1a143d687650ef6119c10c855b0f860c5c2f1806b23be01ca035d35f0eaa01ac41145e388ce15e410c86650d0a1eb43bd87650ab61f0c18b81cd23c61a042a78dee862f199434287ad0f161d543bd8125062e13bc2da92251d120f4c63b85e315891f0e23386650d0a1eb43bd87650ab6320c33286850f5a1dec7448755146e2c5a2adc57904322e0c09c8549101e130c0e683b3032e0f14912855b191d119e3e1942308ce4e5c48586650d061eb43aa9051098a0f148948bfb098a2c8439d840297f744a418c836908062fea3e1d4230f863202411cc83191231bc8298c7a80d71d543bd8c69104601aa634cc7526b231a2640c66508ce1a0c3d68c81190e324426285b50f322fda3e1c66528461f0c23380730d061eb43c587ff0162320c64484c524ed1f0ea11846717a6199434187ad0eaa1dec74487c3064e0da45f886830f5a1d5420f84ef18ed2b1658c8375158933be1b9929893434a5c4d0473b86321cea675c373123d33664c08ec0946716dc3cc4a319602107c57f49e586ee4a423b8d225078a16d433289e51b2e28c48938b1d162a1dc458b4a31946a107c51949e58b6a2794893935b162927965199359146109264f28a3b04922a3a3e1cb19162a1f0c58b4a3784960c9c51a84ef146d304662b841f18412bee6088b208e770c6c57d470f8e761c3a66ac6071765334e9ac899a902b167440a4bffa2e62c7a197c4c50cca0cba301cbff06de180c59547ffa56e16d465485e384860f1409f432f8b6e100c20385e3065e1ffa253c407094d23a62dd88e888ab14c422a44098b0e1022253c52b094d1be63248d708c27009430946b188561ac20f5c5c30df1069e0f581a6834300ac0d04acd8b7a2b32667c2bb198f437415c448f858a123a0cdc1df0335184e00b8612800b0b04002406384fe018a0e0d3cb0381180e2da92251d124d6491383c504862cf409fc13f0c064dca661d1fd008527067ea8fdb085a3f8a482c9050a6214ac4e04823a44e18dc74643fd80ae0ff23cbc8230f2d32de5ad8369186132d68ba8cb38b361772655d0e720a22d7a148c291152a0dac580429186ea0a42635cb6306de32225ffd26116a92c966358bff164931ae1b3923497f332441b78b7897a723445fc8369163d0c5e64484ef1905064e33d93112611058615883168223064c0888160942f199450b4bcd84462d225dacbb518d624ca5e5cbcb17a62f325e5c5310a562f2a650c45d16a1322e578853115d531ae1b58950927f0ddc49f4c678a62149c5b04b9586ee2e5449a49f9923e0db44fc498f86ee0da44c74bd596fe14c45ad49a58cc619945ea49a3a4660ddc4d2419588364f242dd928d0cf504460ca81110325210e42192a51345317e29d91b698731954327923b1c79304e9df81c90ca2194c0f8812298230da41b78bfa97a7149c5e944118c921042607d3b50b3d303673a8e871cfa3c92604c59d0b9645d2601ca5107ca356431990b90b7a345a441d2a111051ebe34d87ae9677198459d4bed86ea0dac5844bd7898e485a48ecbd7123a0dd448f4bd786ee0de44f04ab9983a30e47418c44954f2a9c1b5836915152a9e553837515c52a7655c8b0906d62a72039c07302a2) (q (ReplayFast.packedGroup 6 0x30cc2918c4080d7254c43e836b00d5254e50f8a27144a115450e492f8eaa208e3b78e188fcf1e04628416180a205823ebcbe717b638645e141638eca058c41187990fce1f5a494c7d71aea29cc52688fd14e101ae4f789e713d201ac4f547d794b6298c5248e8314b91ec65ce8b970f621f5c5d24925924a30b2468c5b711a124966178c310f022e62489ca2b145228745168a1f1446288422e85271225248e90582dc921b0e1c9f44907872e2072479c929138e4cec4b848f18cca0c6c77348e798a6308c62c845518612346303845d096223c2464cba5173e2e5c66a8ba285e70bcc56548bd860618ba43ec663142d210e8c4924e905f2f945e78bdf08aa2f1a411c5b50b6e29fa0b1ca6315022954542816314d5203e6088c2e8f03486c3c0933a901330bc62b8c2118ba058c61e47ff945a28945158a2919aa28723f3c4c714cd1f86262852325391f5e22e89128b671f8434187ad0fae131c20f87a30b66307a3ebcc2d0fae309a3f0cc29186a01ac60c47d789964cfa334c66917b2199c5f446698cd219ac676477788ba1dda3e8c52317a11f0e05e8a7d14da148c53247b9a626300a3afc5cb0c610976813825d0d390ede1db875e8f6331cc5cf479f924a149c2988c368ebb14944e5473f994e32c47f04117822e1cfc7fd84331fed1cfe21c842f20051cee72a8fef086a3faa38aca7705691bfe290911f19450a36410828d11811ade47388f3121a148c47f46ab9f8e3e7413e8f808c1b0eec28f4603a1da099a208c41d082117de1339133087916468bc860d005d10f62c885f7087a10e473745f79cba10fc7fd45c180560fea2cac595095a12cc52b459594f612bc52745919ffa403421d8e708ab701641fc45419ce203c60788f9e89ff43448f583a488c7118c7228e2d05023dd2231cf8b08c63db202bc05707f513d62f6842689d30fd40ac411187360442268c111074503c61408fc880e303c416082fb0e2a1adc37f807087ab20241ea85f71c9913268088fc90c464032207ce511fc610d47ed440d94b2117453a43d59f1210b472443cb8f3e18a21cac2d90c3d0cbe0de847c863f1d745d942cb8bde161473342c3a3ce17042fc41998a6a4e0c82a901c808b011439f400f801e066457283691725081e5cc8b9f174211545cb419986de0d9c5714157811a3e9a093ce37057502662eb86510a05021631d84f0801f003c5fe406b8a4e107a022c2530585003e04c800f008a4e3c798404580e602640078f310cca1ee45e9400f80e6336404c857f2346026403581570332162c33289a117fe16d44d485090d021a1485990250f5a1ecc1e280450ef61d543c58085232a181c4d181fd117a14c491383cb040e151420d859306c2248c4f2892f1fb220bc4fd8e17081e0914093800e83fb14fc2698d52833301ac04c86650332199434287ad0f161cec5e985b521661ffc27487a2833341bc0fe8c8282af01cc0ab8099271e33620abc06b0b160664035809902ae01ac332868113422ffc45e8531244e1034103419980d602640ab853f09a645242bd84ff078a459433289a117fe081c29a8ca882af1994837819902ae1a143d682cb1922323c93c8c8285971dec3c99224833315041ca41578b2a23342c8821d09ea090c33286850f5a1dec7448bd2813302642c5806a8133055c49c8157013201ac8378f190a622b1a0abc15705360264035899b03320dcc1b7836719de1f5c29a8531245222f4165896103d204cc37242cb8cca1a143d6878b0ef61f442e385b521663a243d883d50792180a0ccc1571336026403586650d02268429a8531040e22f426983e903322ffc0f483e70f86049409983610d0a1eb438c832f08ba4c847ef419982ae02644d08531117a148433286850f5a0b2c85983c5238a0662165c3691f8106664cd83c90ef63a24022829b13ca1e2c3b28953105e2c6c22e82cb09a206646724157813201ac837815706de0d9c18bcb010a622c1a0abc09900d641bc3408c6d0cca055c3428ccd032a1eac18f8531163a1aac64941578cca055c34285b50f5a1dec0fe8531155631e20fecb17228e28d204cc0730ab60c5c80d87b50eea1eb43aa872900d60a6c340837306de33bc4cd840d06c2081c256938303fa3f9429f88bd079a44f423e84ed0076026426491428f6314fc33291c5078a0dbc8598fac8c07257422e93410595156e301831706ce0dbc2ad806b20361eb43aa8681199a103457f87e116da1ec459847e1960a4c1c7514603862e01ac1b7906f10f9156e18b836f00d641bc34083610c06156c3f08ac516891f86332841f11a1180e340836120de406c3d6878b0ef61994301855b8a8a3f9218bc0730cca1a0c3da8775062e266c2ad8207259626822adc55b00d51f0e2b790f88d5716dc95384c719190c5e33286830f5a1d543d5831700d60c7c39d8ccd0ee2131c87386ab0b6e2bec0ca8ea3079a2c541b48bee8ee349ac58d45e39f520874a1280e28ab71a04206c54527010cbe58d88c924ca17bc6f8431fa0de4e5a18bc07300d6199418b831f17fe22f420f899a863f2f4c33286830f5a1dec3b84317853601ac837866513361a0c42187ad19521dec1e2855b13be199465483c9256e011434187ad0f1616d43d5831706ee0db44178b1b08ba0b2c268831f0d550c5e3328ca907924adc02286830f5a1e2c2da87e112a6) (ReplayFast.packedGroup 6 0x14c41a88af0833307dc04c89f727823d040cc939d0f760c2447d8279069107de0fb8f41013236ac2ec9187273a2ed2222c7bb11bd0d4631987610e4d07de0fb866501323d041a886830f5a1d541bb85d51b561764989864b078a461c873939d257e201c3b0869d06f316642e5435181323d0429885271b5617649899187273a201c3b08c0925890d264388463030e4e620fbc09906923d0400f80990cca1a0c3d687550cb617648cd83c503ed0d267a0852706ee466c2c592ce8133265404c834906a20ddc574804306ee196c2b68aef08ba23ec3c68af486a325f44b7865b0ada25d422e88fb0f1a25ea1a4c099003e0d441a48aea86a30d4404c837715e2010c57485310d121ecc35687ad0f160de43c788fb15e90d4604c897d12de25dc29884b10d121ecc356848111f625ea04cc35106ee007c04c8665088902661a8837703f20d4433286850f5a0ddc04c83190cb6119c2b689d3094f131c3d185b10ba9119e1a886650d0a0ddc3d9878526760da447d8990813319941a8809906ee007c222c6850f661e144e488fb11e502661a886650d0a0ddc3d987850132249c4de933b11f626ea04cc6650d0a1ed43ba8445065e0262222c3510cca1a141bb87b50eea1ecc3c28467267623ec2224467865e2762222c32f13ad0de63da87750f5a1d54298846722790d4602189f90f020d4447d896286a30db447d8b0a86930ddc4b8432f8a6238620fbc93f06ee0dd42b681f685530ddc1b4896a83ef439c4a141c595e22bdc5748af50086234457741bd8f0238745a341a796fe1e045bd4199a55a2a2a00fc9c3003d02e62a5829e813306f4503406786f63ec200fc0b91e8227ac00f8199034e23ec9ce830903ee148404c83a506f60d2433286850f561c8497e826106ee019c29a8ef481332c340e2809883ef3d0405c81a7171e0b6c9ce8e37003e0c24438887511f606644f584630a7e061c1d281f705522f045d88bc5177e129c5de42a985520ddc4b6837912e507de1bd86890f561c8447d92fd04c207dc1bb89ba83ef1a243d5872106f64bf413088fb03ee0cbc03341f786ee3bd20d3c19913d607dc0d38349855214d43ca42a986ee25da0d3c1f7033227ac0d383490a6a1c4a0d3c66503ee02e40cc801f13d60aa429a8377136a12c40d342a98cca0aa40d384af0efd07de0fb86890f661cf405c85d907e61c5416d83c50332007c1a885a9088a1c4a2d4c377137d1116259844512120a0c1408f6a86a306640fb89eb06930ddc4dc41f78172066400f89eb03ee0d24197879486932f845db84af069107de05c8199003e07dc1978377136a12c41a4432f8d121ed43ba92ca83ef06644f5877f13d602e40cc82a90cca007c0fb82e9095e47d2154c37713b5066600f8f41017227ac0cc8ae915e22b9c29a84ad05524e745c783091c6e0b6c231885d0a7e2bb2154c34915ed06664f5801f1e8202e433286850f5a1e2c0cc89e5055223ec5c7887513960a2c4e3804308ba388a154c9e513ce287c0d3c2a923e9066600f8f4101720d440cc88fb273a2e3c18488751c6e0b6c23188710a7e06040c38c7f233a069c1978b29168e2d042538b3e865f0cbc4aa895b06f312b442e432f836606ec4698ece83330d4433286850f6a1dd40cc89671c32255a0ccc3510cca06645a59087165106662ec83c513d60d4433286850f6a1dd43d6872903322ce450f832f0b5106662ec83c50d0a1eb43948199095a0cba1a8c9eb003e02e47a08b3106a223ec9ce8b8f06122dec71b82db04c2118c8d1853f09ee2d842eb8407027a3da21a8cb4316fe287c1a4c90905530ba40fbc2bb056a38dc16d88de803f007c0fb81f986d224820fbc377003d06f61bb892c803f27ac05c829b1e820e4432d93b9140e1fc43fa89fd123e27dc4ff86890cca12b43da8775270607dc0fc801f141e2e3c42e8a0309a619dc491401f8d121ed43ba84ad12121c4400f40b993d626a40de80b9069227ac1a882a9142e24d47a0830d095a1f3c1bb833712810aa64f58945017106f61ba80b9869202e44f5891d05522a4454d893315162a4c0cc88fb153e316c13081bd1d550aa695689eb069224744a586890f661c1c05c82e906a223ec4f48c5b095a0de44b18261050a2174154895b0a7e3aa21a4c9eb1352257c1a88349126b268c49e434992be3d0448e8a1d142e1a243d5872111f606640fa8377074a24d44a4837b069128765d5893292bf0dd45da494b86f2257a4a2c37512961a243da8775143a251250fc4af25f22cc250ec3771c3224f250bc9eb128b0ddc4a247278b1e1c9a4f5c8a71e8124de49b8bb4927f24fc95849e99346255a4f3cb7f0a6a2ce24f2cb430a6a2ca24d4c3510a6a26a44a2837512bd26a61bc89a893972cd429a8b7a938f2db429a8b2e93530ddc54d479997122dd45b48af70b6e132c3cc8b0e93470de41bb8a928a5b14b429a92f691c7238c6e147db89be1f6a296cb610a5a2cc23edc67726d64a02137d20f04de1f6a05ac715016a033414c415d8cf20572164c2fd08a60172041c2c901051fbe3318d7e8bd702443f745158d3a14542f547ef811a1fba4d0cc2508ba312a4cfc091011a031c0698db48fdf0a7446f87ee933719e406e838d103905761c6815d06ad0b9e1c582e685e714fc8db42c98592327c16482f29283251442e894092c308dc8b4487d98aa))) (q (q (ReplayFast.packedGroup 6 0x167a035c287003e09342c994230b0e01ac54e83c925e61a143da87750ebe1fc41b5879f160e386457f4287849a00d4126828706121edc895926707120cce2e59196850f0ccc00f824d066a0fcc22a84b506ea0da47208abd28260a1a25ad2f3008616d4553820911424ae45468a9715320c6c3bb4455a0de1116222837506d2390455784551561111602187f1154e4d244504335803e09341998593153a0cd445083c984960dd41b48e41157a0a1e1438ab2866b010c45092f30412026495c87230fe2135402e4333849a0be617c92190f5d0be690c87cf07121634318424d849a0be43fa87f7103d0be61268d85088a0be41998335049618141b483771efa26544c28bb30f2e3b1219ac01f088a09346c283330c0a0e1419a8f7d07921a246a39239203a148402e8d6906b2207c0ad885b111a3b8a1e4c7b3096e178a19ac861103d0cce17c824d1b0a18144288385088a24dc2c7858b0666092c1b492a906ee26443ef890d11a10cce19986631ad10cce34287ad0f6626543c585e30d5a23dc02142f9849a007c4c78855103d0936438824d05522324126824b0cca2412126c8f3088a234c46480430b6a007c3328685216640943d687b30f561c4c1e28f7d132a0934122877b0eca178c35687211ee62ecc70e93590792182c30482f904fa017448e837b066a0ccc31f831b096a33944ef8b04923b24dc22288d30d0a1ecc35685e31efa26545d98e1d0c0a0ba434e82b5057619d43dd8d8e8e271c4c2f1475f8ebe2d2a3d8c5e70f61234e43888c911a6092c47ec8fd120b1a143d6877b1d123b1247ec665055123ce571836d129d234e2c592f311921a143d6877b008635a446988a71ee5234e2da88fd09322ba418d8afe91a32aec07148c9803e22764c78f60890316342c785e72219111649b939d088a0e144288a4709024672222c44510e31fd44fc4445888a24da3fac37703f11fc654d8a9308aa2a523e7c58d0b1e138488647b184420e9205fc5b7017d126629384988f2b34946e582831b611e36585877f86da258a3afcb7f08aa2d6a389c4551ef9178e4ab836d15fd17861ac8dda888b0c245c7939d05b6111220fc3d3270a107a1f9c01f20f2007c5f642e184f60b841d040b7816e17821e0cdb31b7e09fc69342e585ca0e921dfccd1077d0d2617e8189138109be6ed8694833f0d24342415389c218ca00fc8fb003d02d61b483c10a4e3e1a033cccd1e81016e8378938803f067c1f980b50e26019c00f815304de267c02d41538e260fac1ed801f00ce067c05a83f3133e161433c826f0baa16fc2f7815306ae0e2c7dc82b9056a029418a405ba346175c2df864b0ca6194402d85ef02a644841ab81c31f720ae20cfc3f3016a1c4c00f93c10baa3ea43728a4723464c4c2f1819f18251c4e1f994230bb20fcc05a93032736331c57e400b82be002a02dc0ab026e016a137c26f10fd0276076809c8d9f04dc44e40b580ce01ca027c04f01690a7e269853f053d0fce0338f4085970fcc1f082ca80cf007c01a80668c5315f496140b7a75602dc93e45e1843e15e491144a7a6ea3a2a033c067126e0c1c18085d9230e090415c448183ce13f2033c0671b2a007a1a4c7b30d5a0d244ee4467870a20721dec6530ba90e7e1118359073d0bd63cf836b05e90c9e482836d0f3d09e63138994838b0e1433c86ce80cf0d6400fc01f0cb60ef4033801f064e09e46668ae111f607141b487b117450d4657081c506d2232213cc00f23362a9c033c467003e003c13c832700ce19942f085d9141a1a143d986ad0f5a1ca431083c5094e025447d8ccb0ffe12041b4835113fd129e34287b30d5a0aec17488fb0c5235ec6658607094d178632d8695128e4e749e081c72731129e53c84b114a90d46258847b14f21174537434986920da41ba8e4114362af466a8aae8693010c04c820919aa28e2193c511003d09e64508067803e508c033419986d2314a033c19906a209e447d801f0cb60664233866506921a148ed80670a621eb418c84a7064d0d261a8846700ce148400f800f03320c648e788fb04f214c46808cf7250e33f2033c0670bb10c9e67a878119e5019e0cc835100ce09e61b488fb1249019e47d8199078a119c00f83490cb6476c03393c904f2199434187b30f0a1eb43aa84f321ce0c9c65f933b19810c9e33286830f6a1dd41938f6f04c238646794067803e003c1a4865b0332119c33286830f561c843d6875506a20c6434a8713078a175c32886530c9616fc2dd82dd27ba202c15a81c303921784180812300ce20723a5cc4321ce30aa389c3690e2331248738c308bc316fc2f780ab27b916a61b4879e88cf333400f446386d22ad21a8c01f198a0d248cd800e8693196c00f88c311f606641a4831906ea0da450d8ab5250e2ac21a4c19906ea437a0ccc01f0cb60ef40218199003e19942888ccd06921a0c3d687b50eea0d4447d81a71c322d6c5ba8b0f1712131c519435196961e0447d8b46869323ec0d3853116b61e045ab420995260dac57f41f795320dac5824199803e3314007919b0d02007c0078511278223ec405819919ce36ac2ec856b26262984104875e833323ec33286830f661e140218a390b6e4a542f040998e962a6a00fc0991e8207dc00f893f01323d040cc81f7a73a36ac8c385d8833306640fb8b94833307dc04c8f410332) (ReplayFast.packedGroup 6 0x101207ec0fd11e9126e33f84b487e3196c91583e514a23564566918d0ca2192c2f78b73093504f609e93550ba50f7e1ef83f10b0912262dc84888a93025492244f1a03e4f2a260cad50252253225bc0a9020d12d619193d6890321442cf441f898a149474643dd99b62c441bb899687930f24552836b16210f261ba8ac0862f13f415b42f9a4161c520d7c1af20e10bd60ad8d85070a42241a6888d27ea506a124c5c7049102b62ce859b1161015e1fd8057015909be00e800e840f14c49379273062d06ce0c3818123bd031672888e31d7902f68368b5e808315fc06281cf02624eaa00ec1b3284606cc103801d0afe477479380b107ba204424091de803b06cc10b81b3040e15fc34a826f0b8e095c25a881907120e1c17c80bd003a166c40380a7018a04c491e401d8366081c17c84b5070e20642e3825704de1a041d3857f0d2a02f41c881ad05ea478c34487ad0ef601041d38181003901066fc81890aaa10ac1e483c50b9e36846bc8d651a4e01049e643c988560f2205ec3a70afe06b40e6905d116e4ce4092801d102a02f200ec3a702fa0e4420f801c84df12d40d982070afe09ba25ac1b3040e15fc1c881ad074a12d404680a70d2a477434e84a505b20c4c0719345284e36846df8ddf03e207b46fb8d791b1603dc86b44b58366081c2bf80c50903073c09881ed211e15a4244445589321c0205ec0bd0c722c8220fc3a703021e5200ecd771a4a36c400e8d9e84df0e5c13743358b522c8217cc1b3040e15fc10f82f9083e06cc90c85870b1a163c93e80a7100e038c86182d90669107e05881cf03da3a4c10f857f0162073c2b4903885f30be40d9431b8b1e16343d78630840f06cca118069048612d418d841f06d2366c2e382070cca40948fc85b507a630ba20fcc8b0cca330a18dc0690486408c240836918420c6c34487ad09020da43da87750eaa12d420f84551c3230aa25ac4b50a42473c0d944b580d2090c34487ad0ef63a2424083690b9e12d461083c50366171c1e792df00b912d603482430b8e1a243d684811c1618d41b4877b1d12203a24cc02d2289120603482430d121eb43bd8e89008511562e3836911cd0fe63da87751c310f266d08de71a4e200c6bc431ba336171c17fc25700d106ee08a832483673d0417f91671d8a06cc1e483770cca16d41b49127124106ce1fc83c90cca0c6c7be8f7306da1a143d687550eca50040d981bb23f6474458285931ad10c6e76283c90cca16d44a8895908aa0c6c34287ad0f46131c2c9895c87f30fe41bb83f91d8a16d41548369130e199418c84990b1626221fcc2ff1d8a171c1e48f730cca489c1fc4455a5e625444a7895912b60c6c24c444586da2c121fccbcd00b90fce4ae836913150f2615488f286a30da44c2434f86f620f217fc2ff06ee0bfc126824306da330c3328ae285ff0bfc126824311f90bfe4a78665049a090c661404f809e333a143c3d309e109360348f40847f25744ef895884371eec8c384508133390404c413f847e04fa0eec02b12010576191815c83871974974402189ae00820e0c6a116f906f60638aba82c7458c55641418cba1bea06cc385069d030e2dd8b32816f077417f40ab93a21c92035c8d506ad01a6126803500d21a6c034806b049a44ac0b1867501b212842f8801f049a01ac03480b7050e508c0b1912b01b216342cd83f30d0a1ed43ba87ad0eca03541c3837b0b62357c055814101860f241b489528187010c10d88f1037902ae322865305721a5405581c30392030a0decaef17961f5c574877915d503661c485dd011a03620b1c01f049a01ac03480b70382508c1cb82e907120a1c4058ddb0bce476c2cd8162834f06f40e7416396761a143d687b30d5a0d440d3816287e719949798369040d0706034824d00d607041c38ed72256177425083f324aa357c15a43f385b60ad21e4c3690f3e0da48938ab9101d086e5828b0116121de457f41c1816e01a400f824d050e01ac1c4885f0436070476c8fe70792251a0e0c57d073218a409c81b701564eac0e093cb0056152c1fc9416843701a442f8287003e093403580b71dae44ac2ee858d0b36128459d86850f5a1ecc10d86ad06a2058c76c88df034e1aac1cc817103120bb431184c9200e3d940048f2282c7058c489421b91ce31841b48798837b074c08993aa816f01a412680b7072e376c46140b7849a01a40358ed70b2e44ac2ee406980d60a1c00f824d24ce0ba41838301037a1814034821b284602dc3328207105e0fcc40a836925e50fce440887b110e1de443b421b9dc2186c2cc821b0e3e2312034d26706024864034854f0a92163c02e83f50436128c1a441bd850e093493382e90d3a197c33a81bd128e35ec1e4ca0d0c0e332a0dec01f049a01ac933830107e60f2434e8675050e197c8ba82e92846069e34287ad0f661d943568351034e0da418c879f101216cc55c41a780861e640de81a687e71a7432685730b32165c9ed821a8793486424040b79af6239c1b4875f170901ae143824d00d61a6c05b417ba39e05ec8bd40b78c0a499c1748aa709822772035c01f049a508c0358445153901ae00f824d050e01ac19a8819070e0e24a118579043e162c93e91db27aa01a42908689016e1eb407f877b0eaa1d9485a8929116e4eac01491eb07810cd6933869d22ea26cc972864323b6)) (q (ReplayFast.packedGroup 6 0x162c31580d1062e009406380130626196c05f869b04aa46741a5d1db1e810c5e32d924d0b561a52094c12915f10c4e32d85ad0d290b9e4d08c62817f23ec30285cb1da6007c5c5891911c2240c05f88fe848f196c6a84225849e36920fdc2b303f6091a010c0210a01084e1128213121a2b3a14ec0df019e038406a84db0629071614e8b5b05ce2dd426381c50cb626549c789e323b62f5434487ad0eca1562173c1c5055b196c4618994838b2c945c2826f06b22e14137886103890a764ca829d198a2e1214ec29d20de2da214ec29d16960ab41e283cf25be34ba156c6632166010a14ec9950cba40a2146c8cd103d064e9728192851744a447d8d8900b244ca12ec4471b1108d6184838510a219e4523919d03ce097418b41e98aee15e412641a1a37a351a0c9c3130bba456a0a7c27b0cea48ea060c15b0182053c33f867306a5053e0498fdf011a3af48578fe308e220ec1b4889e8183044c05b8509085608c406085db0836064c19585a90342023c048808d01263af47288fab1fbe3f6c79e80e7266a125c39c8737208e053c78a834b1f9a077e0ef83708343196c06085bb022608c40c980b726fa106c4c140c18226246c90480d3046203042e9811312361e6c32987888227044c2ea85bf0c96194c2ec83db07d623ec528801f0a86166c23282af0c5606840f485ef02be1a6c1ab41e98122023448c88e10b26240c15c845d051a3eca0d0c1a1016e044c47d85d50b7e0abc9388d3f1b56202c19b41a194a2007c2a181a113ea044c8cd92fe8343294400f85431121055e2fc923a8227294400f85430792150c528801f022602dc9e485d90baa0f141f5856b0b62194c32585bb171621fc0ab809503d20ad438a80ff034208d4938828b0c0a32d418a836105ae397a145d2710d1e1d7c16c8906846b2a1c5448a59081a181c1ff85fe83d3025414582ad11be2a1c5448a5925ea1e443a4847b08fa1034258858314f9055e9e48cce8227024404682b9011a0244909829d104102de05b85d90baa11241f5844d11de044c0aa85ee822702dc2ec844d0baa11244778a51003e150c048808d057220840b893ba816f150c04f804b02ae044c0478091011a024c8578ec90b261edc8d182350656056c05b818302fa162c0f482a38396160205bcf931fc63f7c75e8fab1e7a3c5424880ed058e02da11ac09306c2003c7ef890312321174470411382ae044c0cfcdab066d044e0ab8113020618ca089c1570226012c2f786d30f4e18ac0abc09f0cf6012c2a2819f089208d40488ec902ae500c405941b02b6215a11ac19f07b601fc089809f0a8615ac3808233046a32d418882a305ce205211ac07f09c6067c03f83e507b6044c3808a61046a060c0be85930b3a4dc449b4235846a044c0cf83db0e02231449b4235813e067c1ed81130e0215ac11a854305461a6c72f42a38622003c1b080831f75067e04f867b033e012c04f802501223b240ab8f8f2806194c657880a833f012c08989b082ef19840cf41138cb6044c22684490ba21f6a089c09f0546126c371800f00fe0554015802900460a7c2a285430a1219dc2c9858b231a1804826859d102a0af47f28fe31faa3f7c248846f022605dc1138c991df613ac65d41139e2a044c0c746e380fe055401480230546137c7c7864b12621c2a089c1131eb23cf407b88ce854715140158023013e012c15184170dc619fc0af858506ae07cc03f838b01c51b8e15184170306008c2a1859d06c246342f3807f0bba0e92151c02902aa0a8a1a8c35112ad0f5e3718e94824703440f68123005d003672986c30db603b4275910f001a0f5a378c51d20851b7e99986328c1350dc880860885d7337c0739154840b1bc4175820488171ccc36f840b001a05223f8c4a1206d1f5e23683f488ab3cac22a43d788ea0f5a3e7d0eb22d91f163598cde8f27359434a45c98f2617223afc68f0ebe237a3dfc5251f9d0a5614a82b68a9f153c0498c988a9f085c2a740858b9a1d64042425da1a6291c09f885105ba09741ab81f10466467427e939c8f5f48ac90344e989d20172301c603087904a64bf812917a11e9e8a88632807700cc01d8e10813b3f8c8ff8fdf013a3af2091c6510ca6048a25cc661097248e23cccca3275d1e5e0d88ebc8f2b11c475e44c189822a92337cdb3049f093c337940f259a2a923bbc9b3228119be541940f15bd104601384110b210b8e2dd866f25b6380407082e308422c8a3afc5cf07291c963928b2c8e9f16ec2f9472586d2301a391c58d0b1e38d4071471380e61c061298251005d01ae325865300d64f3a37dc2351ab909f62378917075a469a124c2c104fa3822123c24914762c7c1238ac88dab01640298cce8d570dbc80a41ef83de114a350d2430c5518e6295927e8c6b1efc210463197520da457c460b95f20dbc5d74609892211bc3d345f1a0de1f148c345e381ae08da06ec0dd0bc50eee1dd91568bc7032c18a45cf81c2442a2e0c0150b8116e608283148b67217c7199064847721bc11d84350da916a602f80651c950a3614689188aeb024440289188ad33efc2e940c187d60f6c060856a808b15f409c80448a9f2b343a7854e847708ec797823b1d223b6a2a7d3c9005e094c2ba40af802e094c05793dc801719fc2c2800b005d03060af849b018209da25ac5bf04a2175a202c65115ba) (ReplayFast.packedGroup 6 0x122c7958cce8167197414b402b86421b52014c3b116f9002e015802300521ba4005904f0b8202cc08981810295044e26f832300520f7a059c015004600a415f400b801602cc32d85d126f902ce014801504b2002e0af867f0a8a180422484df1262008c0148015028e002c01586e907860d640bc811310da02cc23681130856057c19181090052142472f81f30f9201cc14d8f091e9a38bc0ee81d901de34ec16b87d306261b9a005c00b06b23d020eec2bb10d202a428d40b384ee483c06682d501660aec039414b805600540a581dc8017090c00583c287bf091c9a643c38646057c01580150052008c374867f0c024d3420d814a80170c8c01480230056137c00a854519ae196c123800a857f196c1ef85d1057d0d262de83c2815b1d4c3b18559274101ae035859d0b3602b431984e100e501ae03585850f6e0e1478285d50ca64c2a035c8191dae0cf401380130cb618ac308924316fa0fdc1da85d302b61a6c035433d867a0e141a444dd80860da445d433d867a0d261c58e7f11290cf61c580d501a6361419e861f0f6e3c14089433d8cb619ec2d880c1067a0d221c5c5c30bb213741c585c30a8a205403f845889bb13742dd8a5e89bb137402580550bee0d649ef45f784a601ca2c2d38f1e8113762c2841309ba17962a2941a8b97029407d85810a7611422c2c65b26fa161401782311cbd170e33c865b07b60fac2c285c30b96174438245cb8a860f942f285ca8b230fac1ed85850cb6106c2dd82710b2117961f583db0b0a4c2c2e1c65b0b864df41ed83850a861c4c1f285cb803e2c9a2e1c5d1022516c605b930e8b5b082c1d241c7838e0e9a2d3c23119e114b613d80e1106d13c61bb898a89b30b7415b4329a6ce2c2a059c2b50165021612583d306521c6c38e877d0109135e1b48c3a89ab126425d845888870aec0258d4287670ddc1b48990866b143c37741cd89c60e9209cc139039a229c09c81cd0f7a3d020e6c1cd1a2a07342938f7a839b04e429090c882730cd409c852b0a0104e61d9826f0a4204e41a98ce111f20dd41bb8ad7139a0b8c22141398a6a1c9409c89ad0a5904e629a8725076609bc007852119d226945b1868506ea0ddc3d68ad9139e1d942be84430272135410b8b87098633740e692dd19790b8e26c84d70e020b8a1d9c52107660d642d3852d0afa13c422145a7827214b67be852b1a290ece1d981391e810ece296852107661f342d3452d8d5614b21d9c3b312ca0da41b78bf287671484295866306a60dbc82d8c9507660f1485945a797f214ac63543f1a15e0fc2181c5cb01c6225c34e40f98606186431640eb9d6203e40758e048a272b3424c41af835e169a262c2f71c390b8e710801e84bb4dbc4a3854d24a6142412e855307c204f417185d30c961a340c482fc85c70f14284825d0a420b8c4fd8a35147a285451f84c520a216dc3ac864085c70b8c1b78a0085c70f141f084c520a21d5c3a987850eb60dbc4fb8a0b008619ac31584070b6e181428985e51d990976894825d05c50bae01982ea81db03b48f945a98cc618e22c1c115119509c62e182708aef2cec3344515838a2e421a4c6750a29045e1a481168adb1374306454f885617da038c28100e106f606581bc8a0f0d647f243e1901a27f2171c2e32252126c1f0828a849300dc28382488a9333fc5f1450186a6107e1b4834e86a749d41a98b7f23360262208d4271c750d4e021835324ea213c40f4353940e2bc42808b8124361ecc356841f16f21e045bd85bb0132196c93a884f27920d4c9fc8ad3080a2cc45a18f450c0a243433a8c390cad0d4e20f8b790a022e04578878116f616ec04c85d3078a0d4c9e4921b0f5a1d5432d92750a920654208854f1ef9104620883f68a934e4c5b08b2120a114069299274883f49d400e8b810a0247645b09393083e2cc498d92748a0349d400e8e2b17010b8e47d8acd05c50576372815d116113ce1ed912888fb2a842e943ed822a194c9c783ed1d150d3e2a4834f18a611ec23e8b06869f4d145128c4f08f62c1c280834e89e3085c27881cc89b713cc2bb8c5309b62e7c5838377131a0dbc5fb938f06b215b226dcb070656136c62a857718a611f6279847d144915de51284db18aa160c9ca8c0b268a313c33086830f561d6c9c985770f7e30da2bbc4db268a313c2bb84db18aa160c9ca9345189e198434187ad0eaa22cc5838377131a16742cd8a4701c616a42c9874a8b53160c9c98c0b078a0f348408c1a8b073df42be91a309e515de1a78b0689e713cc2a4c4db18a914061b7925317ed13ce626850108f72c1c459881f08f511f623d8681069e313c5cf921b0f5a1d541ba8ab70aee1ca423e94231efd11f66059393272a0ddc4c682170a9e306c25783cd09e61d2c23e81250a9115de9fc819522524e4c61b879f111115b660d8c0b095e3f8a1a7c47b069e15b4629434f98aa2e7c13080991efe48e418487ab069e499a2b6cc550fce2e7a280cb07003a11ea26dd253092d126e17188fa892f2c1c23dc36f17ed0b8662d82e0889b039c8f78abe87ff2ddc5b583ff169910368d7801e87ff3a0c02143cf85b6425c15a40bf8cb615b405f4371804a004c73b434b8cb60d2a1a9d3a70ba90c6e79e87971eb10c4e7538eab04fe381a05fc313017e16342c788b0862f196c8e64313a34615e449c831b017f)))) (q (q (q (ReplayFast.packedGroup 6 0x3bec0ec816d029e390c1c986bf1f9a1b2c34d82c51fcd05b67dd8ebd00930a6c153921f21ea3de2006c08100923bec2b28fd50da23de400c80150026005c71b81a302da05e40068fdb227e147428b879d24220a7c78a818f1fca176c986810f0216085410c8f93221e0af4673873f04561b5c12588da801b38dc0408015009200340d1cefb1d7a06b411681b503ce068c79e4179810e02040248efb0aca3f543688f7900620064009801702da00347ed84210a3a145c3ce829f1e2a3f94986810f00c2042c275910f138a3e4c4d786d704560f1c34f416d89423f6c006cfe3010e15947ea83ab00ca02040248efb0da23de40188e371d7a11d4729842d0d860f84006872d1fca0f640b98f15048a042c351414f9c6e05fc75e91ff10023bea070c6790cea217c33c8677025205ac33a86430c9a316c0a7852d074a03840b68187044641120b5c66d02d6051c1ee86750cf2202c93385990b2e179a0a3c58723ba15bc2b983270cf2161c321906b23ba15cc32f814702f215bc33a81a18d0e1eb47be87b30d5a1e2c0e080431ef634540d081c306da0fe44ab41c395fe1e3c58541c18d0e1ecc35683690ffe0aa44c987810765067600e889c82f319b428a8679003a0da41568c5882ef3c340ba8f9e82df05dc551416b8c86052a0a3c643028e46740a5c6950ae624da0a3c679025219d4405839d0442083c0ce41298cea19e440583a30742051c094830502f104a60a581470cea19e41708f9307460e848d1858705d207d433686790cea197c2b8856f0ae605ac0948bcb0d0e1eb43d987550d5a26540b78dd906d20d4c70e8ae882df140470e8bbd23a22eea094c54917b22f245f5812917a212c48e8852304c505ae17485730cea05ac13083b30cea15cc33c877f065105ae2b9856f0ae2161c33689470f860f7434487b30d5a1fd41a98e1d13fd052e0a385870cea19e417083a30c86052c34a88750ae219b43cc891102de05ac7f284d524e21f0a0bcc5970aa1052e33c866d0c62007457983691741051e1d18223074619d433c82e1029605e40fa86750cbe051c6718139218905e60fa814b0a0a14020afd0fd003d052e33686751716051e3f8813b8d2e231a045c043169a25a45bb8b1115a22a92043c08b02be021a045c36f010d0226329867308f9021e09d81470d0a04ec0bc814b010e022c04486370cca070c41288491b0a18140e08042838704ec332836910d60da40a5813b0c6e05e4043808b011222b445c8d850c0a0706994856082f304ec0a3859302ab04e43444147828e1eb40bc8154828f196c3d68765010e022c0e0865b0f5a0da43b28087011615740a388488383157445688c3250905e63c59195038104ee09d81788383080c45c41799c2a20cc0afc3671055055645a836910a5052e44983691065050614083e0827704ec0a0814b10920da4456414ba06215342a9835f1c56052c1b4815e8297052c3b38745108a20e40aa883e82bf052c3b38745114622a444c81558f7e3b9442c414b810e022c2af901711c9051e461836d0fa904ee09d814190ca0da445f413b8cb204ec46192828277196446187dc82672c541b38afe82270da41b78bee81670d6417a40a387020e0a010c53d0146002c8378021001d028e83783dc804319dc010800b09a619748b3892301460ae415b8237022604ec0998455064a02cc123880a822743bc32e867709a608dc29f82f300b21fa42e881c3064a1bec01188110319028e29f916701460c1c56185f105e5028e8b387bb011a14fc33b800b09a6197407e88f5056a028c11b886901660554099818c8167197401783250bde4c8a027d0fb057500a680593771d8d008629d914909a6197483780210a72378462f89df02664c840278ed701660a7c25a80290cee1152014c677005102ce209834909320aec2e5821a809f013c20d84170826134c1f4914920de27b429d802118be277c9908133001609ac059903106120c1c1ca81130282051c23987e506ee20ea0a3c24d04de1c0444e414180162e2c65a81359026210444741138a76008449d8c5e8167134c1f4914920de27b4010800b04d6013c20d853b13be4c84007921500a70d845c5847314b221045e4404f89a614ec0108c5f08a2059433b851e804341bc29d914900420934027903107b9013e8378f4080430f9c26983e90cba44d4338906f00160f9c1ee826f1139002e005802b0042013c0298b7d083a19fc269865d046e3cac5218355053d014e5be84a10cba491c211404f96fa056c005802b004219fc269865d1a16104c4b0400b9a9641bc005824d00a6013c7d481c106b226aa029c00b0a7e41bc0ad80210cfe134c32e91b702763ea438a856d24161ba2027c00b16fa128429f815b0056008426991311f4237f41d886e9005e1e740a08053009a397c15d850f0319002e29f815b09a645240fe913b07de3ea4010867f09a613ec28f83b10f3a134c32e8e67058604d400540298052013a015c0211cce0cf40ad853f11d100a600b82f88043194c01085d320de008419183210cfe134c32e81fd05e61154027402186460c840158021011a00a2010c02b06420c8c0108029805200ba010c14702260c8419180b3004237f406980c70cfe134c0ad8d0b1dae119c18a4147822602cc19182cb102e500c17a411380d60c849df802b04b10086269857b0042) (ReplayFast.packedGroup 6 0x4020b9c677016e440c0b6c65b0bb2174c328940c807300e41ad807282ab097450140398cf20544475803901b30e345344039807201cc9898a4701b236ac07140d982a2004c0638f05010203642ea40398792054403583f1003e48bc01c4151868a4d1415740d98ca603640b64011a7a61ba42df85d30022175209dd0ef22321762090c6750cda2e2c33c8361123604ea05ac05525ad016ea118936808b42448c684e4800b0014022805b016a04849c7804506d2054444f836f103e2fba0a8c04500161eb41b4812100b600143aa8155268a05420aac00b06d2196c3da87751c32476c26d4151986230fc8298d2e824301141b4837713021f7c40f405b998a24dc02285bb081a0da402d82511489016e00587ad0eca122c45588bb24423a0c44f400580b6001404bc35900e5016e022800b0f5a16ec1b4875527f2174c1e2813900b622ac82888a480b704e42dd85d3078a13cc09093f900b6011400587ad06d2001432d87550bf2130c1ac84ed17e1016e1b7804580b64fe402d800b0f661ab40228d851b4618140e28625012e0d4c35292f8812f0c5c02d4045808a4d140e240458b0a16ec02d840d00161ecc356815106960d4c04b80451e81025e5498a8f098a2782022c25103a2222c022405b80b61a040aa922b0aaa328c7f2815524561a0402d83530aaa328c2dd867d00161ed43ba85d50a264e3c96d80970686027c8e9818c82ab4d140e2805b06a603cc59f8b3d15fe0db41b3812c81e70d4c59083f90015016e13280bf038a002c3d986ad00b64c94302862705d2007c2888f41074a0dc4109405b870a0d2a005c15501e605cc005805a82e71a242c580f302e60d4c298910882e70da40afd1090a62125a0abc5352725048612990c1003d04762c8912881e71a2429080b281db162c09c40c1906a2c641c58b12812f196c2534089a09e4c0c1924087810e123a041c0870d4d018e043904a808f10041a7403981b201ca002c8fb0b760014642809f1fb609c4023803908a50016915928b1fbe3f8c21585c7000a111c2258fd51ca20eb423780f30e550016002804724564a2c7ef8fe30cfa16ec32d85ed16ce1a4403186d3011a1e544704063a252176c2248e510856011c2f68f93065600147f180f300c63de41f383eb1fca1a4420d84150b76020c05f86150f860a4c9bf8fab015609b475e90a90f89020e7f286910cfa16ec32d8b6701123eec9bf808310261f0c2fc823d2199022633e83112426022406c4047800a16ec33e85f30ffa07ac139841524564a2c8948447089216ec2f9865b0d2211641f5857502ae15ac08e8190800b00149848172800b00142dd815f04e232147ed80470073027c7288fe300723f7c24f87ae807303cc24980c100ca10ac2ed9335075e1cd439c87370e821b0482380390ce61be41a3808f1f563f340ef8f3c80730f9c2dd865b0cfa479401c856b076e02342ab8ebd08be084404b80ec80730cac084811d02423c548568f3c800b03040b986052456106420a85ed1f263f8c09c842b0b8e0cac7f2844708963f547288465007203cc7ef827d075a11bc34483d90f661cbc39886ad0e061af4002862682e716ec3fe81391fca111c2e9416da76217aa0b2d2f926c902161e9824b010a18f431f85cd24ae0a1a0a7c4b51f7105262298185089d04be204925f025e03e410e80e3096e02a4221412f843a206c27e9167057612649608d1681af38dc2214061a7ee035c14c4007800e0182085d3c904823b7445e406180c200248cd800d03ed0406272865b0bc62662074cbcd049902ee11a825680c32dd41b48c48801349b493440078012001a01fc0cd019e0832004c061001200fc1b78bf480c300240308369115e311440f801c80c30184004803f069e0ddc04ec98b28464e3c6148c190a6236b2030c009188e01848d1857906d213c2030c89b06d231142da91271445001e0038c4b007f0da4004400d86ea118a004c007165e2ddc502800d163600fc5a0804906a623b40044049963612c499392b50a6214ac5a8802116bd00fe0068b7722fe257401f80490d12351c2988b5f22922d42024cb7707c62d4495a87ad0ef602c49c7911316de18ec2e4403f801a45fc4ae83a924e900365bb800d007e00d49c7801d16dd00365bb800d09ce212c40f801d16de0f9c4d68445047d00364258b7716a2003440f8aee801b2d0490d87b50eea00345af8527009238641a94049908e00fe222895c801b00342c58352801b1ed43ba832e80130dcc4ae4007a6564f12001ce371d7a003406580cf01ca040c0808fe31f76002403d809d02fe059402480871eb23c540ec80611fca168c75e8003035a0c6c0d281e50aae3f7c2488471000e1bcc3a686cd109a0bbc81a40078e821b0422f800701d1000e0ec8e8f0402000c01f86f51faa1c5c169850902910276006807b001204047ac810301ca38dc75e91ff1df605b41168e430d861b1436d87170dee027478a818f021608049f9812f0b421424273921d0aa902767f181731fca168c8b786f11faa10e404e40099fb600347f1849302023d640818fbb01ca38dc03d814f1fca168c21983e10176059478a850b00120764205820481773d642d18fbb1d7a3bec0b6822d1c861b1436486f70ea202ec17b8340829f021c006807b1fc6124c03281011eb2040c7dd80e51c6e3af40b9817f1e2a)) (q (ReplayFast.packedGroup 6 0xff42348473183a0da45a24061800600bc0d3857f2756014e52180688083000c2f385dd014a041c001802f008201ec6a18068804f000c0179219043e009c2c7858d0bce1fcc1d240278006486401782ff00a6009c1c3927d014e2b3a013c00305fe014c013857923ba1a72029d219071216b439389b2804f087c03392190b1a1a6c07180a702f5004e01a8003833a014c0138013000600bc4cd84810a8a02ca029c19d046a24da013c027033a000c05d80e8804f004c0ce8851070a36141ca839e802701ac009859d0272079c33a869d0c0a422c1d2868905d21ecc3568278802719d434e8937119a187433a869d0c36243401780c7037a01842cf4003800636140ce400380a6009c001824d1c261264921855b0591000e01386810026459c001839d1bb640843cc88cd01131674038c59b0bcd000e0098ed7103e014c001842709461d0c92190bd0cee12143498d4c8007009c029805d0006061c0c18602804f019c02980270c3e21440ce406b870a0672033c2d905c9009e00982350339004e009801d08c1004e009881e8007000c2074013804a004c013808d0126096c12684871d320fea029c06700d6014c6d1838500e2484c1cf4071903e01ae00e846100cf014c2c6890d033a0e142c781bd119a038a030c59d0f622052029c19d070a36146d1805300c212fc81d4061805e387c02e805300161ed43ba838527fa434c1ac8fdb00060d94728847b086a10dc2d2405390a200bc0f8815b0b3d00be0178061051a00bc00e80531139018649b80538b32165c0178035003a014c54e88cd0bcd014e0178035003a085c2b98597074a0e9c38f85dd153a078c052817d020d00ee2ee869c805f00bc8cd8038805f018401d801f00a6164c01786750b2e24348948e01108500be8d18593005d01862c98385006a001449b919b00c2468a029c59300a500be32d81391186161c017857100c20e1459d81a1132901862b8865b1186051c34e881d019a0b7c16c88f5126d014e32d88c30b0e00bc19380532792196c835801f00c2094c28388c3005e019c8f58f9f00d60e5c7f2406b85360e447e482b711ea1eec0678e710a9e0a0403888290bb63602033cfe50e3e165c2cc85e701fa0e92030c2dd1f7205aa029c65b029500ee32d906a805f15bc8d14023802200e200dc5bd27921c0401786d50bb100469e4919b01f2042c008806b0b3a166c0078d3f04ea0e3c90e908b171604d410e813d056900469a2810b007600447d482b526260872008d3870076042c8cd80bf056e006c008829d0b3d00468d180112336196c2b186570cf219b409e401b82160adc185803b27920abc008919b017e192c2e893130262167c04780231f963334465822700a6006c9b786b7112a0df418d81750db9014e05f82270046232c32d83bb0c561a6c1ab813d2656045c3f1403ba7920abc08591a30022466c06880df0b32079c0f681f103e6036491b800f00ce094c9c3803b0b7a1744091848700a649340c0921c80774f24157919b017e196c14d85d3220a04841aa865702124dd420281010b02018423687b90dbe0514926803b2439019e0f880cb279217542ec8ccf0b7a1b5468181c90245004603386af0112019c045931300221674458408ba62607c44584089a792194c07c934504ee4c4c8cd8e6b0dbe05741b0811a8023194c2e98067268a193c98991050d5e18ac34d91a3027e175432a80bf0536045404580110b060fb40e481ad199a02242cf936f0dfe1554133936c8117194c2e99313220a4f2407c82772336468c05f865b0536062c0c6852109ee15541ae83250112042408f846d271e183c01dc08b02a600ec79a8c0d1de605dc2088f531d56390c077819a807700ec74283d71d5d00ee01d80a110de08ec69d40a181421b0c35f87170dd645c4783914f1e1d054e39d8e7b12da31c41308f94822b4f2407c934504ee4c4c8cd815d26561b944588361022a079c0c54067a3364c4c9e480bf00460344192806b00ce167a08dc6530dca045408d8568828b0d843cc408b828a0ddc045892a828b18840aa413d92360d840078f93171604f40a28ca482a349bc1a940d98cf203620a2c261210504f657c8261142104be34085770d0a1eac390836910ba02b45109067173503c60568b031406051457640ad89ae2d92036c59b025d00e601c807280c3148492683610f8605447c94039a4a636ac3b0862b06f201b41e28153027a03c41f8806100b600e473c8521000e2ee487387530ec60ffc056836905cd00e645080f100c218cc174852102a60fc49a280390aee1a0c00f87b304861c1c1428aa304c22a9a030c0f12626054c9a280611b0105465c5854904c21f445ec40f180b6054c05f8ca30aaa04f41f0806d00c2054402d865b1ce23e0c7f280f1231a424402c80ab073a0fdc763906b08da4e3c0d482eb11961b7209ed253268a054c215813d00c2016c05f855504cd054e40c819e80db01b42ce815282db07e448f415380e61764782931302a504c6989830280db4d142ec909122ae018417e806c82031fec607406d80da17648488061268a07ba045c62104b9018603085d30c9605b2030c0610d2e18aa030c63321e618ac30b8103061e1d841dc817322320fc49ea8e0308920f6c0268e6b00b6196c1bc81f100c204042ea801f2782048c2f781311cb20ddc0454101a31a) (ReplayFast.packedGroup 6 0x7497986870f6a1dd470c802b07223dec1b6812d1a2900ae0018391035a4e3c0158b3e804f196c17183e70cae06ec281401b800604e400d88fb0006003400d8fa90052466c32d85d50ca2248c15a8301004e207200dc0070052000c006825105ba02dca234007803a0034022801b072e0e6c003852102724f44013c3071965001e02080030cb6011400d800d233600e405583970052007401786890f5a1d5400381c5132a0da49c787110142308c1e28472800f006c022803901560e6c1cb8027000e04940d5818a800f000c013938f00361a243da87750f5a1d5402082e9005e140470c89090966001c70b8c1506d22cf2013c045003600e4055839b072e00bc70f831b004e006c0228389003a003402886650fb201c2028c02f07e6000c00691a300360c1c01c86890f5a01047bd8027005e16043aa80ab05d2439c1e28d7b0c0a121c0498cb4804f0104001800d234600bc2c0846d003a011400d80391c3e0e1c055839b072e0e2414d868100a2155421583e5004e001a028c8dd1d763cec7278f131eae039c0df87828083000c022801b001a466c01c80ab07360e5c174801d234600bc35294230042387c09c86890f661ab44ca8f7d1c3a0d4409584f909a100e6001801b0bb2000c00f938f001a0c1c8d18d03057217542df90dc80370114001800d2346006c00f82b50576120c0a7401b8036003400182511dae01141c491a3005e3ee415b80390bba02a42c080210b3d00e60068003008a09447dc82b7003600741e791a3233600bc1c880cf094223d468180530d4a166c34081390d121eb43da87650eea26547be80390aaa10ac0038f7b1a2a3b146c3812d02da0ecc3c082a88073115c0ac8e711f3e05047e4401b803a000c0068051074e094c1288045079e3b5c1c4838706f600a48d1919b0cb600bc1c8938f28463ee415b93610392038c2508053007205d465686fb08ae195c2a7801b07c2030c09c8540807306b40c6859b0a421a243d587210f5a1d9434085550856001c020836900720d4a020c7ab0e421ecc35687ad0eca0d3c3ff805b0996010202dc139007204bc1b487ff0082141486780f703ae1fbc0ff8fe923e10146001800d04a2011401491a3073201440e384d880a301141cc800d0006094400e83cf07120e1c8d1868100a23ee415b80fd090613f435284a10b3605242aa8f9102b20f82029c61b24b10146022800d000609441c4838702723ee415b859b09f90116014800d005e011493383a503ea1fec01080511efa14c47bd405191ae3df2022c02925c2000c8d1802f0d02014c3fd859f008a0e8c0f6818100b613dc02883e5003e0584151405b80060034014802f0ff60e8c0c092e10b3e07c425a805b003e175c05785bd0245016e006919b0a421a243d986ad005200bc3fd83a303024b842cf81ed05d21a7430280ab039609e2029c00d060e0c04014869d003a167440a870d011e20b438f8364808b003418080290d3a4b8400e80032336196c01787fb0b3e03440f8818d008a300402988fb0c3d014e32d85d126ea1c02022c02900060034970869d233644a41ca40298006192c01485d2804f009c2434029800600348cd864b0cea175402280ab04a200744058677234600bc1e2802908560f941f3856b000e160409c82171cb6065c34487ad0f6a1d543ba90e72726433c65b8e19197100a6001800d2336192c33a85d5008a02ac18382ab01c219dc00e91a305361a04877909300a204e47db8ec7200a3e7c73882c700ca014c019869708fe01ec7f89011201a00a47b181db0db1014e1cb811080a313dc2aa40458cee1a6493383a503ea3df42828d14808302b461e8b9b0f0230fa01cc04301e23a0c015c12d1679009e22d85010b52345200ec003001a466c017801d0006003401391a3005e00ac01a8580804f000c006919b005e009c00ec0050039009e236800b0f661c1c1c28003001a0a6c1ac930b103e0d341d083bd011a097c04f82e904860a14062401d93361202006c003001a4e3c49b400d801a000c32d91db126d003649b8035005e000c00f918d1e0a003432d801d0ca217bc05a803900a2085c0e58e570eee4dc200ec02f0006007c006865b2846009c8c6801c804f085c001801f231a00bc3fc8027026e21ca013c003003e508c006865b04aa4b5c1188039076a19ec0b7401d8bc6011476a400d926e000c28889370cee000c02d86790cea00bc1c881ad271e2a9c5518099052200340218209003a0dac0968b02803b2a6454b845d0b510036006836906320dd426384031579004e27789d50179000e0018013003a01041058027153a07b44184027800601041058389002600742ce89a50b5a0ba406f8027005e0bfc8ce806b00d2014c24c8629110612ec34387ad0f661d9435680610cea1a7430280a480c30e8c21493a900c1029631382f081430efc2344041802600740208a9c8117073c91881d28083000c10b804080f719dc1ce812880830104001802f119a0e941d185e709424b843268643205201ac0348053093201ec5ac84ba80f7423c030c1cb02fa0b22020c003042e009c009801d000600bc4668041019e018404a80b10666166c4d281390d0e1eb4394876500f60da455c8c5680f70d4c5b781c5008611e45a2406b856201a2030c003070e004c00e802f034e15fc2be806103960a541cb80690932))) (q (q (ReplayFast.packedGroup 6 0x44000802720861a4c015801f166d00ae0088001004e410c037800d0cb6196432e83f5087a15542d08df31bee18246f340279bda000400684351bed007e9bd8484803737141508db280270034349865b0cba37dc693842d1bce0fd42e08613009a1222000c3390856007c01480010206041407f8457004e0cec1958013053600aa009c65b0cb2095c127801b1a2636340c08175002500ae3498d271b4235146ed87a1030206e43c94001805e00a400f842b0c8a190c0128ded0bc20a6c00080330bce00ac10785db0bea13fc16d802d045237142ee85991bbe07b42358d8b1be60a3c3879334806700a401283010bc2007c019827b094a4aca019c029003e37b432286430cb217d46df8b8b0bbe4b8434d8dfa805f00a4321802500020c5416b915a803f197400384a1003e009c01283010022038c0ea83910c86177434e8ddf03e207b403b8d791b1636fc3b582cd06fd00ae32183950075009e1838024803f1964593401b8cb6196412b82248023004419c80890022006c32d865904ae00a41278da5073a196c12b8659049e36344d9801106721a4c3218593032603fc699808b1c3e39640d88d7c8037009c008c01f0cb21974008801b000e182a008c01f005e0004008864505ae1f4c135869b26b9006e00f802f0002173c40b829b005619641b080110c86373c2c9833527d2364c1dc87d31bae076ca25826b1a72017c7c9801b00660b34198841b0f5235bc6ea8519093a1142017c65906c2196c32e82571b4a001c127401f803e00ae43180dc803f192400f82d705aa397a00fc32b0022142432d8647005600049d690f104ae418c18793b1077203940ad89b71a16003400f8d091a2634446868d23007a0acc0fd81d9095a460404d401f8056000483193b1275a0ee44db86470022056c685802f001a43c41958693003e367421f8d9f0302058c49c401f8c8e0044685800d0cb6095c87885090cba007c6d78d331ad610fc21d8d831b6236a4370818107ea1b046a7846d1c7d007e32380111a16003483189b727624eb432d86430cb2197412781fb003e13342f48137030237d428f843b0d8e3792017c00d0cb6095c32e8d931bae346c6d2843b086a07ec6e88dd3099a0fd41d88056805716e419580110a120c543e987cb01ca00bc015800d1b4237dc2868ddb0bda0cfc1a18dfb1bbe35e424a82d100c500ae323802a805f191c00d802b8836179200dc65b00e60a6c32e800d1bee3514693843b0d62379c1e087d711c500462ce802b005200946ed83970022006c32192e10bcd00ae008801b0a12190c2e7833b1bb60cac0ad8d79066a36840ec814d208e1ae401582d90f961f4c00e8d271a8a10ac66f402b865614243218dfb0d3a35b419f88151b7e37dc07282cf092a018a014c65d000d006e048809301a603546e28df30c3e37ec2fe84dc802319740088007003500460088029262643cc1dc40298022040c0008337214500766fb8d27003a0032008c011004f0c3419c8336804b196c12b86590cdd007628690ed0876379a00dc0010cb61964795890f1b65004600d80110002196c32c825706c2512c7c98da504fe21e200dc64900221f2472f40118002006c00882d504ee005c01685450cb6197400683fb1bce349c35084311bd9006e16a86430c8e12f40818017004a020413d830f02b6422449880a280230b54000801104f5004e6b587c11a9d004604b8649133a457c3c4400d81b64de40018ea2801705941a94007801e001c001800d00164422006c01d00220032005c01d271e004c001800b164a006c013859301e5002e00e938f0016000c00981510f661ab4592801b1432009c0798049098a010c28493070181009e00583690f6a1dd40a88b250036057c70c401d801a004c001801c803f14cc0ab401da212081c8848bd30192133c1e287a50037044c0994013801e23b4007800d110a001c076858f0af2468c2c3805d0026006c81483f5003a38d42c6820c803b15e42c591a300ba478408b401b910a15e42c58219234601746fc81b3030206241fa81e31a4e379c391843123c237b2009c8850af210ac8d18ddb20520fd42bc858b0432163c2158587007e022c39191e11c6e0f52007c0031e8100360018072800f000c00740058b2a0f82001c0070036004c001800d233619e41c28d85000a019c40e4007803604e40098003001a468c0038511233616342c785ab003a1c7c2f383a50d3613244ca401d800e163c2c68003001a468c0f48251002613fc1d183a70d321a6c2f3874f1015006e2c580068027088c003c003000e004c05b80070052000c0068e37279204ec26c4013800e000c00680130d4a007c128801b21de384c93194468037000c00686a5003e0944014801d27f20f9c40584050a9602e42de80268027001c001800d0026090c00d8e3702760aea00dc0030486294400f40138056006c003806f003a000c006919b005e0e4434487ad0f661ed438c87550e0e1dd41b4834f002649941bb8041007202746244041869e006c001800d2336345461f938f1c32305a01cc505219e453442e4013974e2e6c5cc8a13173a198c28290cf10ba132c3f780130512075c07a810d09560bb4041402b801a466c00d801d25e61a1c3da87750f5a1d943aa8353038a00bc70c802b007225445818b01160a06bc0094039801a0d4c8cd81c50036) (ReplayFast.packedGroup 6 0x1a015d36f000d009e0118f40804b4424011d253000d008690e8006803f015c33380530eda050a00cc0191cba0184732401da006017c737401980b601747fb4017a49a001e0258009000e011c010801f0046142401385a1002a005c01f801900763cfc971801c8047009402680070056001c1b480270076005400f85a10032011401f8059098e00845eb80631d2e1da402887470046019423b402b86d20102013d423008e001a006c0530019007e00b801f06a5005e1b48007809a013c00f8039002a00dc010834f0096001c02885b70c0e005401b803500660c7c0134007804200e4025834f0086019c018859b121a005401b84b1005e001c8d18023000600ac4978016800f009c01e800707a6092c0428779122a0494001809502c5010e01080390096005401b834f096200f40218049000e01a4018802723261dec411802d065a085c2b381b680d31f84003404980860d3c8d19423000601249714017802e00ac873406388ba018a033d06f0a7a012a032c3d3000d00661a980190a29018e00b915d233211da00fc01f00950036220800c80c310b4006405f8862003202ec4350019016e21d800c80af12cc0064053880e0032016c529001900ae297800c800715cc001402580ae014a011c11d03290066258803e802b005433c933d00ad005602b866d0d1a41849a28023005a017400c80152656009402d401980ae150c33693450b3a003402f802300560064039402b80561e7202ec0570cda01748304025804a0fea02fd25300ad00b602b866d22b200b202ec54d00ad00b602b92fb00ae19b43469061004600b41fa934520d2016e8f08189059101662c9800280af013c8cd804c80ab12b40064007800e1a2a029c0071a6101460038b8a809f001c593404d800e0f22025c00707b90126003887c808f001c66d4045800e219a021c007188101060038b6a807f001c5a6403d800e2c4201dc00716b900e60038c24806f001c6324033800e2ea2018c007186500be00388c0804f001c5174021800e080c631400f87661e32003c00f2846001a00ec0270005006e1b480468033151c2cd842b0042233410e806d01ae13a200bc3cd0019005600b80150032006c19284e5003900060008a40805b0004835402b80023532014c0010c69009e00088c2804b0004600401f8002476a00ec0010cad006e00b80190b890026000902880070024929801b00061dc200dc36706de2c12001c0032741004e257800c80230f4400640018022376c0c18693003614840be85af00260004317801b0d26196432e8dfb1b9a37dc3c986230232142466440138022376c009865b04ae012c8be817d0002013c0b880fb1e56060c04f801f0c86192427183570039004e6ed80110312004c00f80290022196c32c865d1bf200942248db31bce13ac2c48b5c804b004c6fc8119024a376c0088693030605c403e85af19f5007e0088001004a049c00f4025a892004200fc0111c6e00446ed817d02e2062400f800d00521a4c32c865d03a60094013802b1b1a34cc6d881b90eba0462015c0290cb6196412740278002353c6aa82a71d01009600680110cb6190c32c865d0c8e2b7c56a84c107a2358c6ad8525009a1b1c28f8ada803f376c0c18010803b004403f8ddb02e2062400086591bde1fb40e6401b9bb600440c48df88027376c008869302fa1e4a008c011000218ca008c0011b9a007c00e80130022006c6938df700021e1c35880010cb6095c43482290bb601e435990a904d236fa00fc011005a349c1408dbe803b000432d801d04ae08cc87b829b22fa016400f8dc91a3234dc0128dc6803f007c00e823322fa016432d8257053643dc0088d27050236ec69a8db9004b11d421d8d3a803f007487b823322fa016402a80310cb6095c14d80110002007c0758d270d26123432d865d004a36ec6a08de305821f1c2158075089a1aec35484a8804b379c11c86b50d8245b46a2401f8002372468c8d371b8e1f3c11c401d8002373400dcd27002236fc0098011078236cc01b85db287a1bf485486c10d661bb4215850d1bee007c11c93f0802700440008d271b9a37dc6df878705820a044a386231bf60074215801311b237cc00d8db3049245ac19586bb06761aa41c882a505f5006e32d825721ee0a6c6a28b8d21d60842009c0011b9a0a0416087871b8a006c117802900260cac1b140138cb228440008dcd06760e441b487088023000432d865904be004c9078d271b9a37dc00d80111b660ad4141824f13e627c44f7862309710046000865b0462004200dc65b0536095c00d40138026009c32e80070049004e016865b0bda349c6fb8dfb00be188c4a382831bb636cc358802b0b4e427c0098de71a8a377c0178d78804f349c0138dec805f11d40f08086804f00b42ed80011bee1434006845300560aec6d98169006e009c6f99117220d00b60008dcc805701640b3402785061faa00fcdb30002373432d865905763514039824f05fe11b470740138002196c118834305b600464348256800300040088027005613d400f80128057007c00080110c8a190c01592db1a4e0064816402b804e007c0008011084e004e6f68d271c6e43bc0094027803e00040068011004e349c08191190102379c00c84251bda10bca158df8804f007c00086450c8617cc9598d270206020400c810e803f)) (q (ReplayFast.packedGroup 4 0xcc00380050002005c290802f06de002c5ad9075001f005c02980310056012c1e2800d80520062003c005005e0162002c001006200ac0178027000a00340078353000e4784028801b20063e745ee82610091006e017801b06a5001e01980310056001a007c033002e014c018802b00ae001c00b852123c20072006c033004e000400b805300621484017802b0012001c8f0800d001e015c00ec01d20e9003e0178cee801b3df4022801f001d0016002800910e10016019802f0002009c00b8053006214840158005000e478400e90e70eae1d5439e876f001a0134027402780660092000c02700120002001c0570b4900060198017005a014c015804b006e006401380030d9e000201bc0310056012c014c4a10051004e02a8043002600da019c033002d00860d9802080a70624010402d830e008200cc4530031001e0298acd000d006600c802c80ab015c02a804080b306641a9404986de0122016c01d1ff500365278a53149600b400640078936001a029c28b000d01462d980068047008c592404f8046269a026ceb3000d012e33680068093008c64940478046326a022c0231215010e0118c788083008c63e403f80462c7a01ec023193900ee0118ae48073008c5d640378046325a01ad32b000d00ce2a68006806341a4003402f863a) (ReplayFast.packedGroup 3 0xa8035002e14840188001000a008c005800706de0c6401780450cd6107c01980450996009402b8009235a000c3b78773008e1e8c35685fb0c49001e0198521005e0d4c02b800f001a28040038a08801f00cc0128007007d003601783530a420032005c023002e1484017802b00160d4c4fb803b001b015c17b83ca801700cc012803300460014000801700a600c4017802b0096002c1fa800c801714dc2908375001200e45548373004225e2004c057000f004483a4005800a001c0048994800f00140008031005e001c02280410026003c413803c800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27833 : (runProg 6 (evenMask 217) (s27833,get4 s27833 0) p27833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h104 h111 h116 h117 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4150 u84 84),(R Z7823 u104 104),(R u1 Z3 1)⟩,⟨(R Z780 u12 12),(R (R Z5078 u84 84) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1765,(R Z5519 u93 93),Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),Z6716,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z190 u84 84),Z4340,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z976,(R (R Z5179 u84 84) u117 117),Z976,Z976⟩,⟨Z1957,Z5610,Z1957,Z1957⟩,⟨Z3071,(R (R Z6899 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z365 71),Z4638,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1210,(R (R Z5330 u90 90) u93 93),Z1210,Z1210⟩,⟨Z2185,(R Z5847 u117 117),Z2185,Z2185⟩,⟨Z3503,(R (R (R Z7165 u52 52) u104 104) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z588 76),(R Z4966 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1584,(R Z5401 u90 90),Z1584,Z1584⟩,⟨Z2396,(R Z6254 u28 28),Z2396,Z2396⟩,⟨Z3784,(R (R (R Z7559 u52 52) u104 104) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4248,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z801 76),(R (R Z5106 u84 84) u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1813,(R (R Z5538 u93 93) u117 117),Z1813,Z1813⟩,⟨Z2878,Z6782,Z2878,Z2878⟩⟩,⟨⟨Z272,(R Z4382 u93 93),Z272,Z272⟩,⟨(R u30 Z1081 30),(R (R Z5204 u90 90) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5661,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3319,(R Z6941 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4907 u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5347 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z6002,Z2242,Z2242⟩,⟨Z3572,(R (R Z7288 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z632,Z4984,Z632,Z632⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5425 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2454,(R (R Z6342 u52 52) u116 116),Z2454,Z2454⟩,⟨Z3833,Z7629,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4276 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z5125 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u52 52),(R Z5557 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6829 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4416 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z5233 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2056,(R Z5728 u117 117),Z2056,Z2056⟩,⟨Z3373,(R Z7017 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z493,Z4928,Z493,Z493⟩,⟨Z1373,(R Z5365 u90 90),Z1373,Z1373⟩,⟨(R u76 Z2275 76),(R Z6082 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3663,(R Z7378 u104 104),Z3663,Z3663⟩⟩,⟨⟨Z683,Z5012,Z683,Z683⟩,⟨(R u65 Z1704 65),Z5457,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z6454 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z3911 u90 90),(R Z7713 u104 104),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4304 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R Z5151 u84 84),Z926,Z926⟩,⟨Z1898,(R (R Z5581 u93 93) u117 117),Z1898,Z1898⟩,⟨(R u57 Z3020 57),(R Z6864 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4548,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5310,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5796,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3424,Z7069,Z3424,Z3424⟩⟩,⟨⟨Z545,(R Z4946 u90 90),Z545,Z545⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5383 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6150 u104 104),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3732,(R (R (R Z7481 u52 52) u104 104) u116 116),Z3732,Z3732⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5057 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z5491,Z1746,Z1746⟩,⟨(R Z2635 u52 52),Z6602,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z4069,(R (R Z7759 u28 28) u104 104),Z4069,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4170 u84 84),(R (R (R Z7835 u52 52) u104 104) u116 116),(R u1 Z12 1)⟩,⟨(R u76 Z785 76),(R (R Z5082 u84 84) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1779,(R Z5524 u93 93),Z1779,Z1779⟩,⟨Z2828,Z6732,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5190 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5619,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6920,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4662,Z387,Z387⟩,⟨Z1223,(R (R Z5334 u90 90) u93 93),Z1223,Z1223⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨Z3519,(R (R Z7213 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z592 76),(R Z4970 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u127 Z1589 127),(R Z5409 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u111 Z2432 111),Z6278,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3801,Z7581,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4258 u90 90) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R (R Z5110 u84 84) u93 93),Z811,Z811⟩,⟨Z1817,(R Z5543 u93 93),Z1817,Z1817⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6796 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z289,(R Z4387 u93 93),Z289,Z289⟩,⟨(R u30 Z1093 30),Z5216,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2036,Z5667,Z2036,Z2036⟩,⟨Z3326,Z6967,Z3326,Z3326⟩⟩,⟨⟨Z459,(R Z4911 u84 84),Z459,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5352 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2247,Z6026,Z2247,Z2247⟩,⟨Z3620,(R Z7297 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z650 u93 93),Z4988,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1659,(R Z5429 u93 93),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),Z6370,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3854,(R Z7648 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4283 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z877,(R Z5138 u84 84),Z877,Z877⟩,⟨Z1848,(R Z5563 u93 93),Z1848,Z1848⟩,⟨(R u121 Z2953 121),(R Z6840 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4440,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z5241,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),Z5758,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3380,Z7037,Z3380,Z3380⟩⟩,⟨⟨(R Z515 u12 12),Z4932,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1381,(R (R Z5369 u90 90) u117 117),Z1381,Z1381⟩,⟨(R u76 Z2281 76),Z6102,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3677,Z7398,Z3677,Z3677⟩⟩,⟨⟨Z696,(R Z5017 u117 117),Z696,Z696⟩,⟨Z1718,Z5462,Z1718,Z1718⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6514 u104 104),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3955,(R (R Z7728 u52 52) u116 116),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4314 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,(R Z5158 u84 84),Z940,Z940⟩,⟨(R Z1922 u117 117),Z5588,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3033 57),(R Z6869 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4558,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5316 u90 90),Z1182,Z1182⟩,⟨Z2138,(R Z5803 u117 117),Z2138,Z2138⟩,⟨Z3430,Z7075,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z576 76),(R Z4950 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5387 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u111 Z2336 111),Z6174,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3738,Z7494,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z742 71),(R Z5063 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,Z5501,Z1753,Z1753⟩,⟨Z2655,(R Z6634 u104 104),Z2655,Z2655⟩,⟨Z4086,(R Z7777 u104 104),Z4086,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4182 u84 84),(R (R Z7851 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u76 Z791 76),(R (R Z5086 u84 84) u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1790,(R Z5529 u93 93),Z1790,Z1790⟩,⟨(R u127 Z2856 127),(R (R Z6746 u52 52) u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4370 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R Z5196 u90 90),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z5632,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3121 u116 116),(R Z6927 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4696 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1230 u84 84),(R (R Z5338 u90 90) u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2212 u47 47),Z5970,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3545,(R (R Z7246 u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z596 76),(R Z4974 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1606,(R Z5415 u90 90),Z1606,Z1606⟩,⟨(R u111 Z2438 111),Z6302,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3808,(R Z7593 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z35,(R Z4262 u90 90),Z35,Z35⟩,⟨(R u65 Z840 65),(R Z5115 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5548 u93 93),Z1822,Z1822⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6808 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z293,(R Z4394 u93 93),Z293,Z293⟩,⟨Z1114,(R Z5225 u93 93),Z1114,Z1114⟩,⟨Z2044,Z5687,Z2044,Z2044⟩,⟨Z3339,(R Z6987 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z467 76),(R Z4919 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1358,(R Z5356 u90 90),Z1358,Z1358⟩,⟨Z2254,Z6042,Z2254,Z2254⟩,⟨Z3641,Z7303,Z3641,Z3641⟩⟩,⟨⟨Z654,Z4995,Z654,Z654⟩,⟨(R u65 Z1689 65),Z5443,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z6386,Z2507,Z2507⟩,⟨Z3861,Z7674,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4290 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R Z5142 u84 84),Z897,Z897⟩,⟨(R Z1866 u104 104),(R (R Z5568 u93 93) u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2961 121),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4458,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z5270,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2102 57),Z5769,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3386,Z7056,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4938 u90 90) u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1390,(R Z5374 u90 90),Z1390,Z1390⟩,⟨(R u76 Z2287 76),Z6118,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3696,Z7416,Z3696,Z3696⟩⟩,⟨⟨(R Z703 u94 94),Z5027,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,Z5471,Z1726,Z1726⟩,⟨Z2596,(R Z6538 u28 28),Z2596,Z2596⟩,⟨(R Z4057 u90 90),(R Z7742 u28 28),(R Z4057 u90 90),(R Z4057 u90 90)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4322,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z958,(R Z5166 u84 84),Z958,Z958⟩,⟨Z1928,Z5593,Z1928,Z1928⟩,⟨(R u121 Z3047 121),(R (R Z6879 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4582,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1193,(R Z5320 u90 90),Z1193,Z1193⟩,⟨(R (R Z2161 u46 46) u58 58),Z5814,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3469,Z7100,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z580 76),Z4956,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5392 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2382 126),Z6202,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3760,(R (R Z7510 u52 52) u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5068 u84 84),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1757,(R Z5511 u93 93),Z1757,Z1757⟩,⟨(R Z2660 u116 116),Z6658,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R (R Z4125 u84 84) u90 90),(R (R Z7792 u52 52) u116 116),(R (R Z4125 u84 84) u90 90),(R (R Z4125 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4200 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z797 76),(R (R Z5102 u84 84) u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1797,(R Z5534 u93 93),Z1797,Z1797⟩,⟨(R u127 Z2860 127),Z6772,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z268,(R Z4375 u93 93),Z268,Z268⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5200 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z5636,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z6934,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4716 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5343 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2222 111),Z5986,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3564,(R Z7273 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z606,Z4979,Z606,Z606⟩,⟨Z1638,(R Z5421 u93 93),Z1638,Z1638⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6322,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3828,Z7614,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4267 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z5120 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R Z5553 u93 93),Z1829,Z1829⟩,⟨(R u57 Z2941 57),Z6814,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z297,(R (R Z4407 u93 93) u117 117),Z297,Z297⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5229 u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2052,Z5708,Z2052,Z2052⟩,⟨Z3355,(R (R Z6996 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z479 76),Z4924,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1365 u28 28),(R Z5360 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2269,(R Z6062 u28 28),Z2269,Z2269⟩,⟨Z3647,(R Z7353 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z663,Z5005,Z663,Z663⟩,⟨(R u65 Z1698 65),Z5452,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),Z6418,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3866,(R Z7693 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4295 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5146 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5574 u93 93),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6858 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4526,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z5279,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R Z5783 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,Z7061,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z526 76),(R Z4942 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u76 Z1426 76),(R (R Z5378 u90 90) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6134,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3713,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z710 7),(R Z5038 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6554 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z4064,(R Z7750 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4330,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z967 u84 84),(R (R Z5174 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5601,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6891 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4596,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1201,(R Z5325 u90 90),Z1201,Z1201⟩,⟨Z2175,Z5825,Z2175,Z2175⟩,⟨Z3475,(R (R Z7126 u52 52) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z584 76),Z4960,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5397 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2390 126),(R (R Z6226 u52 52) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3775,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3775,Z3775⟩⟩,⟨⟨Z773,(R (R (R Z5074 u84 84) u90 90) u93 93),Z773,Z773⟩,⟨Z1761,(R Z5515 u93 93),Z1761,Z1761⟩,⟨Z2665,(R (R Z6694 u52 52) u116 116),Z2665,Z2665⟩,⟨(R (R Z4134 u84 84) u93 93),(R Z7808 u104 104),(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4154 u84 84),(R (R (R Z7825 u52 52) u104 104) u116 116),(R u1 Z5 1)⟩,⟨(R Z781 u12 12),(R (R Z5079 u84 84) u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1767,(R Z5521 u93 93),Z1767,Z1767⟩,⟨(R (R Z2744 u54 54) u61 61),Z6724,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z194,Z4342,Z194,Z194⟩,⟨Z982,(R Z5181 u84 84),Z982,Z982⟩,⟨Z1968,Z5611,Z1968,Z1968⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6901,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4644,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,(R (R Z5331 u90 90) u93 93),Z1212,Z1212⟩,⟨Z2186,Z5850,Z2186,Z2186⟩,⟨Z3505,(R (R Z7168 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z589 76),(R Z4967 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1585,(R (R Z5404 u90 90) u117 117),Z1585,Z1585⟩,⟨(R u111 Z2428 111),Z6262,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3787,(R (R Z7562 u52 52) u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4254 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z803 76),(R (R Z5107 u84 84) u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1814,(R Z5539 u93 93),Z1814,Z1814⟩,⟨Z2888,Z6786,Z2888,Z2888⟩⟩,⟨⟨Z285,(R Z4383 u93 93),Z285,Z285⟩,⟨Z1082,(R Z5205 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z5663,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z6942,Z3321,Z3321⟩⟩,⟨⟨Z436,(R Z4908 u84 84),Z436,Z436⟩,⟨(R u121 Z1277 121),(R (R Z5348 u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,(R Z6010 u104 104),Z2243,Z2243⟩,⟨Z3579,(R (R Z7292 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z646 u93 93),Z4985,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5426 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2472,Z6354,Z2472,Z2472⟩,⟨Z3835,(R (R Z7632 u52 52) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4278 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R Z5127 u84 84),Z864,Z864⟩,⟨(R Z1842 u52 52),(R Z5559 u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2949 121),Z6832,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4422,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5237,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z5740,Z2083,Z2083⟩,⟨Z3375,(R (R Z7020 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z509,Z4929,Z509,Z509⟩,⟨Z1375,(R Z5366 u90 90),Z1375,Z1375⟩,⟨Z2276,Z6086,Z2276,Z2276⟩,⟨Z3671,(R (R Z7381 u52 52) u116 116),Z3671,Z3671⟩⟩,⟨⟨Z687,Z5014,Z687,Z687⟩,⟨Z1706,Z5458,Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z6478,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3931,(R (R Z7716 u52 52) u116 116),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,(R (R Z5153 u84 84) u117 117),Z928,Z928⟩,⟨Z1919,(R (R Z5582 u93 93) u117 117),Z1919,Z1919⟩,⟨(R u57 Z3021 57),Z6865,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4554,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R (R Z5313 u90 90) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5797,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,Z7070,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z573 76),(R Z4947 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u30 Z1455 30),(R Z5384 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u111 Z2322 111),Z6154,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3733,(R (R Z7484 u52 52) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5059 u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1749,Z5492,Z1749,Z1749⟩,⟨(R Z2637 u52 52),(R Z6610 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z4076,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4172 u84 84),(R (R Z7838 u52 52) u116 116),(R u1 Z14 1)⟩,⟨Z787,(R (R Z5083 u84 84) u90 90),Z787,Z787⟩,⟨Z1787,(R Z5525 u93 93),Z1787,Z1787⟩,⟨Z2829,Z6733,Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4360,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z5193 u90 90),Z1023,Z1023⟩,⟨(R Z1975 u118 118),Z5623,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6922 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4666,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R (R Z5335 u90 90) u93 93),Z1224,Z1224⟩,⟨Z2198,Z5958,Z2198,Z2198⟩,⟨Z3521,Z7220,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z593 76),(R Z4971 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u127 Z1597 127),(R Z5410 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R (R Z6286 u52 52) u116 116),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3803,Z7584,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4259 u90 90) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5544 u93 93),Z1818,Z1818⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z6799,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z290,(R Z4388 u93 93),Z290,Z290⟩,⟨Z1103,(R Z5222 u93 93),Z1103,Z1103⟩,⟨Z2038,Z5670,Z2038,Z2038⟩,⟨Z3327,(R (R Z6969 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z460,(R Z4912 u84 84),Z460,Z460⟩,⟨Z1341,(R Z5353 u90 90),Z1341,Z1341⟩,⟨Z2248,Z6030,Z2248,Z2248⟩,⟨Z3633,Z7298,Z3633,Z3633⟩⟩,⟨⟨(R Z651 u93 93),Z4989,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),Z5434,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2481 111),Z6374,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3858,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4284 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z879,(R Z5139 u84 84),Z879,Z879⟩,⟨Z1853,(R Z5564 u93 93),Z1853,Z1853⟩,⟨(R u121 Z2955 121),(R Z6841 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4442,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z5245,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z5759,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,(R (R Z7051 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z517 u12 12),Z4934,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1384,(R Z5370 u90 90),Z1384,Z1384⟩,⟨(R u76 Z2283 76),Z6106,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3689,Z7400,Z3689,Z3689⟩⟩,⟨⟨(R Z699 u94 94),Z5019,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1720,Z5464,Z1720,Z1720⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6518,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3963,(R Z7737 u28 28),Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4315 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z941,(R (R Z5161 u84 84) u117 117),Z941,Z941⟩,⟨(R Z1923 u117 117),Z5589,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3034 57),(R (R Z6872 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4562,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1187,(R Z5317 u90 90),Z1187,Z1187⟩,⟨Z2151,Z5804,Z2151,Z2151⟩,⟨Z3441,(R Z7077 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z577 76),(R Z4952 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5388 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2346 u125 125),Z6178,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3756,(R Z7496 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z745 71),(R Z5064 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,Z5506,Z1754,Z1754⟩,⟨Z2657,Z6638,Z2657,Z2657⟩,⟨Z4094,(R (R Z7780 u52 52) u116 116),Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4184 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z794,(R (R Z5088 u84 84) u93 93),Z794,Z794⟩,⟨Z1793,(R Z5530 u93 93),Z1793,Z1793⟩,⟨Z2857,Z6757,Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4371 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5197 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1984 7),Z5633,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3205 126),Z6928,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4698,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1231 u84 84),(R Z5340 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2213,Z5974,Z2213,Z2213⟩,⟨Z3546,(R Z7253 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4975 u93 93) u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1614,(R Z5418 u93 93),Z1614,Z1614⟩,⟨(R u127 (R u111 Z2439 111) 127),(R Z6310 u28 28),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3823,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4263 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z5116 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R Z5549 u93 93),Z1823,Z1823⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z6809,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z294,(R Z4396 u93 93),Z294,Z294⟩,⟨(R Z1123 u94 94),(R Z5226 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2047,Z5691,Z2047,Z2047⟩,⟨Z3351,(R (R Z6990 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z470 76),(R Z4921 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1362 u28 28),(R Z5357 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2256,Z6046,Z2256,Z2256⟩,⟨Z3642,(R (R Z7305 u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u30 Z655 30),Z4997,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1692 65),Z5444,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R (R Z6394 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3862,(R (R Z7676 u52 52) u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4291 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R Z5143 u84 84),Z909,Z909⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5569 u93 93),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2962 121),Z6849,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4464,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z5274,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),Z5771,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3388,Z7057,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z522 76),(R Z4939 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1391,(R Z5375 u90 90),Z1391,Z1391⟩,⟨(R u76 Z2288 76),Z6122,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3707,(R (R Z7421 u52 52) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R Z704 u94 94),(R Z5032 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,Z5474,Z1729,Z1729⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6542 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨(R Z4058 u90 90),(R (R Z7743 u28 28) u104 104),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4324,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z961,(R (R Z5168 u84 84) u117 117),Z961,Z961⟩,⟨Z1931,Z5596,Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R (R Z6883 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4584,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1195,(R Z5321 u90 90),Z1195,Z1195⟩,⟨(R (R Z2162 u46 46) u58 58),Z5818,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3470,(R (R Z7105 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z581 76),Z4957,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5393 u90 90) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2384 126),Z6206,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3761,(R Z7512 u28 28),Z3761,Z3761⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5070 u84 84),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1758,(R Z5512 u93 93),Z1758,Z1758⟩,⟨(R Z2661 u116 116),(R (R Z6666 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7798 u104 104),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4222,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z798,(R (R Z5103 u84 84) u93 93),Z798,Z798⟩,⟨Z1799,(R Z5535 u93 93),Z1799,Z1799⟩,⟨(R u127 Z2868 127),(R (R Z6777 u52 52) u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z269,(R Z4376 u93 93),Z269,Z269⟩,⟨Z1076,(R Z5201 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5639 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u111 Z3257 111) 127),(R Z6936 u28 28),(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4722,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5344 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2226 111),(R Z5990 u28 28),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3568,(R (R Z7276 u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z620,Z4980,Z620,Z620⟩,⟨Z1640,(R Z5422 u93 93),Z1640,Z1640⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6326,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3829,(R (R Z7616 u52 52) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4272 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z5121 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R Z5554 u93 93),Z1831,Z1831⟩,⟨(R u57 Z2945 57),(R (R Z6816 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4408 u93 93) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5230 u93 93),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2053,Z5715,Z2053,Z2053⟩,⟨Z3357,(R Z6997 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z481 76),Z4925,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1366 u28 28),(R Z5361 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2270,Z6070,Z2270,Z2270⟩,⟨Z3651,(R Z7358 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u30 Z664 30),Z5007,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1700 65),Z5454,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R Z6430 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3868,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z87,(R Z4296 u90 90),Z87,Z87⟩,⟨(R Z915 u90 90),(R Z5148 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R Z5575 u93 93),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6859,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4534,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5283,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z5786,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3415,(R Z7063 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z529 76),(R Z4943 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1427,(R Z5379 u90 90),Z1427,Z1427⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6138,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3716,(R (R Z7459 u52 52) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z713 7),Z5039,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1741,Z5488,Z1741,Z1741⟩,⟨Z2613,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2613,Z2613⟩,⟨(R Z4066 u93 93),(R (R (R Z7752 u28 28) u52 52) u116 116),(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4332,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z968 u84 84),(R Z5175 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5602,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3058 121),Z6892,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4610,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1203,(R (R Z5327 u90 90) u93 93),Z1203,Z1203⟩,⟨Z2177,Z5841,Z2177,Z2177⟩,⟨Z3498,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z585 76),Z4961,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1553,(R Z5398 u90 90),Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6234,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3776,Z7532,Z3776,Z3776⟩⟩,⟨⟨Z774,(R (R Z5075 u84 84) u90 90),Z774,Z774⟩,⟨Z1762,(R Z5516 u93 93),Z1762,Z1762⟩,⟨Z2731,(R (R Z6710 u52 52) u116 116),Z2731,Z2731⟩,⟨(R Z4138 u84 84),(R (R (R Z7810 u52 52) u104 104) u116 116),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4162 u84 84),(R (R Z7828 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R Z783 u12 12),(R (R Z5080 u84 84) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1770,(R Z5522 u93 93),Z1770,Z1770⟩,⟨Z2825,(R Z6726 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4344,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5183 u84 84) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5615,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6915 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4650,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1217,(R (R Z5332 u90 90) u93 93),Z1217,Z1217⟩,⟨Z2187,(R Z5857 u117 117),Z2187,Z2187⟩,⟨Z3509,Z7173,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z590 76),(R Z4968 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u127 Z1586 127),(R Z5405 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u111 Z2429 111),Z6266,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3789,(R (R Z7566 u52 52) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4255 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z804,(R (R Z5108 u84 84) u93 93),Z804,Z804⟩,⟨Z1815,(R Z5540 u93 93),Z1815,Z1815⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6788 u104 104),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z287,(R Z4384 u93 93),Z287,Z287⟩,⟨(R u30 Z1087 30),(R Z5206 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5665,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3323,(R (R Z6944 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z440,(R Z4909 u84 84),Z440,Z440⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5349 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2244,Z6014,Z2244,Z2244⟩,⟨Z3611,Z7294,Z3611,Z3611⟩⟩,⟨⟨Z647,Z4986,Z647,Z647⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5427 u93 93) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6362 u28 28),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3837,(R (R Z7641 u52 52) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4279 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z868,(R Z5128 u84 84),Z868,Z868⟩,⟨(R Z1844 u52 52),(R Z5560 u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2951 121),Z6835,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4432,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5238,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z5754,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,(R (R (R Z7029 u52 52) u104 104) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z512,Z4930,Z512,Z512⟩,⟨Z1376,(R Z5367 u90 90),Z1376,Z1376⟩,⟨(R u76 Z2277 76),(R (R Z6094 u52 52) u116 116),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3672,Z7384,Z3672,Z3672⟩⟩,⟨⟨Z689,Z5015,Z689,Z689⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R Z2556 u117 117),(R (R Z6486 u52 52) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3939,(R (R Z7721 u52 52) u116 116),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,(R Z5155 u84 84),Z932,Z932⟩,⟨(R Z1920 u117 117),(R Z5584 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3022 57),(R (R Z6867 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,Z4555,Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5314 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,Z5799,Z2131,Z2131⟩,⟨Z3427,(R Z7072 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4948 u90 90) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1461,(R Z5385 u90 90),Z1461,Z1461⟩,⟨(R u111 Z2323 111),(R (R Z6162 u52 52) u116 116),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3735,(R (R Z7488 u52 52) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z739 71),(R Z5060 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1750,(R Z5495 u117 117),Z1750,Z1750⟩,⟨Z2639,Z6614,Z2639,Z2639⟩,⟨Z4080,(R (R (R Z7764 u28 28) u52 52) u116 116),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4176 u84 84) u117 117),(R (R (R Z7844 u52 52) u104 104) u116 116),(R u1 Z16 1)⟩,⟨Z788,(R (R (R Z5084 u84 84) u90 90) u117 117),Z788,Z788⟩,⟨Z1788,(R Z5526 u93 93),Z1788,Z1788⟩,⟨(R Z2849 u63 63),Z6741,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4362,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R (R Z5194 u90 90) u93 93),Z1032,Z1032⟩,⟨(R (R Z1976 u104 104) u118 118),Z5625,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6923,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4668,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1228,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1228,Z1228⟩,⟨Z2204,Z5962,Z2204,Z2204⟩,⟨Z3524,(R (R Z7225 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z594 76),(R Z4972 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u127 Z1598 127),(R (R Z5412 u90 90) u117 117),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6294,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3805,(R (R Z7586 u52 52) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4260 u90 90) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R (R Z5112 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R Z5546 u93 93),Z1819,Z1819⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6802,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z291,(R Z4391 u93 93),Z291,Z291⟩,⟨Z1105,(R Z5223 u93 93),Z1105,Z1105⟩,⟨Z2041,Z5673,Z2041,Z2041⟩,⟨Z3335,Z6976,Z3335,Z3335⟩⟩,⟨⟨(R Z461 u12 12),(R Z4914 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1353,(R Z5354 u90 90),Z1353,Z1353⟩,⟨Z2250,Z6034,Z2250,Z2250⟩,⟨Z3635,Z7300,Z3635,Z3635⟩⟩,⟨⟨Z652,Z4991,Z652,Z652⟩,⟨(R u1 Z1666 1),Z5437,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2484 111),Z6378,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3859,(R Z7668 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4286 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z880,(R Z5140 u84 84),Z880,Z880⟩,⟨Z1859,(R Z5566 u93 93),Z1859,Z1859⟩,⟨(R u121 Z2956 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4444,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5264 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),Z5766,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3384,Z7054,Z3384,Z3384⟩⟩,⟨⟨(R Z518 u12 12),Z4935,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1388,(R Z5371 u90 90),Z1388,Z1388⟩,⟨(R u76 Z2284 76),Z6110,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3690,(R (R Z7409 u52 52) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z701 u94 94),Z5022,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1723,Z5466,Z1723,Z1723⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6526 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨(R Z4050 u84 84),(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R Z5163 u84 84),Z943,Z943⟩,⟨Z1924,Z5591,Z1924,Z1924⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6874 u104 104),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4564,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1189,(R Z5318 u90 90),Z1189,Z1189⟩,⟨(R (R Z2157 u46 46) u58 58),Z5809,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3443,Z7078,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z578 76),Z4954,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5390 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2377 126),Z6182,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3758,Z7497,Z3758,Z3758⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5066 u84 84),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1755,(R Z5509 u93 93),Z1755,Z1755⟩,⟨Z2658,(R (R Z6646 u52 52) u116 116),Z2658,Z2658⟩,⟨Z4114,(R (R Z7785 u52 52) u116 116),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4190 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z795 76),(R Z5089 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1794,(R Z5532 u93 93),Z1794,Z1794⟩,⟨Z2858,(R (R Z6762 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z247,(R Z4372 u93 93),Z247,Z247⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5198 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R Z5634 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R Z6930 u52 52) u116 116),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4700,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1233 u84 84),(R Z5341 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u111 Z2216 111),Z5978,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3547,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z598 76),(R Z4976 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u30 Z1620 30),(R Z5419 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u111 Z2440 111),Z6314,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3825,(R (R Z7603 u52 52) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4264 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z5117 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z5551 u93 93),Z1825,Z1825⟩,⟨(R u57 Z2939 57),Z6811,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R Z4399 u93 93),Z295,Z295⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5227 u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2048,Z5696,Z2048,Z2048⟩,⟨Z3352,(R Z6993 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z473,Z4922,Z473,Z473⟩,⟨(R Z1363 u28 28),(R Z5358 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z6050,Z2259,Z2259⟩,⟨Z3644,(R (R Z7330 u52 52) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z657,Z4999,Z657,Z657⟩,⟨(R u65 Z1694 65),Z5445,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6398,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3863,(R (R (R Z7680 u52 52) u104 104) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4292 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5144 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1868 u116 116),(R Z5570 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2963 121),(R (R Z6854 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4506,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z5275,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z5772,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,(R Z7058 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z523 76),(R Z4940 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1392,(R Z5376 u90 90),Z1392,Z1392⟩,⟨Z2289,Z6126,Z2289,Z2289⟩,⟨Z3708,(R (R Z7442 u52 52) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z705,Z5036,Z705,Z705⟩,⟨Z1731,Z5475,Z1731,Z1731⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6546 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨(R Z4059 u90 90),(R (R (R Z7746 u28 28) u52 52) u116 116),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨Z164,Z4326,Z164,Z164⟩,⟨(R Z964 u84 84),(R Z5170 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,Z5598,Z1937,Z1937⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6888,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4590,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R Z5322 u90 90),Z1197,Z1197⟩,⟨Z2171,(R Z5819 u117 117),Z2171,Z2171⟩,⟨Z3471,Z7106,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z582 76),Z4958,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5394 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2386 126),(R Z6214 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3762,Z7518,Z3762,Z3762⟩⟩,⟨⟨Z758,(R Z5071 u84 84),Z758,Z758⟩,⟨Z1759,(R Z5513 u93 93),Z1759,Z1759⟩,⟨(R Z2663 u116 116),(R Z6674 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z4127 u84 84) u90 90),Z7799,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4230,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z799,(R (R Z5104 u84 84) u93 93),Z799,Z799⟩,⟨Z1805,(R Z5536 u93 93),Z1805,Z1805⟩,⟨(R u127 Z2869 127),Z6779,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z270,(R Z4378 u93 93),Z270,Z270⟩,⟨Z1077,(R Z5202 u90 90),Z1077,Z1077⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5647 u117 117),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6937,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4904 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),(R Z5345 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u111 Z2233 111),Z5994,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3569,(R (R Z7281 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z621,Z4981,Z621,Z621⟩,⟨Z1649,(R Z5423 u93 93),Z1649,Z1649⟩,⟨(R u127 (R u111 Z2446 111) 127),(R Z6330 u104 104),(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3830,(R (R (R Z7625 u52 52) u104 104) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4274 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R Z5122 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R (R Z5555 u93 93) u117 117),Z1833,Z1833⟩,⟨(R u57 Z2946 57),Z6817,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4414 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R (R Z5231 u93 93) u117 117),Z1129,Z1129⟩,⟨Z2054,Z5719,Z2054,Z2054⟩,⟨Z3359,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z484,Z4926,Z484,Z484⟩,⟨Z1369,(R Z5363 u90 90),Z1369,Z1369⟩,⟨Z2271,Z6074,Z2271,Z2271⟩,⟨Z3656,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u30 Z666 30),(R Z5008 u117 117),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1701 65),Z5455,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z6434,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3875,(R (R Z7703 u52 52) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4298 u90 90) u117 117),Z88,Z88⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5149 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5577 u93 93) u117 117),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6861 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4542,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z5292,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z5790,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3417,Z7064,Z3417,Z3417⟩⟩,⟨⟨Z531,(R Z4944 u90 90),Z531,Z531⟩,⟨(R u76 Z1430 76),(R Z5380 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6142,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3719,(R (R Z7472 u52 52) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z716 7),Z5040,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z5489,Z1743,Z1743⟩,⟨Z2625,Z6586,Z2625,Z2625⟩,⟨(R Z4067 u93 93),(R (R Z7754 u28 28) u104 104),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4334,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z971,(R Z5176 u84 84),Z971,Z971⟩,⟨(R (R Z1950 u46 46) u54 54),Z5605,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),Z6894,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4614,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1205,(R (R Z5328 u90 90) u93 93),Z1205,Z1205⟩,⟨Z2180,Z5844,Z2180,Z2180⟩,⟨Z3500,(R (R Z7143 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z586 76),(R Z4962 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1554,(R (R Z5399 u90 90) u117 117),Z1554,Z1554⟩,⟨(R u126 Z2393 126),Z6238,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3780,(R Z7547 u104 104),Z3780,Z3780⟩⟩,⟨⟨Z778,(R (R Z5076 u84 84) u90 90),Z778,Z778⟩,⟨Z1763,(R (R Z5517 u93 93) u117 117),Z1763,Z1763⟩,⟨Z2735,Z6713,Z2735,Z2735⟩,⟨(R Z4142 u84 84),(R (R Z7813 u52 52) u116 116),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4166 u84 84),(R (R Z7832 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R Z784 u12 12),(R (R Z5081 u84 84) u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1773,(R Z5523 u93 93),Z1773,Z1773⟩,⟨Z2826,(R (R Z6729 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4348,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5188 u84 84) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5618,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6919,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),Z4654,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1222,(R (R Z5333 u90 90) u93 93),Z1222,Z1222⟩,⟨Z2188,(R Z5869 u117 117),Z2188,Z2188⟩,⟨Z3512,(R (R Z7186 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z591 76),(R Z4969 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u127 Z1588 127),(R Z5406 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z6274 u104 104),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3792,(R Z7578 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4256 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z808,(R (R Z5109 u84 84) u93 93),Z808,Z808⟩,⟨Z1816,(R Z5542 u93 93),Z1816,Z1816⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6791 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z288,(R Z4386 u93 93),Z288,Z288⟩,⟨Z1088,(R Z5208 u93 93),Z1088,Z1088⟩,⟨Z2035,Z5666,Z2035,Z2035⟩,⟨Z3324,(R (R Z6957 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z447,(R Z4910 u84 84),Z447,Z447⟩,⟨(R u30 Z1305 30),(R Z5350 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2245,(R (R Z6022 u52 52) u116 116),Z2245,Z2245⟩,⟨Z3613,Z7295,Z3613,Z3613⟩⟩,⟨⟨(R Z649 u93 93),(R Z4987 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5428 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6366,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3840,(R Z7643 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4282 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z875,(R Z5132 u84 84),Z875,Z875⟩,⟨Z1846,(R (R Z5562 u93 93) u117 117),Z1846,Z1846⟩,⟨(R u121 Z2952 121),(R (R Z6837 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4434,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5240,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z5755,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,(R (R Z7032 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z514 u12 12),Z4931,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1378,(R Z5368 u90 90),Z1378,Z1378⟩,⟨(R u76 Z2278 76),Z6098,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3675,(R (R Z7393 u52 52) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z693,Z5016,Z693,Z693⟩,⟨Z1715,(R Z5460 u117 117),Z1715,Z1715⟩,⟨Z2560,Z6502,Z2560,Z2560⟩,⟨Z3947,(R (R (R Z7725 u52 52) u104 104) u116 116),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,(R Z5157 u84 84),Z938,Z938⟩,⟨(R Z1921 u117 117),Z5587,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3032 57),Z6868,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4556,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,(R Z5315 u90 90),Z1177,Z1177⟩,⟨Z2136,Z5800,Z2136,Z2136⟩,⟨Z3428,Z7073,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z575 76),(R Z4949 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5386 u90 90) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u111 Z2334 111),Z6170,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3737,(R Z7491 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5062 u84 84),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1752,Z5496,Z1752,Z1752⟩,⟨Z2652,(R (R Z6622 u52 52) u116 116),Z2652,Z2652⟩,⟨Z4082,(R (R (R Z7768 u28 28) u52 52) u116 116),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4180 u84 84),(R (R (R Z7848 u52 52) u104 104) u116 116),(R u1 Z18 1)⟩,⟨(R u76 Z790 76),(R (R Z5085 u84 84) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1789,(R (R Z5528 u93 93) u117 117),Z1789,Z1789⟩,⟨(R Z2850 u63 63),(R Z6743 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4364,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z5195 u90 90),Z1044,Z1044⟩,⟨Z1977,Z5626,Z1977,Z1977⟩,⟨(R Z3120 u128 128),Z6925,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4688,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),(R (R Z5337 u90 90) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2210 u47 47),Z5966,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3525,(R (R Z7236 u52 52) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z595 76),(R Z4973 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1600 u93 93),(R (R Z5413 u90 90) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6298,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3806,(R Z7590 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4261 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R (R Z5113 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R (R Z5547 u93 93) u117 117),Z1820,Z1820⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z6804 u52 52) u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z292,(R Z4392 u93 93),Z292,Z292⟩,⟨Z1108,(R Z5224 u93 93),Z1108,Z1108⟩,⟨Z2042,Z5678,Z2042,Z2042⟩,⟨Z3337,(R (R Z6980 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z462 u12 12),(R Z4915 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1355,(R Z5355 u90 90),Z1355,Z1355⟩,⟨Z2253,Z6038,Z2253,Z2253⟩,⟨Z3639,(R Z7302 u104 104),Z3639,Z3639⟩⟩,⟨⟨Z653,Z4992,Z653,Z653⟩,⟨(R u1 Z1672 1),Z5441,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6382 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3860,(R (R Z7671 u52 52) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4288 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,(R Z5141 u84 84),Z882,Z882⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5567 u93 93),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2957 121),(R Z6844 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4450,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5268,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),Z5768,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3385,Z7055,Z3385,Z3385⟩⟩,⟨⟨Z519,(R Z4937 u90 90),Z519,Z519⟩,⟨Z1389,(R Z5373 u90 90),Z1389,Z1389⟩,⟨(R u76 Z2286 76),Z6114,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3691,Z7412,Z3691,Z3691⟩⟩,⟨⟨(R Z702 u94 94),Z5023,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1724,(R Z5469 u117 117),Z1724,Z1724⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6534 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z4056,(R Z7741 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z141,Z4318,Z141,Z141⟩,⟨Z954,(R Z5165 u84 84),Z954,Z954⟩,⟨Z1925,Z5592,Z1925,Z1925⟩,⟨(R u121 Z3046 121),(R (R (R Z6876 u52 52) u104 104) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4578,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1191,(R Z5319 u90 90),Z1191,Z1191⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5811 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3445,(R (R Z7080 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z579 76),Z4955,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5391 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2380 126),(R Z6194 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3759,(R (R Z7499 u52 52) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z748 71),(R Z5067 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,(R Z5510 u93 93),Z1756,Z1756⟩,⟨Z2659,(R Z6654 u104 104),Z2659,Z2659⟩,⟨(R Z4124 u84 84),(R (R (R Z7789 u52 52) u104 104) u116 116),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4192 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z796 76),(R Z5093 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1796,(R Z5533 u93 93),Z1796,Z1796⟩,⟨(R u127 Z2859 127),Z6764,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z267,(R Z4374 u93 93),Z267,Z267⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5199 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5635,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z6933,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4702,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1234 u84 84),(R Z5342 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u111 Z2220 111),Z5982,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3550,(R (R Z7263 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z599,(R Z4977 u93 93),Z599,Z599⟩,⟨Z1637,(R Z5420 u93 93),Z1637,Z1637⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6318,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3827,(R Z7613 u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4266 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5118 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,(R Z5552 u93 93),Z1827,Z1827⟩,⟨(R u57 Z2940 57),(R Z6813 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,(R Z4403 u93 93),Z296,Z296⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5228 u93 93),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2050,Z5705,Z2050,Z2050⟩,⟨Z3353,(R Z6995 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z477 76),(R Z4923 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1364 u28 28),(R (R Z5359 u90 90) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2264 u12 12),Z6058,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3645,(R (R Z7341 u52 52) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u30 Z658 30),Z5000,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1695 65),Z5447,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R Z6410 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3864,(R (R Z7683 u52 52) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4294 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5145 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5573 u93 93) u117 117),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6856,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4518,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z5278,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3412,Z7059,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z525 76),(R Z4941 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1393,(R Z5377 u90 90),Z1393,Z1393⟩,⟨Z2295,(R Z6130 u28 28),Z2295,Z2295⟩,⟨Z3712,(R Z7449 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z707 7),Z5037,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,Z5476,Z1734,Z1734⟩,⟨(R Z2611 u118 118),(R (R Z6550 u28 28) u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨(R Z4060 u90 90),(R (R Z7749 u28 28) u104 104),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4328,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z966 u84 84),(R Z5172 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5599,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6889,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4594,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1200,(R Z5324 u90 90),Z1200,Z1200⟩,⟨Z2173,Z5820,Z2173,Z2173⟩,⟨Z3472,(R (R Z7116 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z583 76),Z4959,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5395 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2388 126),Z6218,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3763,(R (R Z7520 u52 52) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z762,(R (R Z5073 u84 84) u90 90),Z762,Z762⟩,⟨Z1760,(R Z5514 u93 93),Z1760,Z1760⟩,⟨(R Z2664 u116 116),(R (R (R Z6682 u52 52) u104 104) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R (R Z4128 u84 84) u90 90),(R (R Z7801 u52 52) u116 116),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4240 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z800,(R (R Z5105 u84 84) u93 93),Z800,Z800⟩,⟨Z1808,(R Z5537 u93 93),Z1808,Z1808⟩,⟨(R Z2874 u117 117),Z6780,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z271,(R Z4380 u93 93),Z271,Z271⟩,⟨Z1079,(R Z5203 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z5650,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,Z6939,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4905 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1251 57),(R Z5346 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2239,Z5998,Z2239,Z2239⟩,⟨Z3570,(R (R (R Z7285 u52 52) u104 104) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z626,Z4983,Z626,Z626⟩,⟨(R Z1653 u94 94),(R Z5424 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u111 Z2449 111),Z6334,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3831,(R (R Z7628 u52 52) u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4275 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R (R Z5123 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,(R Z5556 u93 93),Z1836,Z1836⟩,⟨(R u57 Z2947 57),Z6822,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4415 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5232 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,Z5727,Z2055,Z2055⟩,⟨Z3372,(R (R Z7007 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z491 u90 90),Z4927,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1372,(R Z5364 u90 90),Z1372,Z1372⟩,⟨(R u76 Z2272 76),Z6078,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3658,Z7370,Z3658,Z3658⟩⟩,⟨⟨Z680,Z5009,Z680,Z680⟩,⟨(R u65 Z1703 65),Z5456,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R (R Z6442 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3881,(R (R Z7710 u52 52) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4300 u90 90) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z5150 u84 84),Z917,Z917⟩,⟨Z1893,(R Z5579 u93 93),Z1893,Z1893⟩,⟨Z3018,Z6863,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),Z4546,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5301,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z5794,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3422,(R (R Z7066 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z535,(R Z4945 u90 90),Z535,Z535⟩,⟨(R u76 Z1439 76),(R Z5382 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6146,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3722,(R (R Z7477 u52 52) u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z719 7),Z5045,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z5490 u117 117),Z1744,Z1744⟩,⟨Z2632,(R (R Z6594 u52 52) u116 116),Z2632,Z2632⟩,⟨(R Z4068 u93 93),(R (R (R Z7757 u28 28) u52 52) u116 116),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4338,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z973,(R Z5178 u84 84),Z973,Z973⟩,⟨Z1955,Z5608,Z1955,Z1955⟩,⟨(R u121 Z3060 121),Z6897,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4616,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1206,(R (R Z5329 u90 90) u93 93),Z1206,Z1206⟩,⟨Z2183,Z5845,Z2183,Z2183⟩,⟨Z3501,(R (R Z7156 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z587 76),Z4964,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1578 u63 63),(R Z5400 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2394 126),Z6242,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3782,(R (R Z7550 u52 52) u116 116),Z3782,Z3782⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5077 u84 84) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1764,(R Z5518 u93 93),Z1764,Z1764⟩,⟨(R (R Z2740 u54 54) u61 61),Z6715,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4146 u84 84),(R (R Z7821 u52 52) u116 116),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27833 ok27833)
