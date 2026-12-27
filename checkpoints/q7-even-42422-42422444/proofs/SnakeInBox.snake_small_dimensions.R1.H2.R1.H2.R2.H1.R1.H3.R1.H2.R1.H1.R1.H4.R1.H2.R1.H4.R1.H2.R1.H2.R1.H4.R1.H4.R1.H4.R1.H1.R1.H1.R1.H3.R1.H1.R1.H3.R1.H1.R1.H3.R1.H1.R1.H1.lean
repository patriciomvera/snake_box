import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s25191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150593965840568942644) (lf 57349) (lf 57349)) (node (lf 34088820293674) (lf 138002668584986) (lf 34088820293674) (lf 34088820293674)) (node (lf 123709890896033) (lf 96761989693452) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342673) (lf 891809488209231920) (lf 3342673) (lf 3342673))) (node (node (lf 3691241495) (lf 9150503897146556252218) (lf 3691241495) (lf 3691241495)) (node (lf 15503794375) (lf 1130517868430622782) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 936849887495585812) (lf 66528037642313) (lf 66528037642313)) (node (lf 125356540198966) (lf 130849266532426) (lf 125356540198966) (lf 125356540198966))) (node (node (lf 1351717) (lf 131954818023496) (lf 1351717) (lf 1351717)) (node (lf 7449731147) (lf 882780298318921736) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 792723697592205338) (lf 2007219) (lf 2007219)) (lf 125359358771296)) (node (node (lf 91882494649641645491191824) (lf 131956831289446) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510288981) (lf 8191246156226359771144) (lf 6510288981) (lf 6510288981)) (node (lf 3211529) (lf 891802890870800420) (lf 3211529) (lf 3211529)) (lf 8634112140179386712092))) (node (node (node (lf 319495) (lf 8633913996089433210934) (lf 319495) (lf 319495)) (node (lf 105565935583414) (lf 137999715483684) (lf 105565935583414) (lf 105565935583414)) (node (lf 15772459235) (lf 675621309711040532) (lf 15772459235) (lf 15772459235)) (node (lf 102265050841116) (lf 108863999787078) (lf 102265050841116) (lf 102265050841116))) (node (node (lf 50031738724379) (lf 136351925076026) (lf 50031738724379) (lf 50031738724379)) (node (lf 57730333745221) (lf 138004682096714) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726061) (lf 101165136298006) (lf 15906726061) (lf 15906726061)) (lf 131953878499386)) (node (node (lf 11208532105) (lf 9150566961834990714964) (lf 11208532105) (lf 11208532105)) (node (lf 123709085556937) (lf 738665108498317320) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 118759604551706) (lf 8121147495) (lf 8121147495)) (lf 131957099724906)) (node (node (lf 102266796671155) (lf 137997836697608) (lf 102266796671155) (lf 102266796671155)) (node (lf 136904298930389) (lf 855765297221763084) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227927) (lf 891803990382428198) (lf 3227927) (lf 3227927)) (lf 8043618180232095678508))) (node (node (node (lf 139271) (lf 8634031089679745056822) (lf 139271) (lf 139271)) (node (lf 141300197630113) (lf 138000520839210) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008066820014244) (lf 936830091722440724) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 102266124582956) (lf 882809985535868990) (lf 102266124582956) (lf 102266124582956))) (node (node (lf 10738704532) (lf 9150620994035402981440) (lf 10738704532) (lf 10738704532)) (node (lf 972891882211819716) (lf 999873890375270408) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131957436268774) (lf 82468338483222) (lf 131957436268774) (lf 131957436268774)) (lf 123158724870216)) (node (node (lf 10994520702001000833058) (lf 131955623329876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 48384216547396) (lf 74771757088776) (lf 48384216547396) (lf 48384216547396)) (node (lf 1153058410315284664) (lf 972865486348173344) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 9150395794262824747036)) (node (node (lf 30239992635415) (lf 16844931084) (lf 30239992635415) (lf 30239992635415)) (node (lf 137453853434066) (lf 12348243980) (lf 137453853434066) (lf 137453853434066)) (node (lf 3227943) (lf 91266445033510) (lf 3227943) (lf 3227943)) (lf 123156845821996))) (node (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (node (lf 117111747322053) (lf 1130522265537675312) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805189808295) (lf 8781370836397368541204) (lf 135805189808295) (lf 135805189808295)) (node (lf 109963242962996) (lf 7969885260326791331908) (lf 109963242962996) (lf 109963242962996))) (node (node (lf 4362346525) (lf 9150566955237920948296) (lf 4362346525) (lf 4362346525)) (node (lf 42336231399437) (lf 828744803935240200) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419117745) (lf 999881586957172758) (lf 141303419117745) (lf 141303419117745)) (lf 119860995244116)) (node (node (lf 3288719403) (lf 128657893703776) (lf 3288719403) (lf 3288719403)) (node (lf 16577667271) (lf 1071957875511640072) (lf 16577667271) (lf 16577667271)) (node (lf 1153058959936815324) (lf 891800692116209696) (lf 1153058959936815324) (lf 1153058959936815324)) (lf 7822338307344378200092)) (node (node (lf 9076626847213796245654) (lf 137998776221718) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321435) (lf 855774093314916364) (lf 15101321435) (lf 15101321435)) (node (lf 3350935) (lf 108856617779242) (lf 3350935) (lf 3350935)) (lf 8265042163909842763828)))) (node (node (node (node (lf 548871) (lf 9150611980239078457396) (lf 548871) (lf 548871)) (node (lf 16778772667) (lf 138004682096666) (lf 16778772667) (lf 16778772667)) (node (lf 141302345375905) (lf 114361557975052) (lf 141302345375905) (lf 141302345375905)) (node (lf 3318163) (lf 999895880608333872) (lf 3318163) (lf 3318163))) (node (node (lf 1543675913) (lf 119859250413626) (lf 1543675913) (lf 1543675913)) (node (lf 48933166964805) (lf 1130534361105285182) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830516477995) (lf 7674701299961603538964) (lf 58830516477995) (lf 58830516477995)) (node (lf 136351656640566) (lf 1071975465952804952) (lf 136351656640566) (lf 136351656640566))) (node (node (lf 15369347237) (lf 116561923440716) (lf 15369347237) (lf 15369347237)) (node (lf 1712209) (lf 972852292208508936) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 101166210138138) (lf 2023603) (lf 2023603)) (lf 136354475212896)) (node (node (lf 132504104607917) (lf 136355548954736) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769417) (lf 972852292208902152) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 828759099465662500) (lf 3178765) (lf 3178765)) (lf 9150638988642703196188))) (node (node (node (lf 1638537) (lf 9150449851752004452406) (lf 1638537) (lf 1638537)) (node (lf 1581121) (lf 137999715745828) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 7010438369321756573716) (lf 57731139018789) (lf 57731139018789)) (node (lf 116558702215196) (lf 1071965575314260038) (lf 116558702215196) (lf 116558702215196))) (node (node (lf 10404369013426501156891) (lf 9150503900445091135552) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 48933703852041) (lf 138003608305758) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 999881586956779542) (lf 15906676941) (lf 15906676941)) (lf 112163071557696)) (node (node (lf 12416589989) (lf 123159530176596) (lf 12416589989) (lf 12416589989)) (node (lf 1080987069898653896) (lf 8191093033839028895752) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2040055) (lf 107757106135066) (lf 2040055) (lf 2040055)) (lf 1966192)) (node (node (lf 29140413874196) (lf 137997836943368) (lf 29140413874196) (lf 29140413874196)) (node (lf 1794139) (lf 936830091722391564) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 792724798848761894) (lf 3195163) (lf 3195163)) (lf 8265042159511796252716))) (node (node (node (lf 9961593105864873607174) (lf 8412724203990356328502) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1153027620231053472) (lf 16442277930) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 65427989127207) (lf 6125039689778361270292) (lf 65427989127207) (lf 65427989127207)) (node (lf 116559775957036) (lf 8781532989073698357310) (lf 116559775957036) (lf 116559775957036))) (node (node (lf 120957017759892) (lf 128655746220096) (lf 120957017759892) (lf 120957017759892)) (node (lf 972891882211803272) (lf 828743704423596040) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040935654) (lf 7969786155846221561878) (lf 16040935654) (lf 16040935654)) (lf 131954818023496)) (node (node (lf 1417261) (lf 8855473103149164445786) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 1071931485487185928) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056427) (lf 101165807779872) (lf 2056427) (lf 2056427)) (lf 100066027552796)) (node (node (lf 101717107957911) (lf 16845176844) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 4966268940) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 101166881308714) (lf 3195179) (lf 3195179)) (lf 9150666019036560490540))) (node (node (node (lf 5704491029) (lf 7379562422871689527354) (lf 5704491029) (lf 5704491029)) (node (lf 1026937276964864197) (lf 138001461477438) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1108012517094375590) (lf 747678904822841364) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 123157382692916) (lf 972885278631592004) (lf 123157382692916) (lf 123157382692916))) (node (node (lf 87046201075363972919820304) (lf 8486529204579442917448) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 130306155323589) (lf 675614715862499336) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445818464107209818288) (lf 738678302235164698) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 128657088397396)) (node (node (lf 3154468903) (lf 8855473108646722584676) (lf 3154468903) (lf 3154468903)) (node (lf 14161600663) (lf 7674701293364533772296) (lf 14161600663) (lf 14161600663)) (node (lf 17248952545) (lf 999887084515311648) (lf 17248952545) (lf 17248952545)) (lf 9150539909450900865052)) (node (node (lf 12416639157) (lf 137998776467478) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018337) (lf 891803990382395404) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227975) (lf 118753161986090) (lf 3227975) (lf 3227975)) (lf 8855355988668131672116)))) (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 34638576148527) (lf 1130507970812559392) (lf 34638576148527) (lf 34638576148527)) (node (lf 9445746397716005126304) (lf 104460584468492) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3252619) (lf 104465953275966) (lf 3252619) (lf 3252619))) (node (node (lf 5972877321) (lf 125356808634426) (lf 5972877321) (lf 5972877321)) (node (lf 57729796874311) (lf 1130522267014070342) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407546245347) (lf 882786897804951572) (lf 131407546245347) (lf 131407546245347)) (lf 109963645616186)) (node (node (lf 10846928735012479320070) (lf 123158993305676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53331750395977) (lf 828750301493461000) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 96760244813850) (lf 1859795) (lf 1859795)) (lf 131956697071716)) (node (node (lf 3691421747) (lf 1130491476527284232) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987481672) (lf 936823496263729160) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293453) (lf 101166076215332) (lf 3293453) (lf 3293453)) (lf 7822230229749414133804))) (node (node (node (lf 24740957888517) (lf 8633977046484216512566) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362469408) (lf 1130507971215212582) (lf 4362469408) (lf 4362469408)) (node (lf 57181383196708) (lf 738671705165348884) (lf 57181383196708) (lf 57181383196708)) (node (lf 126454307012636) (lf 12348883018) (lf 126454307012636) (lf 126454307012636))) (node (node (lf 18143888236557) (lf 8412724209487914467392) (lf 18143888236557) (lf 18143888236557)) (node (lf 119310502125765) (lf 74768535617544) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 7969714098252183502870) (lf 1957999) (lf 1957999)) (lf 126456722931776)) (node (node (lf 101166882275492) (lf 9150611997831264501844) (lf 101166882275492) (lf 101166882275492)) (node (lf 131956429430984) (lf 747672309900558344) (lf 131956429430984) (lf 131956429430984)) (node (lf 2023607) (lf 118753161986074) (lf 2023607) (lf 2023607)) (lf 7822194192156302082076)) (node (node (lf 99517816152213) (lf 137999446966284) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033349713947) (lf 82465117093900) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178785) (lf 101166210678822) (lf 3178785) (lf 3178785)) (lf 8265096202707324796972))) (node (node (node (lf 5435957261) (lf 123157516910646) (lf 5435957261) (lf 5435957261)) (node (lf 5570617411) (lf 138003608223786) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780423) (lf 7010483405318030360596) (lf 65428391780423) (lf 65428391780423)) (node (lf 126455380754476) (lf 972881979022852158) (lf 126455380754476) (lf 126455380754476))) (node (node (lf 6375612447) (lf 8412634141893413404744) (lf 6375612447) (lf 6375612447)) (node (lf 58829979607107) (lf 7674512142180183867400) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 855766397539041302) (lf 62129856716849) (lf 62129856716849)) (lf 119860458373196)) (node (node (lf 26941055082509) (lf 131956025983066) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406036) (lf 7969786148149640167432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056429) (lf 7231979448788838760480) (lf 2056429) (lf 2056429)) (lf 102265050841116)) (node (node (lf 135802102669463) (lf 137998775828502) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804045) (lf 855771894291628044) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 96764002959402) (lf 3178801) (lf 3178801)) (lf 8264961099116549947444))) (node (node (node (lf 117110136348821) (lf 9150449853951027707962) (lf 117110136348821) (lf 117110136348821)) (node (lf 125358554316997) (lf 138002669437008) (lf 125358554316997) (lf 125358554316997)) (node (lf 66527500755045) (lf 81368826855444) (lf 66527500755045) (lf 66527500755045)) (node (lf 131953475846196) (lf 7969930297422576746566) (lf 131953475846196) (lf 131953475846196))) (node (node (lf 123158188531868) (lf 125357748158536) (lf 123158188531868) (lf 123158188531868)) (node (lf 129757137731789) (lf 675614717875765256) (lf 129757137731789) (lf 129757137731789)) (node (lf 974931) (lf 855771894291628058) (lf 974931) (lf 974931)) (lf 123159932829786)) (node (node (lf 7449468967) (lf 9150639028225121796196) (lf 7449468967) (lf 7449468967)) (node (lf 999917878626533526) (lf 7305793433487435923464) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3187075) (lf 972865487422292000) (lf 3187075) (lf 3187075)) (lf 8486511165991677591580)) (node (node (lf 16711622839) (lf 137999849668634) (lf 16711622839) (lf 16711622839)) (node (lf 53332220182560) (lf 12348375052) (lf 53332220182560) (lf 53332220182560)) (node (lf 3162443) (lf 1071971067906097194) (lf 3162443) (lf 3162443)) (lf 8412670159695316156468)))) (node (node (node (node (lf 4630618117) (lf 7084387493895012302902) (lf 4630618117) (lf 4630618117)) (node (lf 11732417495893667069982) (lf 1130525562998865952) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040483) (lf 118753161986060) (lf 6913040483) (lf 6913040483)) (node (lf 16643981319) (lf 891820490707484740) (lf 16643981319) (lf 16643981319))) (node (node (lf 5972959241) (lf 8855491099955487916090) (lf 5972959241) (lf 5972959241)) (node (lf 57729259986953) (lf 138002668585034) (lf 57729259986953) (lf 57729259986953)) (node (lf 137454927306978) (lf 936830093333495828) (lf 137454927306978) (lf 137454927306978)) (lf 123157785346106)) (node (node (lf 15503646887) (lf 9150621000632472748108) (lf 15503646887) (lf 15503646887)) (node (lf 101553901350691461298487368) (lf 720650712136286216) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2040053) (lf 130849266024474) (lf 2040053) (lf 2040053)) (lf 131956831289446)) (node (node (lf 3959840787) (lf 1130500272620437512) (lf 3959840787) (lf 3959840787)) (node (lf 15101272265) (lf 81365605449740) (lf 15101272265) (lf 15101272265)) (node (lf 3260687) (lf 891802891139465252) (lf 3260687) (lf 3260687)) (lf 8412535047308448284716))) (node (node (node (lf 9887652997286160605188) (lf 8412634131997808754742) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 141300197744817) (lf 1130522264866586662) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820260036) (lf 855765297221812244) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1277980) (lf 118759604682840) (lf 1277980) (lf 1277980))) (node (node (lf 17594132414476) (lf 123158187999296) (lf 17594132414476) (lf 17594132414476)) (node (lf 119311039013061) (lf 855758700151930888) (lf 119311039013061) (lf 119311039013061)) (node (lf 110620845065368920025317422) (lf 7969732112650693017622) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1572928)) (node (node (lf 101166882259080) (lf 126458065109076) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698586323) (lf 792708304429465608) (lf 14698586323) (lf 14698586323)) (node (lf 8121139288) (lf 7010501426313609642016) (lf 8121139288) (lf 8121139288)) (lf 7527082315773431414812)) (node (node (lf 1098977826827436180) (lf 138000520839180) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610379350227) (lf 90162369609740) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195173) (lf 8781541983078813581350) (lf 3195173) (lf 3195173)) (lf 8412697176895033917484))) (node (node (node (lf 3288604689) (lf 9150611981338590085174) (lf 3288604689) (lf 3288604689)) (node (lf 55530505183301) (lf 1130507971886301232) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 7674566191972782178324) (lf 131407143526599) (lf 131407143526599)) (node (lf 1409068) (lf 8781587032269226901566) (lf 1409068) (lf 1409068))) (node (node (lf 4228112407) (lf 9150503904843137646664) (lf 4228112407) (lf 4228112407)) (node (lf 12175328519692063694914) (lf 6051207670890045292552) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132507192107185) (lf 882787997316579350) (lf 132507192107185) (lf 132507192107185)) (lf 128656551526476)) (node (node (lf 129754184655012) (lf 125359358771296) (lf 129754184655012) (lf 129754184655012)) (node (lf 14564352199) (lf 101164197167112) (lf 14564352199) (lf 14564352199)) (node (lf 2105565) (lf 7969849211738563002400) (lf 2105565) (lf 2105565)) (lf 8633941003393546321948)) (node (node (lf 135802505322647) (lf 1130500273559961622) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034767) (lf 936836688792256524) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211583) (lf 12348882986) (lf 3211583) (lf 3211583)) (lf 8486367063997741006900))) (node (node (node (lf 116560313417877) (lf 109963645616186) (lf 116560313417877) (lf 116560313417877)) (node (lf 12027628456416746422278) (lf 1130511271360757822) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755017) (lf 792714903244111892) (lf 66527500755017) (lf 66527500755017)) (node (lf 112162400469046) (lf 8781650087062056714310) (lf 112162400469046) (lf 112162400469046))) (node (node (lf 2885984291) (lf 8855491107652069310536) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 74769609474056) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 936836688792256538) (lf 679987) (lf 679987)) (lf 128657491050586)) (node (node (lf 62126769446957) (lf 136354743648356) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568218308758) (lf 882780300735184904) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3252619) (lf 747687703063347236) (lf 3252619) (lf 3252619)) (lf 123155772080156)) (node (node (lf 1116998273120780468) (lf 138001460477978) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123710025113761) (lf 6979665932) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293515) (lf 972878686393663536) (lf 3293515) (lf 3293515)) (lf 8265123228703135580212))))) (node (node (node (node (node (lf 155653) (lf 123157382692916) (lf 155653) (lf 155653)) (node (lf 34088820293658) (lf 138003205521434) (lf 34088820293658) (lf 34088820293658)) (node (lf 141302345441489) (lf 96764002959372) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178841) (lf 8781541988576371720240) (lf 3178841) (lf 3178841))) (node (node (lf 10256632915856606773254) (lf 116560715481146) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15436677319) (lf 1130522266477199422) (lf 15436677319) (lf 15436677319)) (node (lf 1925227) (lf 999900282278887444) (lf 1925227) (lf 1925227)) (node (lf 126456051843126) (lf 972891875701358672) (lf 126456051843126) (lf 126456051843126))) (node (node (lf 55528894341157) (lf 136352864600136) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 891787497707880456) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 101166075904026) (lf 2056439) (lf 2056439)) (lf 126458870415456)) (node (node (lf 11216124835161333678096) (lf 136354877866086) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426865737) (lf 891787499989942280) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 90164919877668) (lf 3227913) (lf 3227913)) (lf 8855473069064303984668))) (node (node (node (lf 581639) (lf 102266795671606) (lf 581639) (lf 581639)) (node (lf 12886466746) (lf 1130500274499485732) (lf 12886466746) (lf 12886466746)) (node (lf 15772475619) (lf 5903633724897170210836) (lf 15772475619) (lf 15772475619)) (node (lf 105563585773596) (lf 936857586492899398) (lf 105563585773596) (lf 105563585773596))) (node (node (lf 50031738740763) (lf 109964048269376) (lf 50031738740763) (lf 50031738740763)) (node (lf 48933166948361) (lf 1130525566220091472) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 855766396733440022) (lf 16175177957) (lf 16175177957)) (lf 136351925076026)) (node (node (lf 12416589991) (lf 8412724220483030745172) (lf 12416589991) (lf 12416589991)) (node (lf 132505178579145) (lf 7305649318299359805448) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147447) (lf 12348882970) (lf 8121147447) (lf 8121147447)) (lf 136355146301546)) (node (node (lf 1482805) (lf 1130517864806744072) (lf 1482805) (lf 1482805)) (node (lf 136903762026697) (lf 882786895388639244) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277079) (lf 91264431505446) (lf 3277079) (lf 3277079)) (lf 8633913990591875072044))) (node (node (node (lf 253969) (lf 9150539923744552026166) (lf 253969) (lf 253969)) (node (lf 869299194036617376) (lf 16845832234) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 972858889278275604) (lf 1892455) (lf 1892455)) (node (lf 105564659515436) (lf 7674728344649111994430) (lf 105564659515436) (lf 105564659515436))) (node (node (lf 120957017759892) (lf 126456722931776) (lf 120957017759892) (lf 120957017759892)) (node (lf 936859236700815496) (lf 666607513386516488) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131957436268774) (lf 972859988790034454) (lf 131957436268774) (lf 131957436268774)) (lf 125357748158536)) (node (node (lf 10994736874783114616866) (lf 136353669906516) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 48384216547348) (lf 936823494652805128) (lf 48384216547348) (lf 48384216547348)) (node (lf 9445854497302812229816) (lf 792721500313878560) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 98966515908636)) (node (node (lf 34638307581975) (lf 138002668584972) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 104457765601292) (lf 15101305051) (lf 15101305051)) (node (lf 3260711) (lf 1071947978161864742) (lf 3260711) (lf 3260711)) (lf 9150611975841031946284))) (node (node (node (lf 5570256915) (lf 9150666024534118629430) (lf 5570256915) (lf 5570256915)) (node (lf 125907840344261) (lf 1130525564072607792) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846534) (lf 738671705568083988) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 112162266251316) (lf 891820485338775620) (lf 112162266251316) (lf 112162266251316))) (node (node (lf 6509830173) (lf 8412724213885960978504) (lf 6509830173) (lf 6509830173)) (node (lf 44535388872717) (lf 7010438362724686807048) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837136) (lf 82470352011286) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 123159530176596)) (node (node (lf 3288719399) (lf 9150666047623862812768) (lf 3288719399) (lf 3288719399)) (node (lf 14564253847) (lf 7231979435594699227144) (lf 14564253847) (lf 14564253847)) (node (lf 17249018097) (lf 7674737335355692335136) (lf 17249018097) (lf 17249018097)) (lf 9150503880653881835548)) (node (node (lf 9076653869361651826838) (lf 1130517865746268182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034212570) (lf 90164919828492) (lf 15034212570) (lf 15034212570)) (node (lf 3195205) (lf 936857579513495594) (lf 3195205) (lf 3195205)) (lf 8855337974269622157364)))) (node (node (node (node (lf 286739) (lf 125356405981236) (lf 286739) (lf 286739)) (node (lf 16778748082) (lf 1130494776672829472) (lf 16778748082) (lf 16778748082)) (node (lf 9445746397716005191888) (lf 118759604551692) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244399) (lf 96764003172400) (lf 3244399) (lf 3244399))) (node (node (lf 5972877333) (lf 9150593969139103825978) (lf 5972877333) (lf 5972877333)) (node (lf 57729259987013) (lf 138001863475268) (lf 57729259987013) (lf 57729259987013)) (node (lf 60480320979018) (lf 855765300040679444) (lf 60480320979018) (lf 60480320979018)) (node (lf 1490998) (lf 1071978764487688286) (lf 1490998) (lf 1490998))) (node (node (lf 15369412773) (lf 9150566957436944203852) (lf 15369412773) (lf 15369412773)) (node (lf 44535523156041) (lf 999873890375385096) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056419) (lf 891803990382395418) (lf 2056419) (lf 2056419)) (lf 1835104)) (node (node (lf 16174817457) (lf 137997836189704) (lf 16174817457) (lf 16174817457)) (node (lf 6510288969) (lf 999873890375778312) (lf 6510288969) (lf 6510288969)) (node (lf 3195149) (lf 7010555471708161441828) (lf 3195149) (lf 3195149)) (lf 9150666010240467468316))) (node (node (node (lf 24740957921293) (lf 105565330604086) (lf 24740957921293) (lf 24740957921293)) (node (lf 35738356162593) (lf 137999849701414) (lf 35738356162593) (lf 35738356162593)) (node (lf 57181383442500) (lf 7674521155976508391444) (lf 57181383442500) (lf 57181383442500)) (node (lf 119857237147676) (lf 114361557975114) (lf 119857237147676) (lf 119857237147676))) (node (node (lf 10404369013426501148690) (lf 9150539929242110165056) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 57729796874249) (lf 1130534363252768862) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 720658406570197014) (lf 15906676909) (lf 15906676909)) (lf 116561118134336)) (node (node (lf 11879620745) (lf 8486529211176512684116) (lf 11879620745) (lf 11879620745)) (node (lf 123159329734856) (lf 747672307753074696) (lf 123159329734856) (lf 123159329734856)) (node (lf 16712130743) (lf 108856617779226) (lf 16712130743) (lf 16712130743)) (lf 2031736)) (node (node (lf 3557064724) (lf 1130534357481406472) (lf 3557064724) (lf 3557064724)) (node (lf 52232909905995) (lf 972858889278226444) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244315) (lf 8781442903887011250214) (lf 3244315) (lf 3244315)) (lf 109962706092076))) (node (node (node (lf 1140957193) (lf 8486511180285328752694) (lf 1140957193) (lf 1140957193)) (node (lf 1153027619828400288) (lf 16844931114) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 57731273252903) (lf 720657307058569236) (lf 57731273252903) (lf 57731273252903)) (node (lf 119858310889516) (lf 891817184790626366) (lf 119858310889516) (lf 119858310889516))) (node (node (lf 2214846491) (lf 9150666030031676768320) (lf 2214846491) (lf 2214846491)) (node (lf 58829174317131) (lf 7010429355525432049672) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974385) (lf 855785094336987158) (lf 1974385) (lf 1974385)) (lf 136352864600136)) (node (node (lf 26941055131685) (lf 126458467762266) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237829) (lf 7010555456314998652936) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056411) (lf 936849888300892192) (lf 2056411) (lf 2056411)) (lf 7527109337371195686940)) (node (node (lf 105015777091751) (lf 134700106858516) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 114354578210828) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 855780690384781354) (lf 3244331) (lf 3244331)) (lf 131952938975276))) (node (node (node (lf 5704687637) (lf 7527136375461634375738) (lf 5704687637) (lf 5704687637)) (node (lf 116561924391109) (lf 138001998348358) (lf 116561924391109) (lf 116561924391109)) (node (lf 1108016365720617126) (lf 792714901499232276) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 125356405981236) (lf 972886377069363270) (lf 125356405981236) (lf 125356405981236))) (node (node (lf 123708011454621) (lf 8634103157169387765832) (lf 123708011454621) (lf 123708011454621)) (node (lf 1062970472298815684) (lf 7674521149379438624776) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1153054011731607728) (lf 87963749056538) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 131955623329876)) (node (node (lf 4228243499) (lf 9150621013826612281444) (lf 4228243499) (lf 4228243499)) (node (lf 16577716423) (lf 7969849198544423469064) (lf 16577716423) (lf 16577716423)) (node (lf 17248952513) (lf 87967910150176) (lf 17248952513) (lf 17248952513)) (lf 8486484144393913319452)) (node (node (lf 136901614297269) (lf 1130534358420930582) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332689952801) (lf 91264431472652) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260743) (lf 122052099522602) (lf 3260743) (lf 3260743)) (lf 9150503893848021368884)))) (node (node (node (node (lf 872488965) (lf 128654940913716) (lf 872488965) (lf 872488965)) (node (lf 34638576148511) (lf 1130512368859136032) (lf 34638576148511) (lf 34638576148511)) (node (lf 9445746397715736690848) (lf 107757106135052) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3187075) (lf 972881985465417790) (lf 3187075) (lf 3187075))) (node (node (lf 2214764553) (lf 8634112156672061128762) (lf 2214764553) (lf 2214764553)) (node (lf 44535120453641) (lf 1130525565549002822) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126030764565946594) (lf 891794097059708948) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 112162668904506)) (node (node (lf 10847144907794593103878) (lf 8634103159368411021388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843418185) (lf 7010483398720960593928) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 12348375066) (lf 1859763) (lf 1859763)) (lf 136354743648356)) (node (node (lf 3959857203) (lf 1130493675550572552) (lf 3959857203) (lf 3959857203)) (node (lf 15101272277) (lf 972852293282758664) (lf 15101272277) (lf 15101272277)) (node (lf 3162383) (lf 101166076461092) (lf 3162383) (lf 3162383)) (lf 7822239236948668891180))) (node (node (node (lf 42333143932933) (lf 9150485880549023481910) (lf 42333143932933) (lf 42333143932933)) (node (lf 106115691389105) (lf 1130512369261789222) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497681093) (lf 81366679240724) (lf 130307497681093) (lf 130307497681093)) (node (lf 128653330300956) (lf 130854232637514) (lf 128653330300956) (lf 128653330300956))) (node (node (lf 15944730714125) (lf 8634085138372831739968) (lf 15944730714125) (lf 15944730714125)) (node (lf 110514274869385) (lf 720650709317550088) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856929895) (lf 720658410730946582) (lf 62129856929895) (lf 62129856929895)) (lf 128655746220096)) (node (node (lf 96768164659336) (lf 125358553464916) (lf 96768164659336) (lf 96768164659336)) (node (lf 1728595) (lf 7969741112153366380552) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 122052099522586) (lf 2039929) (lf 2039929)) (lf 9150359765465805717532)) (node (node (lf 101716973625493) (lf 137999715434508) (lf 101716973625493) (lf 101716973625493)) (node (lf 51683154083914) (lf 82466190835724) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211553) (lf 855775193632063526) (lf 3211553) (lf 3211553)) (lf 9150539918246993887276))) (node (node (node (lf 2214731785) (lf 8486529194683838267446) (lf 2214731785) (lf 2214731785)) (node (lf 1613893) (lf 16845176874) (lf 1613893) (lf 1613893)) (node (lf 65428391780391) (lf 7231844334202947633172) (lf 65428391780391) (lf 65428391780391)) (node (lf 128654404042796) (lf 999903577189728318) (lf 128654404042796) (lf 128654404042796))) (node (node (lf 2080595991) (lf 8486421118188385828936) (lf 2080595991) (lf 2080595991)) (node (lf 12175256455500821782594) (lf 8191020976244990836744) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 62129454063665) (lf 7969849206241004863510) (lf 62129454063665) (lf 62129454063665)) (lf 123158993305676)) (node (node (lf 26391299260428) (lf 136354072559706) (lf 26391299260428) (lf 26391299260428)) (node (lf 9002984002601856041108) (lf 855785093397463048) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056413) (lf 7305766425083811184672) (lf 2056413) (lf 2056413)) (lf 8043645193033766928412)) (node (node (lf 105015642841255) (lf 1130491477466808342) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832803997) (lf 882793492458504204) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 1071953475719790634) (lf 3211569) (lf 3211569)) (lf 8412535051706494795828))) (node (node (node (lf 12080873621) (lf 7527172404258653405242) (lf 12080873621) (lf 12080873621)) (node (lf 1630279) (lf 138003608961118) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 936830091722571796) (lf 57731273498697) (lf 57731273498697)) (node (lf 136351522422836) (lf 936857581124190278) (lf 136351522422836) (lf 136351522422836))) (node (node (lf 15033958561) (lf 8855473093253559795784) (lf 15033958561) (lf 15033958561)) (node (lf 129757137707204) (lf 8781325793804024987656) (lf 129757137707204) (lf 129757137707204)) (node (lf 974899) (lf 882793492458504218) (lf 974899) (lf 974899)) (lf 125358956118106)) (node (node (lf 7449600047) (lf 128658162139236) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568621060246) (lf 882780298721918984) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3195139) (lf 999887085186564128) (lf 3195139) (lf 3195139)) (lf 8634085118581622439964)) (node (node (lf 12953526453) (lf 16844668954) (lf 12953526453) (lf 12953526453)) (node (lf 123710025212065) (lf 104457765732364) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195211) (lf 118754235842602) (lf 3195211) (lf 3195211)) (lf 8855392017465150701620)))) (node (node (node (node (lf 4630814725) (lf 7527109351664846848054) (lf 4630814725) (lf 4630814725)) (node (lf 11732412989545260630046) (lf 137999447556128) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181475939) (lf 122052099522572) (lf 7181475939) (lf 7181475939)) (node (lf 94568469331996) (lf 107764488159300) (lf 94568469331996) (lf 94568469331996))) (node (node (lf 48380659286036) (lf 128655343566906) (lf 48380659286036) (lf 48380659286036)) (node (lf 48933703852101) (lf 138003205521482) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177963) (lf 972858890352525332) (lf 16175177963) (lf 16175177963)) (lf 125356808634426)) (node (node (lf 15436529831) (lf 9150666036628746534988) (lf 15436529831) (lf 15436529831)) (node (lf 101553310987325458780586000) (lf 7674566185375712411656) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007269) (lf 101166881308698) (lf 2007269) (lf 2007269)) (lf 136354877866086)) (node (node (lf 12282405043) (lf 138001058430984) (lf 12282405043) (lf 12282405043)) (node (lf 16711950553) (lf 720657306387382284) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 936838887815856164) (lf 3293455) (lf 3293455)) (lf 100067101294636))) (node (node (node (lf 9887797112474236461060) (lf 112162400469046) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 141300197744801) (lf 1130525563401519142) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099008066820260004) (lf 882786895388688404) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 98967589650476) (lf 1071975470918910040) (lf 98967589650476) (lf 98967589650476))) (node (node (lf 15944663597068) (lf 8486529200181396406336) (lf 15944663597068) (lf 15944663597068)) (node (lf 114912455598217) (lf 891787497707765768) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503521126143398363182) (lf 747680006481952790) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 112163608428616)) (node (node (lf 58827831877675) (lf 9150639019429028773972) (lf 58827831877675) (lf 58827831877675)) (node (lf 1794259) (lf 855758700152176648) (lf 1794259) (lf 1794259)) (node (lf 8121024600) (lf 738678304785334304) (lf 8121024600) (lf 8121024600)) (lf 7822230220953321111580)) (node (node (lf 1098979476296204436) (lf 16845832204) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1126021967399051474) (lf 91262015455244) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3227941) (lf 936839987327483942) (lf 3227941) (lf 3227941)) (lf 8412724198492798189612))) (node (node (node (lf 5436088337) (lf 125356540198966) (lf 5436088337) (lf 5436088337)) (node (lf 55531042054213) (lf 1130512369932877872) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 7969714097152671875092) (lf 127008828350631) (lf 127008828350631)) (node (lf 100067638165556) (lf 972881980096708670) (lf 100067638165556) (lf 100067638165556))) (node (node (lf 6375596055) (lf 8855392028460266979400) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 6124994647185017716744) (lf 1679437) (lf 1679437)) (node (lf 141303419363537) (lf 891795194558070806) (lf 141303419363537) (lf 141303419363537)) (lf 131955086458956)) (node (node (lf 15839133869) (lf 8855473106447699329120) (lf 15839133869) (lf 15839133869)) (node (lf 14564352151) (lf 936849886690279432) (lf 14564352151) (lf 14564352151)) (node (lf 2007277) (lf 855771897110446112) (lf 2007277) (lf 2007277)) (lf 8855301932278463594524)) (node (node (lf 7010591510958326464662) (lf 138001058545686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034719) (lf 972865486348091404) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244351) (lf 104458571202602) (lf 3244351) (lf 3244351)) (lf 105565196386356))) (node (node (node (lf 116560313417877) (lf 7822338323837052616762) (lf 116560313417877) (lf 116560313417877)) (node (lf 98531217785703672605851654) (lf 1130512370872401982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 855785094202769428) (lf 66528037642341) (lf 66528037642341)) (node (lf 116560447045686) (lf 972891874627551306) (lf 116560447045686) (lf 116560447045686))) (node (node (lf 2886000675) (lf 9150639012831959007304) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 792708304429334536) (lf 7449747535) (lf 7449747535)) (node (lf 64877763379250) (lf 972865486348091418) (lf 64877763379250) (lf 64877763379250)) (lf 131956025983066)) (node (node (lf 62125695672337) (lf 8855491124144743727206) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 891787497976676360) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 792723697592254500) (lf 3318163) (lf 3318163)) (lf 8486529180390187106332)) (node (node (lf 1531963) (lf 138001863180314) (lf 1531963) (lf 1531963)) (node (lf 141302345490593) (lf 130849266024460) (lf 141302345490593) (lf 141302345490593)) (node (lf 3342667) (lf 999900284157935664) (lf 3342667) (lf 3342667)) (lf 9150566944242804670516))))) (node (node (node (node (node (lf 286725) (lf 8486529193584326639668) (lf 286725) (lf 286725)) (node (lf 32438948806682) (lf 138003608223770) (lf 32438948806682) (lf 32438948806682)) (node (lf 123709622460577) (lf 107764488110092) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227993) (lf 936845484885622832) (lf 3227993) (lf 3227993))) (node (node (lf 1491095) (lf 8265123232001670463546) (lf 1491095) (lf 1491095)) (node (lf 1646665) (lf 1130525565012131902) (lf 1646665) (lf 1646665)) (node (lf 61030076801067) (lf 101165002719252) (lf 61030076801067) (lf 61030076801067)) (node (lf 128655075131446) (lf 999913473465630800) (lf 128655075131446) (lf 128655075131446))) (node (node (lf 10773348923200854310916) (lf 8855392030659290234956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449731143) (lf 74771756957704) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 90164919828506) (lf 2023651) (lf 2023651)) (lf 128657893703776)) (node (node (lf 12953460909) (lf 9150666053121420951658) (lf 12953460909) (lf 12953460909)) (node (lf 5973385289) (lf 8781541966586139164680) (lf 5973385289) (lf 5973385289)) (node (lf 3260681) (lf 90166933143588) (lf 3260681) (lf 3260681)) (lf 9150620974244193681436))) (node (node (node (lf 1122313) (lf 7379562420672666271798) (lf 1122313) (lf 1122313)) (node (lf 12886466742) (lf 138001058660388) (lf 12886466742) (lf 12886466742)) (node (lf 128658297356515) (lf 675621310784782356) (lf 128658297356515) (lf 128658297356515)) (node (lf 109961632350236) (lf 972886383511928902) (lf 109961632350236) (lf 109961632350236))) (node (node (lf 10404224882845128286226) (lf 7822338327135587500096) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 57729259970569) (lf 1130534362313244752) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177933) (lf 82468338352150) (lf 16175177933) (lf 16175177933)) (lf 1523770)) (node (node (lf 11879637129) (lf 8486511196778003169364) (lf 11879637129) (lf 11879637129)) (node (lf 132506252353741) (lf 738665110645800968) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798647) (lf 104458571202586) (lf 7986798647) (lf 7986798647)) (lf 1917034)) (node (node (lf 3557179428) (lf 1130522262853320712) (lf 3557179428) (lf 3557179428)) (node (lf 136904298930377) (lf 891794094777597964) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293463) (lf 1071947978161602598) (lf 3293463) (lf 3293463)) (lf 9150449846254446313516))) (node (node (node (lf 647185) (lf 116560447045686) (lf 647185) (lf 647185)) (node (lf 1153027620231119024) (lf 138001460477994) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029942616135) (lf 81370839990292) (lf 61029942616135) (lf 61029942616135)) (node (lf 109962706092076) (lf 7969876249829001691198) (lf 109962706092076) (lf 109962706092076))) (node (node (lf 14765260957) (lf 8855491103254022799424) (lf 14765260957) (lf 14765260957)) (node (lf 972888033719779464) (lf 5903624711100845686792) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16108085482) (lf 7305703369191469744150) (lf 16108085482) (lf 16108085482)) (lf 126457259802696)) (node (node (lf 10994736881380318609451) (lf 123159932829786) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 46734747664404) (lf 972852292208640008) (lf 46734747664404) (lf 46734747664404)) (node (lf 1121531563521802424) (lf 855785095008075808) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 7527091322972686172188)) (node (node (lf 65425170161703) (lf 138003205521420) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832853205) (lf 107756703137804) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 8781587019075087368230) (lf 3309863) (lf 3309863)) (lf 125355869110316))) (node (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (node (lf 125908377215173) (lf 138000521297968) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 828752501322055700) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 116560312827956) (lf 7969930296323065118788) (lf 116560312827956) (lf 116560312827956))) (node (node (lf 53330676293661) (lf 9150593976835685220424) (lf 53330676293661) (lf 53330676293661)) (node (lf 43985633099844) (lf 7231799291609604079624) (lf 43985633099844) (lf 43985633099844)) (node (lf 1153054011731837104) (lf 1071939182068842518) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 125358553464916)) (node (node (lf 4228259887) (lf 131956428636256) (lf 4228259887) (lf 4228259887)) (node (lf 16577667223) (lf 7305766411889671651336) (lf 16577667223) (lf 16577667223)) (node (lf 17249018081) (lf 936836688792600608) (lf 17249018081) (lf 17249018081)) (lf 8412670146501176623132)) (node (node (lf 9076653868811560468630) (lf 1130522263792844822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 90166933094412) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 1071965570347876394) (lf 3162439) (lf 3162439)) (lf 9150485879449511854132)))) (node (node (node (node (lf 548883) (lf 8855473082258443518004) (lf 548883) (lf 548883)) (node (lf 1564735) (lf 137999447048224) (lf 1564735) (lf 1564735)) (node (lf 8302034753247350751392) (lf 12348882956) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3285391) (lf 882809992917844030) (lf 3285391) (lf 3285391))) (node (node (lf 2214780937) (lf 123157785346106) (lf 2214780937) (lf 2214780937)) (node (lf 40136939708425) (lf 138001997447238) (lf 40136939708425) (lf 40136939708425)) (node (lf 60480320978986) (lf 882786895791685652) (lf 60480320978986) (lf 60480320978986)) (lf 864793387331960839)) (node (node (lf 125906229502117) (lf 8412724216084984234060) (lf 125906229502117) (lf 125906229502117)) (node (lf 62127843434573) (lf 74773770223624) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056403) (lf 91264431472666) (lf 2056403) (lf 2056403)) (lf 126459138850916)) (node (node (lf 131954281685164) (lf 1130485978969063432) (lf 131954281685164) (lf 131954281685164)) (node (lf 8120967257) (lf 74773770616840) (lf 8120967257) (lf 8120967257)) (node (lf 3244301) (lf 792723699337134116) (lf 3244301) (lf 3244301)) (lf 131951865233436))) (node (node (node (lf 42333143965709) (lf 7822320307239519846454) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362584112) (lf 1130500274633703462) (lf 4362584112) (lf 4362584112)) (node (lf 57181383442468) (lf 675621314945531924) (lf 57181383442468) (lf 57181383442468)) (node (lf 123155772080156) (lf 118759604551754) (lf 123155772080156) (lf 123155772080156))) (node (node (lf 1286173) (lf 116561118134336) (lf 1286173) (lf 1286173)) (node (lf 57730333745161) (lf 666607512983797768) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906480301) (lf 828750302432985110) (lf 15906480301) (lf 15906480301)) (lf 119859653066816)) (node (node (lf 12416491657) (lf 8634103163766457532500) (lf 12416491657) (lf 12416491657)) (node (lf 131955422757064) (lf 7010510420318724866056) (lf 131955422757064) (lf 131955422757064)) (node (lf 2023655) (lf 1071965570347876378) (lf 2023655) (lf 2023655)) (lf 6641602571436743295004)) (node (node (lf 101716973740197) (lf 137998775795724) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232909905947) (lf 81370839941132) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 855785095410728998) (lf 3277083) (lf 3277083)) (lf 8265060173910305767468))) (node (node (node (lf 2214731789) (lf 8634085132875273601078) (lf 2214731789) (lf 2214731789)) (node (lf 4765294659) (lf 138002668585002) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365639) (lf 6493974571253223391252) (lf 61029808365639) (lf 61029808365639)) (node (lf 123156845821996) (lf 891817186803892286) (lf 123156845821996) (lf 123156845821996))) (node (node (lf 2214846487) (lf 131954281152576) (lf 2214846487) (lf 2214846487)) (node (lf 58829979623499) (lf 7305577260705321746440) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856913489) (lf 101165136691222) (lf 62129856913489) (lf 62129856913489)) (lf 1638472)) (node (node (lf 26941055131661) (lf 8855491117547673960538) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 7305703361494888349704) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056379) (lf 972878685319921696) (lf 2056379) (lf 2056379)) (lf 8043618171436002656284)) (node (node (lf 105015777091735) (lf 134700107366420) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 118753161592844) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 891809487940616234) (lf 3260715) (lf 3260715)) (lf 136350985551916))) (node (node (node (lf 46732801187861) (lf 8043645209526441345082) (lf 46732801187861) (lf 46732801187861)) (node (lf 125358017413317) (lf 16443179082) (lf 125358017413317) (lf 125358017413317)) (node (lf 9076870067985174806694) (lf 101165002211348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 126455917625396) (lf 108858631077958) (lf 126455917625396) (lf 126455917625396))) (node (node (lf 12886220956) (lf 8855464086054305038408) (lf 12886220956) (lf 12886220956)) (node (lf 120960239378628) (lf 7969669054559328321544) (lf 120960239378628) (lf 120960239378628)) (node (lf 1153054011597390000) (lf 792721498568917018) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 136353669906516)) (node (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (node (lf 14966907031) (lf 8191210127429340741640) (lf 14966907031) (lf 14966907031)) (node (lf 17248821441) (lf 1071944679626981408) (lf 17248821441) (lf 17248821441)) (lf 9150566931048665137180)) (node (node (lf 12953526455) (lf 137999446966298) (lf 12953526455) (lf 12953526455)) (node (lf 53332287299617) (lf 1071947978161569804) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293511) (lf 6979928106) (lf 3293511) (lf 3293511)) (lf 112162266251316)))) (node (node (node (node (lf 2483101701) (lf 9150666023434607001652) (lf 2483101701) (lf 2483101701)) (node (lf 96111964126363120197550110) (lf 137999447310368) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9445746396616225063072) (lf 1071965570347876364) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3219847) (lf 104465953521726) (lf 3219847) (lf 3219847))) (node (node (lf 5972959253) (lf 8855473085556978401338) (lf 5972959253) (lf 5972959253)) (node (lf 57730333745223) (lf 138001997692998) (lf 57730333745223) (lf 57730333745223)) (node (lf 137454927315179) (lf 936830091722833940) (lf 137454927315179) (lf 137454927315179)) (lf 116560715481146)) (node (node (lf 10847144912193109417990) (lf 9150611993433217990732) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 62128917192781) (lf 7231844327605877866504) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 104457765732378) (lf 1728691) (lf 1728691)) (lf 1867876)) (node (node (lf 3959873587) (lf 1130494775062216712) (lf 3959873587) (lf 3959873587)) (node (lf 14564368585) (lf 8781623031379431981064) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 855774094120435748) (lf 3211535) (lf 3211535)) (lf 8043600165833586163756))) (node (node (node (lf 42334217674757) (lf 109963377180726) (lf 42334217674757) (lf 42334217674757)) (node (lf 106115691389089) (lf 137999849963558) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 792714901499101204) (lf 125909316706469) (lf 125909316706469)) (node (lf 131951865233436) (lf 114361558171728) (lf 131951865233436) (lf 131951865233436))) (node (node (lf 18143888187405) (lf 8855446067257749012544) (lf 18143888187405) (lf 18143888187405)) (node (lf 119311039013063) (lf 747672307484426248) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856929839) (lf 738672805079711766) (lf 62129856929839) (lf 62129856929839)) (lf 1080969471201902599)) (node (node (lf 101166211170440) (lf 8855473099850629562452) (lf 101166211170440) (lf 101166211170440)) (node (lf 6107603027) (lf 8191102041038283653128) (lf 6107603027) (lf 6107603027)) (node (lf 66528373178456) (lf 6979928090) (lf 66528373178456) (lf 66528373178456)) (lf 94568469331996)) (node (node (lf 1098979476296319140) (lf 137999849668620) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 51683154083866) (lf 82468338319372) (lf 51683154083866) (lf 51683154083866)) (node (lf 3244321) (lf 891803990651093030) (lf 3244321) (lf 3244321)) (lf 116559775957036))) (node (node (node (lf 3288473609) (lf 8634103147273783115830) (lf 3288473609) (lf 3288473609)) (node (lf 42336097181763) (lf 138004682096682) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029808136231) (lf 7305631310497920057364) (lf 61029808136231) (lf 61029808136231)) (node (lf 131952938975276) (lf 104460584566846) (lf 131952938975276) (lf 131952938975276))) (node (node (lf 4228112411) (lf 8633995070778330677320) (lf 4228112411) (lf 4228112411)) (node (lf 12175328513094859710530) (lf 666607518621007880) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 62129789796400) (lf 8191210135125922136086) (lf 62129789796400) (lf 62129789796400)) (lf 125358016593996)) (node (node (lf 130304007577765) (lf 8486529217773582450784) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002017000365523092) (lf 882806691161735176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105589) (lf 855771895097180192) (lf 2105589) (lf 2105589)) (lf 8412580074508629049372)) (node (node (lf 105015642841239) (lf 1130494776001740822) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832738461) (lf 891800691847462924) (lf 14832738461) (lf 14832738461)) (node (lf 3244337) (lf 12348637226) (lf 3244337) (lf 3244337)) (lf 100067638165556))) (node (node (node (lf 14228357269) (lf 8043681238323460374586) (lf 14228357269) (lf 14228357269)) (node (lf 43435608825923) (lf 16845832296) (lf 43435608825923) (lf 43435608825923)) (node (lf 66528037642343) (lf 828759098391920660) (lf 66528037642343) (lf 66528037642343)) (node (lf 1474612) (lf 8781587036667273412678) (lf 1474612) (lf 1474612))) (node (node (lf 123158188531868) (lf 9150620998433449492552) (lf 123158188531868) (lf 123158188531868)) (node (lf 5436465227) (lf 720650709317664776) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 891800691847462938) (lf 811091) (lf 811091)) (lf 126458467762266)) (node (node (lf 1450033) (lf 9150666049822886068324) (lf 1450033) (lf 1450033)) (node (lf 1108004269683425430) (lf 7674728314962298044424) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3219847) (lf 1071944679627227168) (lf 3219847) (lf 3219847)) (lf 8855446047466539712540)) (node (node (lf 16711622837) (lf 138000520839194) (lf 16711622837) (lf 16711622837)) (node (lf 123710025179345) (lf 108856349114380) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244363) (lf 122052770775082) (lf 3244363) (lf 3244363)) (lf 9150539922645040398388)))) (node (node (node (node (lf 73735) (lf 8043618185729653817398) (lf 73735) (lf 73735)) (node (lf 106115691405495) (lf 1130534359092019232) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181492323) (lf 6979928076) (lf 7181492323) (lf 7181492323)) (node (lf 98966515908636) (lf 936856486981271620) (lf 98966515908636) (lf 98966515908636))) (node (node (lf 48380659269640) (lf 9150666026733141884986) (lf 48380659269640) (lf 48380659269640)) (node (lf 57729796874309) (lf 138003608223818) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726117) (lf 720658405899059222) (lf 15906726117) (lf 15906726117)) (lf 126456320278586)) (node (node (lf 11879637157) (lf 131955086458956) (lf 11879637157) (lf 11879637157)) (node (lf 101553901283135817486237712) (lf 7969714090555602108424) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007253) (lf 96761989693466) (lf 2007253) (lf 2007253)) (lf 1884262)) (node (node (lf 12550840499) (lf 1130507969201946632) (lf 12550840499) (lf 12550840499)) (node (lf 16711885001) (lf 81366679191564) (lf 16711885001) (lf 16711885001)) (node (lf 3326223) (lf 90166933405732) (lf 3326223) (lf 3326223)) (lf 7084387488397454164012))) (node (node (node (lf 9887797121270329483268) (lf 8265096208204882935862) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 106115288670369) (lf 137999850209318) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099004218327990436) (lf 891794094777647124) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 100067101294636) (lf 130854232637544) (lf 100067101294636) (lf 100067101294636))) (node (node (lf 17594132365324) (lf 9150611986836148224064) (lf 17594132365324) (lf 17594132365324)) (node (lf 119310502109321) (lf 74771756843016) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090855) (lf 792716001010860054) (lf 132507192090855) (lf 132507192090855)) (lf 116561655005256)) (node (node (lf 58827831894059) (lf 128657088397396) (lf 58827831894059) (lf 58827831894059)) (node (lf 1744981) (lf 882780298319052808) (lf 1744981) (lf 1744981)) (node (lf 141303956054201) (lf 747685504040091680) (lf 141303956054201) (lf 141303956054201)) (lf 8412526031313100505116)) (node (node (lf 1499191) (lf 138001460477964) (lf 1499191) (lf 1499191)) (node (lf 137453853442267) (lf 2818785292) (lf 137453853442267) (lf 137453853442267)) (node (lf 3162407) (lf 972868784883318822) (lf 3162407) (lf 3162407)) (lf 8634085127377715462188))) (node (node (node (lf 5436219409) (lf 8634112154473037873206) (lf 5436219409) (lf 5436219409)) (node (lf 55531042086981) (lf 138000521052208) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 8191075026037589147668) (lf 135805726941383) (lf 135805726941383)) (node (lf 102266661453876) (lf 1071961172301643838) (lf 102266661453876) (lf 102266661453876))) (node (node (lf 6375858207) (lf 9150539933640156676168) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921925) (lf 675614713715015688) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191877809) (lf 936831191234461718) (lf 132507191877809) (lf 132507191877809)) (lf 136353133035596)) (node (node (lf 15839109284) (lf 126458870415456) (lf 15839109284) (lf 15839109284)) (node (lf 14967054535) (lf 972878683709308936) (lf 14967054535) (lf 14967054535)) (node (lf 2007261) (lf 7305793446681575456800) (lf 2007261) (lf 2007261)) (lf 9150449837458353291292)) (node (node (lf 9076653869361651925158) (lf 1130507970141470742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913153249393756454942) (lf 90162772344844) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277119) (lf 104460584468522) (lf 3277119) (lf 3277119)) (lf 7527172400960118521908))) (node (node (node (lf 1237015) (lf 8043699252721969889338) (lf 1237015) (lf 1237015)) (node (lf 12027736546106405347334) (lf 134702925692990) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129454227529) (lf 891813891221798932) (lf 62129454227529) (lf 62129454227529)) (node (lf 119858981978166) (lf 118754235842634) (lf 119858981978166) (lf 119858981978166))) (node (node (lf 3422871587) (lf 128656283091016) (lf 3422871587) (lf 3422871587)) (node (lf 5302214727) (lf 101164196773896) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 87967909806106) (lf 2056437) (lf 2056437)) (lf 136354072559706)) (node (node (lf 11215908654132681342992) (lf 128658296356966) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 7674737322161552801800) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 101166075953188) (lf 3350935) (lf 3350935)) (lf 8855464061865049227292)) (node (node (lf 34638576050203) (lf 138001997414426) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890961617) (lf 101166881308684) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178833) (lf 855780691190202416) (lf 3178833) (lf 3178833)) (lf 119858847760436))))) (node (node (node (node (node (lf 548869) (lf 8855464075059188760628) (lf 548869) (lf 548869)) (node (lf 137451705688242) (lf 16845176858) (lf 137451705688242) (lf 137451705688242)) (node (lf 141302345441441) (lf 12348637196) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277151) (lf 972874282441457712) (lf 3277151) (lf 3277151))) (node (node (lf 2214780949) (lf 8634058113476532584506) (lf 2214780949) (lf 2214780949)) (node (lf 44535120453701) (lf 138001460822078) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 7231979442191768993812) (lf 61030076604459) (lf 61030076604459)) (node (lf 131953610063926) (lf 999917871512141912) (lf 131953610063926) (lf 131953610063926))) (node (node (lf 12148121765) (lf 9150539935839179931724) (lf 12148121765) (lf 12148121765)) (node (lf 7449862223) (lf 936823494652674056) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 91262283989018) (lf 2023635) (lf 2023635)) (lf 131956428636256)) (node (node (lf 16174686381) (lf 136355146301546) (lf 16174686381) (lf 16174686381)) (node (lf 8120901717) (lf 936823494653067272) (lf 8120901717) (lf 8120901717)) (node (lf 3293449) (lf 1071946878649974820) (lf 3293449) (lf 3293449)) (lf 126454307012636))) (node (node (node (lf 9740205138888510980100) (lf 8412580088802280210486) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819316918) (lf 1130507971080994852) (lf 12819316918) (lf 12819316918)) (node (lf 1876069) (lf 828744804740546580) (lf 1876069) (lf 1876069)) (node (lf 112160655638556) (lf 108864000032838) (lf 112160655638556) (lf 112160655638556))) (node (node (lf 10404368998033204142098) (lf 8265060184905422045248) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 57730333810761) (lf 1130534362850115672) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177901) (lf 972859988789903382) (lf 16175177901) (lf 16175177901)) (lf 109964048269376)) (node (node (lf 12416508041) (lf 8855446078252865290324) (lf 12416508041) (lf 12416508041)) (node (lf 132506252353737) (lf 7969732104954111623176) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130791) (lf 999903577189629978) (lf 16712130791) (lf 16712130791)) (lf 136355548954736)) (node (node (lf 3557179412) (lf 1130525561388253192) (lf 3557179412) (lf 3557179412)) (node (lf 1117015867454554312) (lf 81368826675212) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162395) (lf 7305703377987562766374) (lf 3162395) (lf 3162395)) (lf 7527172396562072010796))) (node (node (node (lf 385055) (lf 119858981978166) (lf 385055) (lf 385055)) (node (lf 1153027620231119008) (lf 138001997414442) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 61029942616103) (lf 1071938082556821524) (lf 61029942616103) (lf 61029942616103)) (node (lf 112161729380396) (lf 882809987549134910) (lf 112161729380396) (lf 112161729380396))) (node (node (lf 14765236372) (lf 9150639008433912496192) (lf 14765236372) (lf 14765236372)) (node (lf 972891882211819656) (lf 6493920521460625080328) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16108085478) (lf 792716002755739670) (lf 16108085478) (lf 16108085478)) (lf 128656283091016)) (node (node (lf 10994736881380318601250) (lf 8634112174264247173210) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 48384216432660) (lf 999873890375516168) (lf 48384216432660) (lf 48384216432660)) (node (lf 1153058410180837560) (lf 891813892027105312) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 8412535038512355262492)) (node (node (lf 105015777091763) (lf 138003608223756) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853197) (lf 108856348983308) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 8781650069469870669862) (lf 3162411) (lf 3162411)) (lf 126455380754476))) (node (node (node (lf 3557007381) (lf 136351656640566) (lf 3557007381) (lf 3557007381)) (node (lf 125908377247941) (lf 1130534360165761072) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 7674584206371291693076) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 119858847760436) (lf 936856481612562500) (lf 119858847760436) (lf 119858847760436))) (node (node (lf 6510092321) (lf 123158724870216) (lf 6510092321) (lf 6510092321)) (node (lf 42336164282380) (lf 7305586267904576503816) (lf 42336164282380) (lf 42336164282380)) (node (lf 1085498367919390896) (lf 936831192845123606) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 126458065109076)) (node (node (lf 7449485359) (lf 136354475212896) (lf 7449485359) (lf 7449485359)) (node (lf 14967005335) (lf 855758700957646856) (lf 14967005335) (lf 14967005335)) (node (lf 17249018049) (lf 972865486348435488) (lf 17249018049) (lf 17249018049)) (lf 8855392004271011168284)) (node (node (lf 106115288719541) (lf 1130525562327777302) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690018385) (lf 91262283989004) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211591) (lf 114354578604074) (lf 3211591) (lf 3211591)) (lf 109963242962996)))) (node (node (node (node (lf 548899) (lf 9150620987438333214772) (lf 548899) (lf 548899)) (node (lf 35738356244535) (lf 1130500274231050272) (lf 35738356244535) (lf 35738356244535)) (node (lf 9445746397716005191840) (lf 104458571202572) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309935) (lf 891817192172601406) (lf 3309935) (lf 3309935))) (node (node (lf 5972959255) (lf 9150611983537613340730) (lf 5972959255) (lf 5972959255)) (node (lf 48933703852103) (lf 1130517868967493702) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830449360938) (lf 7674728321559367811092) (lf 58830449360938) (lf 58830449360938)) (lf 105565599039546)) (node (node (lf 125356406571173) (lf 9150593979034708475980) (lf 125356406571173) (lf 125356406571173)) (node (lf 62127843434569) (lf 720650709988802568) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056371) (lf 1071947978161569818) (lf 2056371) (lf 2056371)) (lf 128658162139236)) (node (node (lf 1466419) (lf 137997836304392) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 7969930263337716285448) (lf 8120901705) (lf 8120901705)) (node (lf 3260685) (lf 792723701350400036) (lf 3260685) (lf 3260685)) (lf 136349911810076))) (node (node (node (lf 42334217707533) (lf 8265042165009354391606) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362584096) (lf 138001058676774) (lf 4362584096) (lf 4362584096)) (node (lf 55531914428452) (lf 720657306387431444) (lf 55531914428452) (lf 55531914428452)) (node (lf 125354795368476) (lf 122058139484234) (lf 125354795368476) (lf 125354795368476))) (node (node (lf 18143888236565) (lf 119859653066816) (lf 18143888236565) (lf 18143888236565)) (node (lf 114912455614661) (lf 675614712372756488) (lf 114912455614661) (lf 114912455614661)) (node (lf 8855504637150434525356) (lf 720658408717680662) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 125357211287616)) (node (node (lf 12416589961) (lf 8855464092651374805076) (lf 12416589961) (lf 12416589961)) (node (lf 131956429430988) (lf 7305658325498614562824) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577781943) (lf 114354578604058) (lf 16577781943) (lf 16577781943)) (lf 6862963500321660567580)) (node (node (lf 101716973740181) (lf 16844537868) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909840411) (lf 1071938082556772364) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 101166210433062) (lf 3293467) (lf 3293467)) (lf 112161729380396))) (node (node (node (lf 3288473613) (lf 9150593966940080570422) (lf 3288473613) (lf 3288473613)) (node (lf 5033746499) (lf 138003205521450) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 828750302298767380) (lf 61029808365607) (lf 61029808365607)) (node (lf 125355869110316) (lf 936853181467017278) (lf 125355869110316) (lf 125355869110316))) (node (node (lf 4228128799) (lf 136352327729216) (lf 4228128799) (lf 4228128799)) (node (lf 58829979639883) (lf 666607516607741960) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856913457) (lf 972878684648833046) (lf 62129856913457) (lf 62129856913457)) (lf 116561923440716)) (node (node (lf 24741897609229) (lf 128657491050586) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406084) (lf 792708306174345224) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105595) (lf 101165808025632) (lf 2105595) (lf 2105595)) (lf 8633913981795782049820)) (node (node (lf 101717107859607) (lf 137998642249748) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 87963749056524) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 96761989693482) (lf 3309867) (lf 3309867)) (lf 8043600170231632674868))) (node (node (node (lf 83418980840616371454885892) (lf 8633941019886220738618) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 125358554284229) (lf 16845832266) (lf 125358554284229) (lf 125358554284229)) (node (lf 62129454243941) (lf 855765297221943316) (lf 62129454243941) (lf 62129454243941)) (node (lf 128654940913716) (lf 1071965570347909190) (lf 128654940913716) (lf 128654940913716))) (node (node (lf 15033704604) (lf 9150611991234194735176) (lf 15033704604) (lf 15033704604)) (node (lf 129756332400836) (lf 8191029983444245594120) (lf 129756332400836) (lf 129756332400836)) (node (lf 974947) (lf 101165807435802) (lf 974947) (lf 974947)) (lf 1736788)) (node (node (lf 4228243495) (lf 8855491123045232099428) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568621060294) (lf 855758702970912776) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1157561459784024256) (lf 936836690403262496) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 8412724189696705167388)) (node (node (lf 136902151184567) (lf 137999715434522) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332622901280) (lf 96760244813836) (lf 53332622901280) (lf 53332622901280)) (node (lf 3342663) (lf 130849266286634) (lf 3342663) (lf 3342663)) (lf 8265096207105371308084)))) (node (node (node (node (lf 2483134469) (lf 136351522422836) (lf 2483134469) (lf 2483134469)) (node (lf 11732417495893935505438) (lf 1130522264463933472) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1859683) (lf 114354578604044) (lf 1859683) (lf 1859683)) (node (lf 12214255623) (lf 1071961177267748926) (lf 12214255623) (lf 12214255623))) (node (node (lf 5972860937) (lf 126456320278586) (lf 5972860937) (lf 5972860937)) (node (lf 48933166964745) (lf 1130534361642156102) (lf 48933166964745) (lf 48933166964745)) (node (lf 137454793089250) (lf 81370840383508) (lf 137454793089250) (lf 137454793089250)) (lf 119859250413626)) (node (node (lf 88859811120685952352403462) (lf 8855473095452583051340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192777) (lf 7305631303900850290696) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056518695862450) (lf 4966400026) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 128658296356966)) (node (node (lf 3959840803) (lf 137997836435464) (lf 3959840803) (lf 3959840803)) (node (lf 16711885013) (lf 675621309442588684) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 855774096133701668) (lf 3244303) (lf 3244303)) (lf 8264961094718503436332))) (node (node (node (lf 42334217805837) (lf 7822338321638029361206) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115691323553) (lf 1130517866820010022) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497435301) (lf 101165002080276) (lf 130307497435301) (lf 130307497435301)) (node (lf 136349911810076) (lf 1071971072872398928) (lf 136349911810076) (lf 136349911810076))) (node (node (lf 17594132414484) (lf 9150593972437638709312) (lf 17594132414484) (lf 17594132414484)) (node (lf 114912455614601) (lf 74769609359368) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076833839) (lf 738672807227195414) (lf 61030076833839) (lf 61030076833839)) (lf 136352327729216)) (node (node (lf 101166882275464) (lf 9150621005030519259220) (lf 101166882275464) (lf 101166882275464)) (node (lf 1745107) (lf 8781397851398063046664) (lf 1745107) (lf 1745107)) (node (lf 8121139304) (lf 118754235842586) (lf 8121139304) (lf 8121139304)) (lf 7084360458003596869660)) (node (node (lf 1098979476296319124) (lf 16844668940) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 50033282596890) (lf 87963077918732) (lf 50033282596890) (lf 50033282596890)) (node (lf 3277089) (lf 7674737338654227218470) (lf 3277089) (lf 3277089)) (lf 8265123224305089069100))) (node (node (node (lf 5435957257) (lf 8855464076158700388406) (lf 5435957257) (lf 5435957257)) (node (lf 46734412161093) (lf 138001058758704) (lf 46734412161093) (lf 46734412161093)) (node (lf 65427854647335) (lf 720657309206052884) (lf 65427854647335) (lf 65427854647335)) (node (lf 136350985551916) (lf 936853183077679166) (lf 136350985551916) (lf 136350985551916))) (node (node (lf 6375596059) (lf 8855355999663247949896) (lf 6375596059) (lf 6375596059)) (node (lf 12175328519692063703115) (lf 675614712641273864) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129386946608) (lf 855766399552307222) (lf 62129386946608) (lf 62129386946608)) (lf 126457528238156)) (node (node (lf 11812577444) (lf 8855464099248444571744) (lf 11812577444) (lf 11812577444)) (node (lf 9003002018649834291348) (lf 891813890416492552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105581) (lf 7674701306558673305632) (lf 2105581) (lf 2105581)) (lf 8486367050803601473564)) (node (node (lf 105015642742935) (lf 137998775959574) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 87965896540172) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 118759604551722) (lf 3309873) (lf 3309873)) (lf 102266661453876))) (node (node (node (lf 14228553877) (lf 9150485882748046737466) (lf 14228553877) (lf 14228553877)) (node (lf 56630151028807) (lf 138004682702958) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243913) (lf 7010555462912068419604) (lf 62129454243913) (lf 62129454243913)) (node (lf 102266795671606) (lf 972886378143219782) (lf 102266795671606) (lf 102266795671606))) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 747672307484540936) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 87965896540186) (lf 811059) (lf 811059)) (lf 1053962166686400519)) (node (node (lf 35737416605713) (lf 131956697071716) (lf 35737416605713) (lf 35737416605713)) (node (lf 1108007568620961942) (lf 7969876220142187741192) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3227907) (lf 747687700915863588) (lf 3227907) (lf 3227907)) (lf 9150593952646429409308)) (node (node (lf 16711688377) (lf 16845832218) (lf 16711688377) (lf 16711688377)) (node (lf 123710025179297) (lf 4966400012) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260747) (lf 101166881521712) (lf 3260747) (lf 3260747)) (lf 116560312827956)))) (node (node (node (node (lf 188423) (lf 8412553067204515938358) (lf 188423) (lf 188423)) (node (lf 105565935583414) (lf 1130494776941264932) (lf 105565935583414) (lf 105565935583414)) (node (lf 15504023779) (lf 122052770775052) (lf 15504023779) (lf 15504023779)) (node (lf 100066027552796) (lf 107764488405060) (lf 100066027552796) (lf 100066027552796))) (node (node (lf 50029859676187) (lf 131953878499386) (lf 50029859676187) (lf 50029859676187)) (node (lf 44535120437257) (lf 16845176906) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 82466190868502) (lf 15906726093) (lf 15906726093)) (lf 128655343566906)) (node (node (lf 12416508069) (lf 136353133035596) (lf 12416508069) (lf 12416508069)) (node (lf 101553901350691461298454544) (lf 720650714149552136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007221) (lf 12348637210) (lf 2007221) (lf 2007221)) (lf 1080992560946429959)) (node (node (lf 12550856883) (lf 1130512367248523272) (lf 12550856883) (lf 12550856883)) (node (lf 123709622493385) (lf 101165002031116) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195157) (lf 792724797103882278) (lf 3195157) (lf 3195157)) (lf 7527109346167288709164))) (node (node (node (lf 9887797121271134814221) (lf 8412670160794827784246) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 141300197695649) (lf 1130534359494672422) (lf 141300197695649) (lf 141300197695649)) (node (lf 9003074083391570215076) (lf 81368826724372) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 837764092583575559) (lf 7305793463174249873470) (lf 837764092583575559) (lf 837764092583575559))) (node (node (lf 121506840682645) (lf 125357211287616) (lf 121506840682645) (lf 121506840682645)) (node (lf 119311039013001) (lf 972852292208394248) (lf 119311039013001) (lf 119311039013001)) (node (lf 131957436268774) (lf 855766396733571094) (lf 131957436268774) (lf 131957436268774)) (lf 119860189937736)) (node (node (lf 58827831861283) (lf 9150666041026793046100) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933972254741) (lf 891787497708011528) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315284696) (lf 87965896622112) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 8855247889082935050268)) (node (node (lf 34638307680295) (lf 138001997414412) (lf 34638307680295) (lf 34638307680295)) (node (lf 137453719216338) (lf 96760244682764) (lf 137453719216338) (lf 137453719216338)) (node (lf 3211559) (lf 999890383050194982) (lf 3211559) (lf 3211559)) (lf 9150593961442522431532))) (node (node (node (lf 1812111379) (lf 126456051843126) (lf 1812111379) (lf 1812111379)) (node (lf 97926090784102505085681668) (lf 1130517867491098672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 720657311219318804) (lf 131407143297191) (lf 131407143297191)) (node (lf 105565196386356) (lf 7674737355146901635140) (lf 105565196386356) (lf 105565196386356))) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 6493929528659879837704) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057660081) (lf 972859988790296598) (lf 132507057660081) (lf 132507057660081)) (lf 1671244)) (node (node (lf 129754184655012) (lf 9150639026026098540640) (lf 129754184655012) (lf 129754184655012)) (node (lf 14967054487) (lf 101164197412872) (lf 14967054487) (lf 14967054487)) (node (lf 1941725) (lf 7674728328156437577760) (lf 1941725) (lf 1941725)) (lf 105563585773596)) (node (node (lf 9076653869361651925142) (lf 1130512368188047382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1576312102422429726) (lf 101166075904012) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3309887) (lf 1071961172301299754) (lf 3309887) (lf 3309887)) (lf 7822320306140008218676))) (node (node (node (lf 3691175955) (lf 8265060181606887161914) (lf 3691175955) (lf 3691175955)) (node (lf 12027736546106338197510) (lf 138001460576318) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738633) (lf 101165002473492) (lf 66527500738633) (lf 66527500738633)) (node (lf 123157516910646) (lf 122052770775114) (lf 123157516910646) (lf 123157516910646))) (node (node (lf 6644097059) (lf 9150666034429723279432) (lf 6644097059) (lf 6644097059)) (node (lf 6375989323) (lf 855758700152045576) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 90162772344858) (lf 2007267) (lf 2007267)) (lf 1785946)) (node (node (lf 11216124826914795126800) (lf 9150666050922397696102) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769429) (lf 7969885227341442498568) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 855774093314965540) (lf 3178761) (lf 3178761)) (lf 9150611967044938924060)) (node (node (lf 32439015923739) (lf 16844931098) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890961569) (lf 855780690384781324) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244369) (lf 882802288954474544) (lf 3244369) (lf 3244369)) (lf 8634085131775761973300))))))
set_option maxRecDepth 524288 in
private def p25191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16f4243889513e2182c51d4895804203ec79f878182861dae2df86f78c2a1722305cf0d1376276402080450b7a121c2a585490a16140c1d78465128d16f61b689ff146a2a7406b80fb060e3c9c02789c08a7f0adc014404586da059c0a6804502f614fc4ff8a35153a035c0108f3f060e3c0a2bdcf330b8114fe2a58549090e271c2bd80210a7e1bda2bdc3010af512e6075824a808b0db40b380450602121c25c860b0af217042de8a3b0e3f008479f45bd8aa2153c272854b0a921c7c4a68f3f0a7f0ebc4f84045829a2702020c53f13763d04281850b08da3c344ec81671e3e010479685bd136a26bc4d88f3f00b2032c781404180822764786854b0ed6011417d8307060a2a3c7528a928ed701540278780808b3c7c29f80411376140c285846d13b23c343b580450f8e05344df89c305261e06014898a8ed73d040b3854b1d4a15ec2dec14d0f8d15ee4da89af138e3d2c79f453f93763d04281850b08da3c344ec81670a9614fc51589f3148e265c1828055136e004c2bd8293149a292c2de8ea514a20ebc37a45bd936e27cc2a9854b0a92031450680b10b7a1e04166876a8b7b032c05880490076164c30985888a7f010401442bb8a9a225a020c9bb1e82140c285846d1e1a27640b385510a9e15342a58285008226dc5158a47009e0c142bd8997057613a452684d112923c0444a42bb8aa615442a7850d0a0613f415d82bf09ca294c29f8a4f069e133c49a838712fd15ee00985bd004e044c2bf800f0ae2179413d4041850a26ec281850b08da3c344ec8f3d00822a2c2bd4f3d808a017402789c28af7059c2a585491e5a15ec02c80551322263c4d08eb7090e251a796c301060a2a322bdcf410a9a152c2a4857b146627f45468f3f090e170444989470af2028c7a4457b9e5a3cfc2e285bd0af626842f68f3c9e5b15342a5854913e228d4243824f1126251c13d80a30afb17bc024857d0b3916f62de85c50ae215ec2bf85ed1e593d2e2e080d70af23d262cb80489e8f01242c985970ae215e42bf85e91e5b3cb40134f45809209ec2cb8f438c2217a2780c54d0446089c11481bd030617442b885930b7a012408a8f0095170a147a085030a1611b40b385530aa2153c28684fd008a0aec15f84e5069e14fc54584cf1e8624d44bf85d1070e15c451c85bd1e7d2a2e7a08a95151628f4182824d1e7e09ec2e286090bd901167a085030a1611b42a8854f09d201127a1c54d0a9225ec44a813b02fd3d060108023146501160b3854d0a96152402282fb09a225ec4a48895027605fc2e885710b2616f40248f3f1e03028c4f84045946e2a3c79f83050b8a15ec2f6827c808301640208167008a3cfc5058f01145d3cfe07d8112808b016402280410b8a15ec2f68f3f14263c045354f3f850a09f279ec24f04f53a8e2a7854d0a1e140c0f0824b04412986127827e93b3153411389bb1e1a142c281846513b2297c5168a4101f605c401081bd022217042bc859713723cf45308049009a3a8c5074f3d86022972751c9b90a9614342818ea514c60c1c024804b13323b0c751836e94c3152c4fa80d70196298c7528a0e93b328b452080fb02e200840de81110b8215e42cb89b900a20bec02489d913ea035c0658a63141e17142bd85ed05f600842a583e307ee0db45308a5b051e115413e49bb9e7e3c7c79e8f1114ae26ec0a686589e7b153c2a68f3d0496088a79ec54d1e793cfe2a68a431e7b072c1134f3b807205f479cc58b1e6f18542e94f358c221682799c6110b2d3cc62bd85d69e5f034c06b89e69e5b001c13d49d993ea034c4ec4f2b8c1a16b2794c54d0466072c1104f2782c600842a680491dfa165c1148579044217040de81109e4b3bfc11481bd04413c3e78785bc9e47184c2de4f218c2a16a278fc55102b53c7630985e49e3717a413c4f198b523c5e30a85949e2b153411b82229e133c242cd4f138aa615342a480c50c6604ec3104f118a9a08d41114f0f8c2615fa2cfc6150b3d3c362a682230a9a089c0f68a769e1715341114f0982223c1e2bd85c49e0b106c2454f038b8a01242bd859a9e0315340e6823504413bfe07d81109dfb05f477dc0491df3174430985929def0bfc5504ef58a9e140c27e81f10a813bce1a680769de313242724eef8a3a09841e8834e8a8714741cb85429ddb037c1254eeb81c60fba774c0a1016d3b9e28f819b036d3b962958ed89dc714642b185409dc314642b1853e9dbf039c1174edd80ca069a76dc0e5045d3b6628c853e9daf03ac20a44ff8a1613fc74d4ed5836201ca769ced3171e0a445bf45478aca151a769cecd17220a545be4ed18b7a3b3e30985d0841715341054ecd854e0a3c5c14ecb8a5a0a0a764c5eb1d8f18342d14ec58a5214fa761c2bf00513b061e682f09d7f141428883728003001c000829104f20ddc18e4ebd8ace151a75dc5270a893ae60d9807a9d6f0ea475289a69d6b0e942a34eb38a32151a758c5490a9a226a1bbc5e50c2617f21b8c3770a0e0dc2757c409080215824d3c9a1075e269a756c51f02161102755c0ed01de15b41f985609d530dcc1b8852d1d4f0abc1414ea587f20f8a751c2b705053a8615d80289d3f148c74ec38d0a713a6e1ea85609d330b341d94e97879a158274ac5230a713a4e29c8e9189e6069226bc17909ad3a3e0ca820f04013a361898317121d) (q (ReplayFast.packedGroup 6 0x2a1411385d51f0a2a4c7b38a3b02d23dda7c2c2f5003a093c7c24fa38a92132422182f500ae00740b580490b2a165c30a86110b5217242f485c1001a3e8c5498f671e7e28ea7d1c01d1f0b0a4c13d45d7846629ca2eaca9d05ea015c00e85e90c22165c024816102d2298c51d8f1503ae28640468f8a863b17f418e459b875e035c00e85490a9a3e147d184c50992132c26e844314fe292c52e822300aa058411481830baa175c30886090b82166c79f8049146a0c0c7b38a8c9f47152426289e71f0a0ebc2a9854f0a9a29fc54c8fa31e2a104450a83eb0d313e8e2a7855109d93e8678a8a5c9f3f152426284dd1f3b29742a8854d1f393e161d789e70aa215242a68f85098a13745258a5d1f3b27040ad814d0c813e6e4e0815b1f2b05343ce4f859f2a05ac1d780d7003a152454c805705f201242cb86110bd2170426484431f0a2a347b38f3f14693e1617c801d052609f24f3cf9b1f0a279c7ce8a85011a28647888a729f0b3e141d78f9b1f1629fc0468a151e2229ba7cdcf9b1f3a2a144a48a729f3b07f45284f9b875e3e147cd8a7e9e133c240244f9b929229ba7c2c1fd1f093e662648f9788863c0a7cac3af14953e4e2a484c51ece296c26e8a8e9f23290426e8a4c9f1f16740244f8d83fa226e2a4854d090e226a7c5c9e7075e27827c4ca4b060229527c3ca85075e29fa7c2ca4b075e29427c1c0490b26184c2bf80269f030a640918a74943f28f450f8a089eff121c16c4f678a923d9a006c16b03fa003400780ab05a2051a7a3c299003a3d1a2bec57d04f93df60ff84fa9e5b3cb454b82fd15413dee2c980488f3b08ac0fe879c9ef33da40b28a449ec7012422785930c2617447b18a450296289a7bbc0fb1e053dd617f89fe9df301241158ef903053dce149831e838b07140df84fa9e073c0c0894f71896201027b7c447150d3db62e286090b4a020a7b0c54b0a9a3d841078888915f152c4574f6b83fa08527b4c16b02c229627b3c45f09913d962a785510996139422f8a4714b6284c53d816b00aa3d8e11581829def0c1c77b4f618a96211a7afc60d0bb93c5e00880491e2e15ca7aec59b02823d6e30485ce8bdf17842f74f598bbe3d5e30485ae9e3316540244a1783fa012478c80a493cb285c4f24efb8a16140c2a48efa9eab07f40a04f4d9e9a01227a9c60d0b993d460a180390b9e18242c84f4f9e2a27d27a6c60d0b31285e50b89d30132263250bc091011e26424f2c9e5142e02344d24f4b89ba13127a0c3351e7b0e1c1a14f338b360122767c193034d171e2e38ecf02f93c9e26888989e4b03ec3c0c7811dfd3c7e0f682449e0308cc4fb4efb898a1192751c11d03b92a2e53f8301151128f62a48724945311c429b45718ae2092a50fc9f3090e27fa50dc33509f5269e4d3898e93b3152c2a785510a923a944e4c4ed098926fe030845292f715c44bd81750082153c2a885491366131409b853f09d926ce28585030a9211a4264497b82ea26ea4a4c54d039a089a2b8c54d0ae123260e68084918b08d40764813832606923e5ca1f13a2032c4e9460b80923c5c2e445bd8c26171a2bcc5790b7a26da2bdc0490af63bfa2c5c6110b8115e60a8814d144115d6308858288a7007c51e41778ba2060a020c041137605dc22941c180ba01220bbc1770082070409689e1134202347888a14838305dc4ec8f0d0aa2153c27281c1145115c611181ed044d070654f81c1099e3c7c3e541c18296292a0bdc40501e505de4ec89bb1e1a162c4a4860b090e070402c8177046a15e20bbc1c10b16182c07d8f0d090e00844ec81670aa2153c2a68549044206f477f85bf0aea17240a1817702f6139446241c19e1a182c24389bf1292162c18089d902ce26ec0e080cd0ae205342bc82350aa2153c2a4850b0a061394232881302f225ec22389c890271524464457181f600842a681430b8e17242b885750ba216fc792817c8af315442a785490a16140c27284651366286a0e0c0fb0042059c2a685491e4e01240a585970af2170477f81bd038208840f981a51025182e4df89490b160084786830113b2059c3058a8b141a033402485970af217040468997025a294c510844701ee044a545cf11129128f602485970b4315e42d08082943f033406989ec937f162c786804113b226ec4eb8487137d27a62e48f3702fd26fe2a8854f0a92142c28184e508ca27a44d9c4cf088e25ea4a4c9bb0082114e2298ea28b7b052c4d9458b937628bc78689bb13b208342c58a0b046a15442a784e5147a133c11788cc8b173c344dd89d9008228ac4ea801f0602059c02c80cd147a133c227814b143e04b4046899488a7153428785031e22078411343b1946a1154546404193760ec40208a3488a318542c5444f9df605fa020cf0d00820ec42238a9e889b06f477f43b1808226ec78683b113e2111c50343b19e1a16f402089bb089e121c4a48a3b06da28cc228844d090e0ec2227cf0d0b7a121c0208453089e0ec64df83b109f607fc75849bf8a9615244a7494d937e0db44e349498a9615241d7894e8b7b010478689bb145627cc22a8a4706da292c52883af008b152c37f40419e1a27640b389bb00820db40228a2b14a227cc183836d14a2035c01085bd0092182e02789b68b7b00842a685970af2170408a81bd044d0116020836d1e1a27640b389bb008a) (ReplayFast.packedGroup 6 0x9cc18483b18a9e15442a489c884e70c242a583e30aa6153c2a8854913660d74264841505023c544de82f1150e29fc16f82ab0d75027e0e2854b07c6003404f859d04e626ec30080990bc909ce2ce809f001a071400e827312920c141d88aa10bd218442cb8049019601042f2c54b0bc9180654083f5150509ce13989b28bcb2a047528a108b3b027c2a581c507c60f94006801d05ee0a4c2f28377129226ec5228a5902da134418f86010bc2167402480a31525179614982f7013e152c0e283e307ca003400e85e512922a843a780a300922a9c7b2474f8a0609cc285846d154a0aea2f2c293003a0dda286c5490bca17b430986090bfa171418f81130996110c25f409f84e6152c0e283e3001a0074281854d0a1a027c3a785d713aa25247968a3302da1f2c0248a8914fe279c54c47cb8a9a032c3e58a11153b075c1134a89849e00742cb86110bd23e0413c4a338a960f8c281854d0a1a293452289e787ea089c0eb837493ab152426284dd15111d3e04f854b038a0f8c1f2800d003a153417b829306ee25243a78a7f14963c54113816d142a06f40eb80cb137e27823a7c00d003a07142a583e307ca0a4c1bb894905ee15242a6824f04f217942f486130c2217f42cb831b05be0b343a7804901461a7a3a7c16d136d0dde17b8549098a1324265844306ed027e139800d038a00744d98949060a279c79783b10bd218442cb80490196027c50a85d78a963a9478a8a80813f003413989b312920c144f38f2f003a07141d885e90c22165c024809f0146032c2f286130b12154c2a585490a9a28cc4ea801300760b342eb874f1d4a03121d8c30504e6152c1f1801d1d62093c1d88a9d04f93cbe0b6817114553ac6182854b07c6007413c827f052e115479749e7801a09cc4d989491d623dcc00e800d04e626cc4a482931d623d9418285030a1611b44f382ba9ee709cc1d8437784fa0ddc18f4f65860a09cc2cb86110bd20ec413e4eb18526003413989b312920c142a581c507c60f9400e824f04f217942f486130c2217f42cb831b059a3ac44f3c0a3009205c44f34aa78b2e18442f48293003a093c13c4aa588aa2a4c5164aa182ce05c4516400d838a003454bc0530096015c54b4a9b8386121c4104a978a96270c75289b0946709cc2a5850b0a0615242a689b308da28cc7528a15143a282c243859a94672a6455284870bad27ae2a58a0f1d4a297a4eac54b13863a9450645d784e6142c28185490a9a175c51b400d9466071400689d513d628cc00681fd0a921534167869e94b708342a5854f0a9215345478a5b1d4a284c124822b10dd2a5619284ec93ab07f413982fd05ee3cb47cf8a98801b28cc0e2800d13aa3e344f5ca8d06da27841ae8091153527560068a3302d6035400e80490b26184c2fe85d1041a07144f589d50a960f8c1f28549098a132454a89d91ec927ae54b89eb06ba02445534a9582ea15247c98f67098a132c18f82ab152927560e28a3302d603540fe89d501f62a8277bc01d1f2d27ae54b836d13d5114e06a84529543083428785030a9a2a8454b836d03ca27ac554c1c30ced2a8600e8a398a923e62006ca3302d6035400e80490b2e18442f481c507ae152c0068f8d07c62a7451c8278953b0a5c1498a9b07ea2a6251cc25107650036519816b01aa007402485930c2617f40fe81c50a9615240068aa1098a3e7c1f184cb15320f947b9400d946605ac06a801d0092165c30885e90b2a18542e485a9038a003451c801d0a9615241f1827904fe0a5c22184c9154a0fd45534a39803a28e2519c1c5153a3e2477b817301aa071400e80490b2e18442f48a4b14663e145234a33849e28ca51cc29304f128ce00e854b07c609e414b829315512756519836d13aa0d740488a389e5f28e41fa8a369def071452a8a9d81aa00742a5854907c60f9454e8f67098a291c7bb84cb1dee294c2f285e90532184c30885fd0b2e0c7c02481651f212a7654e8f471e5e3ddc7c2c36d06ba293c04889d69eef291c17e8a4a9e8f05940b78a2c9e5f035400e80490b2e18442f48ef7148e3ca606a836d1456114c4eb4ef7803a1524525824f04fe110c2644aa9949a0fd45274a9d81aa142c281854902ea1314264846906da292c5158f9113ae05bc17a845380c2070c2294a938a9e15442a6830909a213a444f45d788da166e22a8892838b071454e8a93150a166c0e280410a9a175c1114a938b3607145558f8d14a12a265408f2914e128be1198a6a93cf15345188223046628ba4a4cf0d15111776009803c838b166c1d78aa1075a3bdc06b801d0a9a292c0b689e714fe089c54980490b2a165c2cc86150c2218342e485c10bba25240e24a9380a601547d08a1493cf175452549499376075c78a8f8b011a28522eac54d090b07f435241c582da153451a81c514fe089c0de85d4838b28d407d816d01ae07f40a3821b090a07122eac01d1dfd166e2ea859b153a279c01285490a9a131426e8a631552294454980d51e5e2a144a4822703ae04da549c16100aa15242648443003a3b445498f67147603ec79f8f030b820b3c30885cb028d3b4602a82fd1e8d17562cd8aa300ae00742a4854d098a132c52885d5008e035479780cb150a286411382231e2a06f40eb822914c628ec0c1c1831da23bfa2eac5490992110c2cd8a9d05ea015c00e854d1f46))) (q (ReplayFast.packedGroup 6 0x1d143a683af14323e544e3474d8a96153443687a1045605344d847458a96153450789b914c602c41d7874c8bab152c52089b7141a2944058822b075e1d4a0e2c1bf038a28ac0fe8a2d145628dc2a985510a9a056c17889b505be05343cf41c5837e17540e287cb0e89070617a81c090fb04b452b47cb8a960f8c1fb83e507ae00847a385530aa215242a6815b05e221f40fe87cb14be270c0a687a30f420b343cf47cb8042035417a88851372271402e804908a6165c4d686110f962532442c2f50042035402882df0092164c30985fd06360a14014487d9e8e035452089b7149a293c02782f500923ca42cb8a470c221f2e127828f1e351d162a9854b0aa215340ad82f10e8a07f441087cb14be2a8c0a683af0f4120862a8815b0a9615344dc89c7075e1e842bc812d1037143c281854f03ba091445747cb8a96153416f879f10fa05341d78a628e8b152c4db8a51149a0ebc3e545a385ea012402e805b141d07162a781bf0492154c2a5850f0a06154417880c50b460f8c20a835f03ca07122d1c55102b6154c2a5854f0a9a10443a281fd0b460ebc3a6887d110a21b43d0803701ca26c23a2c54f0aa6104452089b7141a294452682df04560fac45345d59e8e035400689951346265c4cc802100ba0bd40fe80fb0092165430a85c9028205344c5444d934e253c4cb41c58aa615442a682f1018a17540fe81c50e8a070c51b8a0b089a26d23a2c54d13a6278c22689ac8bab29345068a2b136e275c16f80b103861d122d1c54d138e2864551844d81620b7c3a541c58a9615242a68821103a0b3440d41bf8a16140c2a4854d037e071450f80d501a617a453f8a31148a25244ee836d090e11b453d894708aa028c44941c5889a27e406c8a2f038a2742226c0d501a617a44ee81c586da26ca0dfc00d038a113450f81bf0baa143c28181e50a9a07f42d18a35155227822d1c50f0a0607940fe85a3110e22247c68a3e9113070c09789da910f07f42a686768bab221c4ce45a3801a15242a68995131a2a6c4d541bf889a287c0e281bf001a265c5228a2b13ae008403081c30106168c30685c3025628842cdc0f7022111362878503038a07942a9855105f6166c51e89f913fe27c44e88a010386113454b459b85f607142a9854b0a9e15442a4859b1366132444483e306ba0a04178841501be175453f85e5150e26f454182df054e1aea444c2fb0a1e140c0f285530a961544178888914fe3e1c54087cb137922262a585490a9a07f433b86970d3e1a4c7c582cd038628d2443c12f14d1166e17d850f0a0607942a9854b0aa215245228a4b1456275c0e186850cfa113617882cd0cf1071622681c5143e166c2878503025e0774042459b801a152c28585030a9215344ca899d134226ac0fe8487110e269c1b6846d0b36267a0e2c44d001a15244d984c906da22240e2898e91130a0401441c5801a152c2a689a7038a26722b8ca9900b62852260c00d1322016c4d1444d801a265c0978a42837f06fc0b58169146106fe5488a4483073bec260400d837e15c4544800d13e227d4006844d0086011c0df85490a9a2a844f98223044e08a40de89d5030511360df844d0ae3153411381cb001a27da226c44d00aa014c0df800d1e9e27b2226c44d0a9a06fc111800d13e2058c78089f4889b2a240df800d13fe27c422682ff05ea28142b88a00889b00340df801d0a9a01242cb89f30c2217042268226837f00344fc81bf1541122652e8a41090e299a0dfc00d154e2a3c5538a89037d0eae19384ec837f3d1c00689ff13fa27c40df836d06ba27440488a02837f00344f980fb147a12244fa8055003a152c2a4854d145e28147ba8f0300923bdc2cb84bf0c22132c2e0844f1dfe04ec29281bf11120eac27d4eb187ee0dd2553ca89001a152c2a489f513fe05941d884c90886281c76880cf145e3a944f64aa59ed23de45204a8995122a860068a1e95130bec0068a0115120bec0068a978aa6152c2a889af05e21f2c4ff4a9182de28aa547cf6713f92a2617d800d147a154c2a889ff05e20b3436f4a339e3a15fa517c0dd1409251e51889490a96142c281854908da29ec22a8946830700740c14a13815a03b24f3c14d0f4122be7b088ae93bf08ac45749d5899613124e4c34d00e926fe2a484c4937713442a58950929f152c2a681c48f970b7c368474f849e3dfa2f9c487129d17a606a80d71509175e0c584c48b3b05a477f42fb8a923d2a139c5e7008b18542f9400d801a01120e2c1fd1111027e11e80ec801b071454b82fb0e9e0bec139809f0a9607141f1800d004a15342eb859d044e075c2f483f513c917a62a9854f151e0d7420a42fb85f616747b8859d04e6027c2a581c507c6003428785030a9a175c2f483f50446089c11981e106da284c04c8a9085f709cc2a581c507c600344a482fb0b3a0ec42b8c54d0446152c2a78ea50ae10bee2a9854f0a9226cc2eb835d098a137420a427384e60bec3a7c9bb0b390bee00681c50a960f8c04f82730e9e252417d83090aa6153c2a6859d044e3c540de81d70f9610541ae8a4713be05b44df474f8612153c2a885490a9a3d9c2628a7b044628bc276427386120714139859d008217a62a583e30aa6143c281854f0a9a3c541118227082a08cc1af81e08b3b027c0e2800d14f60db41ae89dd01222a0a139c1c5001a) (q (ReplayFast.packedGroup 6 0x3c4c30d444d837e1534119822285d70c8c17543b18c26169a167c04f02a2005c01c41138c2218542dd85c10ba6041408982bb88de05fa124c74514a10716006899a830715240c141bf801a06fc0e2898f024e27da0e2c1bf001a09240e280df037e152c2a7855105760b3c0fe83b1024e04840ac8a6f089a3a9427689d908ca152c7528a77152629c2232c5490a9a29942448a6713d6133444c444d83fa152c2a68a5714e60ebc3d0814b14490ec616781fd057607140df800d089a0ec4232811f1335119600689990a9615442a6899302b21d321d8c00d1d6e0ec2226c00d133226842a5854f0aa226ac2268ea509d21e8a167c1bf001a265c0938a42857706fc092800d0246266a0e2c1c5037e0034124c99d024e29a20e2c54f038a09242cc81bf038a153c124863f05760b3c0fe8121113615440ad854d14ce28742bc879c859f03542a78249154a15445208a55141a0c0402c822b0242139452984cf0d6a3d8a15dc1bf038a153c124863f01aa2a942a48f6705760c2426284c90996119426081fd0232049c09088af0ae20b3c286857d141e013c4d8457d80b201344dc42cf85fa0b3c52d4571804629aa286c0490b26184c2c4850d141e288c4dc80b1002e053c01c450d8af2113a260ca41141a3ddc523805900463be2232c54f0ba90aee1d881c5837e003415d81bf001a071423281bf024a1302268c28106e9130600685490a9a26ac4cb848703fa1a7a232c1bf001a0aec0df85490992110c7b382fb01aa11945258a990ae22a3454f816b00460bdc148857c88cb03540df85490992110c7b382fb024a00344cb84c11346267c4d4816b05ea008c127837785223d1215dc1251339071609289a08383182c0a341bf8a96153c2a881bf038a27fc4fa82bb0bd23a9450081c1141213a42688a0913e2142c28184650b46281a0e0c9f50a963a94500805d13e200844fc8f4707c60f941fb8a030a1a165c0e080d913a20db44fe828f06ed165e2a58ea51402017417a800d131e164c30985fd0b2d14362a583e307ee280c1f289f51d4a280402e82f5001a263c01089f90a9e08a4122812d13de03dc2f280d913a20db428689fc8bd307140df85e90c0227dc50489f5001a263c27e850b0a9e15440968ea113de1394503843b13f6133c21489768c0328244ff89f5147a154c2a7855109d228044dd84d1059a0bc448e45e993f227dc4f889f5140a3dd4517800d131e3d1c09689ef0bd2013c4d745e981ee18022f2c753135d165e50384d30f950aee0e289ff037e27e47a389f50a9e09244f68a1f13f227c451e82bb059e277a15dc2bb099626fa15dc059019e008477c41c5837e152c2a78551038a29fc5188a590b2e037c3dc8949151617a475285e509d2017415d881b14d10aee4a48a310a16140c06989dd06da11b453d89bb08aa028c15d481b801a26740968a2701ee058c0108f6f1e051ee606f8a3114b200344ce854b0bd217941f183f715061ee4513812d14d11ee62a583e307ca017417a8163004203dc3dc80d313ba0db453d850d849e0a3c28682788f7303dc02e82f502c618060108a388bd328c42f48a8505fe0ebc534800d133a13f42858551025a18047508a79087e289c52c854b0aa229140ac814b0f7210a4543460194b200344ce812d02c600845408a5900ba289c522814b10da113a2cbc1c5037e29fc2cb894914b228c428585030a9e15442728465150e133c2d1c4471301165e5348a59142228c443585a30612165c17e8a7b0a960f8c1b68601011e27722cbca4500b2032c0b180210092165c02c816300420034410899c8b2f165c30885c11035168e52c8a1100b2032c518816300422a0417a85a30b26184c2fe886d1502154c2a5854f07c60f9420a831f06ba29ec1488a8690db134c543486b9422032c54282ff001a267452c80590042058c02485970c221704522881b104304b47b1481b82c600842a484cb097e110c79f47cb81e60f940148285063d1e8e00685490a9a265c4d181fd090e3c9a226c00d08991d4e0a8804f1df91d360a587a08e8b121c555472f8042044a31fc55102b600344cb87cb133107160df81c5149607f431f468d80ba0be4024463f9f3a292a2ccca15149629742a8854d1f3507160df854b038a1a3475285990e5e07f40df8f4701aa152c2a885490a9a056c3a28821029a013c3d0863f0f460ebc1678a3b009203ec7ae4745801a152c2a689a713ce262a397c1fd0a963a942a68a630b530ebc34b45998a963a947a380d5148228ac528802105fe0ebc40d800d132e152c7528a51136e013c02485930b2a166430986150c1a16242d486070e5e03bc1f283dc8e5f013c05680a7025a000c2bc80388d1b06fc7a380d50a96153c2a4854d04921cbc5158a2d141607f411580590d1a21bc43682cf075e012451d859307c6184c1f285b101d202c44da472f8a9e06fc12481c51e8e152c3a283e307ca008406a85530aa215242a6815b018a1d4c0fe80fb0e5e1d3443589b1029a013c3d18141059e182a435c7cb03fa1d342a985510a921534115886f059a21ac75082f28f9700342a689911f2a262a397c1fd001a15344cc8a0f137202c4397814f10fa288a3a9c0d50a96152452089b7141a02c4027822b01d21d643a985b7059e3d323cfc59900911d162a781bf0bab09242a985510a9a056c06285d503fa) (ReplayFast.packedGroup 6 0x181c0f680f28c0f0fdc2028deb05f2379a302c2770c030d8c6f045d9828e1bdc2ec45fd8a6207722fdc16b03fa03ec2f8c14703c7172c2c5811083b7076c28481e2800706fc02481bd1a1a36cc6d18da903fa05ac5f5814d009e05142e68f5b1ebe164410a8229045634f46d780031662004c509803880072fac0278da3029a343409680ed1af202b407c8002830303740c0459582c21652001c16b000517a60108f0280030bdc00043d982d60f622f2c2ff14c1178e28c8ec48bc305a444a45df85523b322edc5191d69009e00e802682230084088427b804609ea13cc02304f109fe011827e84fb008c13e41178042045a08ac0210229020e00f80828baf0c5417245778a3215da2eac6110c0916ee30885ba8ba7184c7bd45cf8c2617c22e4c6090c1d171e30686068b6f18342db40118c2a00422dcc6150bc515ce30a85b8802315cc008421583fa03540b582148b3b00842ce45c5836601ca2a1c5290a85151e28c85468b83146475d45af8a323af221dc51b087506e628f81b886a314741a844978a92125a1dec54b07790efe2a583be8777152c1dd44398a3610e2220c51b088110f628d843c887f146c21f43578a3a0d5a1a9c51d06a50d3e28e834e86ab14741aa44958a92125224cc5490931124e2a48492836f147c0db41bb8a3e06ea0dac51f0369150628c85408a8b14642a242098a9a0822103c54d040d0f062a583c08b5b149c77045a7801a26922d2c00d1341168e006899e8b4300344cc459b801a263a2ccc00d1339165e00689a88b2b171c0a145838952158211fc23f0ac212a40f9810e80930214024457d825a360a2bbc39d1d89044e01085cb022617222b8c14d180d154e2a980b1015e2e9a2a9cbd70166315a281c12d17c5000e0fe81470b9e18242c883d9000600e2274c1430b92173c30a86090ba61644236c17d007208a45094453829a052c5f143d981aa07f413ac46d0149086e79b85c88093012410d8db31bfa376c60782751b2a04b4708427582c603ec0a681430b9218542e985cb0c2216ec0278017112a05fc082846f1ca9086e10d8d1d1b52373c66380d503fa0184010816f01f6070c229421b82ca0f6413a821a889b360c0968dd484eb059407d8275194a2ed40fe81470b96172430886150b7617042e98ccd029a013c07d8021025a32dc00b8f3f02fe04142378ce284eb070c07d802102ca09d45e4814d0f0109d60e180fb004205940fe827487b305946d18d0d19762fac06a81fd00c2013c0a681450b92173c30a86090ba616bc05280ad016234f40be8255845203b210dcd17198203540e18dd500c208660108f6d004204b42cd8d82842f35e40968dae8303020c2d284e90435012612a844d075208641ec8da91b462cc46868cbb17d605940fe801d00aa0354009814d028a17242e786150c1216542e985d90b2201242ee8039015a02c469e82171b7e060411480f507ee13060488dbc830305940c0830d1d4a36ea10bc01d02ca1a346dd82170452024407a84051b790f660e185031949086612a84c104aa113406a82191b52368c5988cbb17d605940fe801d00c205341ec814484330354010816f0432373c66381fd01f60184229c14707b316842e5421982de008410c81fd01f609d60a385cb0c22170477f421999822d040468d3f012237a410c85971bd601540b780911bd2023469f8275080a379c17c8452843308a4030816f0042035410c427582de114c1ec885084ab36cc6fe8d251bb62d9c6688c0f0042058c07d805501a60184009814d028622542e585c90b9e110c30886150c1215dc2c185950ba616440088027009205fc01e825504ea0c3c7208e4b1d4e393a226c571089a13066868d1d1792345c010816f029a3c92226c571098203542a980d502de11346e78cc703fa03ec030850d815611b62868146889b05bc226822908da11942be808d1a7e02440448de918e2168c2cc4219843216842ed45a387ee164c524855f017e3aaa2ccc2090b3220740f98ecf0f9d166619d83c088db03545a08ae903fa3dac0308f5901551136226846d0b4611942be808d0b31168e5a081fd04122062236c22b0afa01842368b410b3334fc0488de90b2f0fdc079459387c60cec1df446d82de008406a81fd08d915f60b7802119822ed40fe8eff029a1dac0a245798942056a2b8c5711a1a070c652457181aa140c2a9cda91b4632ec5f5816503fa01840a680ab028a14367a985ac8a070354010816f0386331c5748cc1176a01540fe80fb002605340a385cb0b92173c30886150c12160c2ca85d30b22009c024817f007a0a14265830f05b60cb466e44c19a3e384417d84c11b5d13a630485de88cb05bc01080d51ed6119477f44c182de008406a8dd5199a07f4030846d9dfe02ac7ab85c488cb170430885da889b218422683bd108d11362af84970a220f0442342fb9b5e070c6664249837e15341138a3d037e140c287844d03c23c542a9850b018a09241b689b308da3c3450f8487145628344db8a470162115431842498aa606fc78a854d0446153c2a8824913da28144f98a1f135e0bec1788a0108220fac16f887f027606143d64249837e3c542a682230a92092450684870bae3c32124c553018a152c2a68249075e18ac34b80b1136e04ec0c2864a84931524528824908ca271a244c5e10bf5119626280b10312)))) (q (q (ReplayFast.packedGroup 6 0x1606114823d042a06f404282fa89d30f442b043b183fa05ac1d885bd09d2002c0a34503825235e2274c1fd01aa0292226c223061f0894186c19f04150416253815c80bf017c6d7404981f2050c02481048577131c26282758846125a115c395066e3bba02fc12f0007000c02f8df684330c0c2f44217837a167202fc00300be37520f1c421092d058e211846881ff126c24b405f8006347c0f180fb02c6017c0a681431eb616440278021000603fc06580b10c0e3ccc10b803f00322d6470d8ea11c560c34226405f8006301a02cc59d061e3882001c00300b236a46e7805f1a8608643048b4e843330046d481691a3a350c058804d022604b46c64113829e08aa02fcdcf01f634740b48c01046a044c5a7804b0026017c63c88c9198e024470380ed015a085c0a78d8d0b0237fc7058169054a009c2e8857e80bf08d407d816900be02cc04b80891c0e331c0e6835f1c12035c2e18274842f004c0258f508227373c0b48c01025a23146c680ad029e08ac0288e0500520adc70585e10896380202cc00303c613a410b88c9194a01640468b0480b3016468b80fb02c62f240a68143025a341400b81131a69085e10b8219011a184210cc16301f608640098606843323240468bb4842f016410b8bf7168202c40968219002e360a10cc163025a37b46c180f702a200e42c685910b76162c798810505761cba10bc0cb00b2058c01080fb0432140c10b860c8a07086402c8163010e023c2818abd159e2e240a680b104560064592858116e5140e07d80cb00b2058c0108217842e0534058801902861bdc78c8059029a03ec0b181431eb6164401f844d061a0b9210cc0fb02c6181c55e816301f6181c10bc50300b2040410c80e1042d18364648ae88c0f0164058814d1ea113a60f181630006181c68b8bc919ee03ec0a6804f0c1a13a4582460d825a231468280ad0455181e0f181630042000c07f8bf71a7e013c3068b410c22181611a80d3011202446388de902f62fdc00982351bce181c2e9857f0c0a009a309c26f09523b02303ca4b0c0e0be407a8deb017e164a308c8c9198118360278163025a23146c180ad01ee054400b80390b1a16442dd858b1e620414397817f08de37b20f1cd0d03c6368a304c08d1192331a302c2ab1bd916060d98ef287ef112c2f0431d8ba60c7207fc1e301f6000c10680ff00aa0fdc2c045d181f63c8c2de85d087ef03fc0f1800300aa03ec0b084e9180e03ec0108235119203cc5da80d30122306420283f7182e306c17c86019e663c1c7ad85d18222051c0de85c383f60882274c05502c2053400984e88afb03cc2b8c57301d90c3e783830e88a73c3c2ce40ff83c603ec001820d08a62f5c0a6804f01fd114e2b8805d009e2af460b8ea11826301c07d8161025a114c5f181430036172c2dd8105085230722b8c0fb041a15c42be8abc8ae3170c01485d11c560adc2b885958b2a17822e8c57101f611342698e308b8704b446280ad042f085c01445ab85ee35822cfce7d089639aa2cace31089638822c0cbd70afb053407f421781f6114c22681610286178410b822b183a044c269801b182e3a846094573879e031a236c32309d911360b089e90285112624f8560861f0c0c79942179b3a134c2258d9b056e36620f1c1e31a7a000c10b8b311b5e02344648cba84ef0aac6e0421783c634f402c816117d6053405882170457005c07c8f508433052c07c859483c7000c6d7820d17d6078c6bc8235119204b465d8b3101a6004c00f804f029a058407680f3015a00e42c685890b2215d42e98f31004e05fc048830f1b7a10146dd41e3809e053406f80f901ff08bc2ca406f8ac63aca024c5bb0b95000e0df8049000601bc68e8dcf1bfa03ec0b580fd83fa06f42f8406f800601bc0f18ddb1baa2fdc69f822b1a2e02c407e8d8301fe2d040498c7103660746039811580ee0f4c06240ff97ee34fc1158d17016215f407ec1630137013c00b81511e7501be0df80490006078c68b8bf70432376c0de844916823754009804f01aa058c010806f0b7e3c1c22885871e66009c142809b1b06113401d82db0616379c19586071bd20ab46f6409b8026013c7838587004e3c8c2e885bf0ae611440b180f702a204142ee817f04b20c4c172406f83920744009807d009e035452480df02c600840de8111022a002c07f80fd01ee360c226806f18e206cc2e28077017e0cdc28b82771e9215d40138ded055a026a13bc33704ee052408784350c120d3a13bc4430026013c01c858d0b2215d4798802702fe181413b830f069e37847538de680df004c0278163004211b478c8f4908a2167c7908575007602940538027012e204c037833504ae0d02236c013009e11b42bf85810762167c05280a7102601bc19a809709f637a422b860088db009c30280971bd1113605680b30b8a31c2224c44d009e058c00b80f702a204442df8f2308a2174423642199bb6076c66081bd01aa01840b182190b86045210cc1bd02c60354030821916820224638860b01ee360c0488de901fa03fc0f6860d1bda02b422584491bc2183c2d580a706ba37ac1d6c3ad09f5183e79a80828c1b03d41c98eb88c1704442e1c5c31d8e020a10cc1630431078e00180fb02c606fc02481bd03c62f240a681430b96162c2ce41e381f6058c0f18147028607f40a68c0e8c13) (q (ReplayFast.packedGroup 6 0xc0958029056e1e041fb4043825e1daa00dc04900862c1400d8bc900a234ba021c00300be010c3d0809e8087017c0b480fb000609dc0218085119204bc0de821516cd010e03180490086017c001823d00362ba4226806102d203ec5b381fd038601640a340638092000c0318e2b00a2301a04fcb59025600a42ce846480c704bc5c380511579016630785ca8093017c024809f00b233dc04c808d1a3e34c465288c91a4a033c1af8d3302d200841b18d2b06063ccc783821680b3027c024805f02d200840018063022607040ec88c9010a38bc6a483b3037a0d8c068805883b318240b481d90132023466f8ccd19c208cc2e886010b120c1c1818ce519b6137415a818d065a052416d85dd17690766304816901f632bc6b48d49012208cc6b3860104320c1c15a8d6d09ba0a0c3d6818c83830f640068609038202640468cdf199a08cc0ec8600838332bc1d68d49012208cc6b38d6b06ba3584182844b1ada178426e85d88227000c02f8049013e018c08984e102d200840e08085037a07fc04c857b0bf6394472983630606392a0e0c4e102d203ec010850303fa07040a38f5b0b22095404c808d19be3384183830319ca336c26e82b5065a2ed416d8013016200ea12ac1fd02d2008465782fb1ad1044e04f800300be0124089806284a313740b1c4c702c61312089c16901f6044c042835f037a0db40ff80991ca207f40a385cb0b16167c08b41ff82d203ec10a8d548227138400680fb0042140c0e081130132023466f81d987ea0f8c2c9835d078e336c197830509ba3392089c0fb02d207f46578061012214346b383a907ea0f8a031c063001a05a407d802103fe044c46480851c5e35247158a6d076607540ec835b01a20be41b185171e663d2471084171eb63d0c149827d08ae09e40a382511ef9044e3048113011a333426082548227044c1d641ff80c607fc1ecc8c906be0ece6a480991c5907fe031860903fe0eb4046825519990eb66a48255846618020ffc5810132023466f8cdd05ee09520c0c45908ba145a031c4e1001a05a407d802100c602140de8531030217ec7278d5514fa394c04c82f907d638447288f330f3e07241ad83631e0e3d6c2e385171c96045c0a383dd082e115c0ff83ac842b07f42f8418189c20d7c1b681810382355404c8e50830316ac04c8e7b05ee39aa031c4e102d203ec010850303fa070403184c100c202340e181811ad1018e07d81690a0607f40a385cd1e56138401081c107ae08542c080e107b202a403183b28b03359465782f7012235841ae8d668a0735540468cd0842b05a407d802103fa07040a385cd1ebe08540e18caf19ba026417b8cdf04ab0d7466d41139aca0be46b4409f80be05a4001809f0c0e347c07680ad02522f240898d04813f000c02f8255089a000c02f804904aa140c04f80fb01da03cc05684050b02333404281bd0bf638422ecc1490319027e0b480fb01da03cc05684050b02176404281bd0bf6027a2c0c0610122160212ac16901f608dc12a45038006017c3d085028b87109428b45038b86183407680ad1c2203ec01080d503820f640308e2b0a06333417c836d1c5d18360b480ed015a027c0b480fb03fa0f640a380610b96162c10b85d9976a044c0948cb68b8705a407d8255847a0954708458187b239422bec23d0af9027e094809e8983337417c8ce08093017c001804909822c642c08b048b2b0f4c2b0458196b205a430a8abc87ef2f5c69d8d6b1ac2053c1fb42199ad635846b4844b01ae0862260c003025e347c001805f025e04ac26045039c2238ac71082f7038113060b48c071a923644058811285f701840e181808037017c001812b025e00a475082b705f611942ce801b1a0a053c5e442fb846e03cc193818d02921652024c00300be05a407d8049160a0bec07680ad157a044c592812916b10bee11b8b6704ab07f42ec85808093017c0b48003025600a412a8d051a6a2f2400b814f00921784214844b1a520acc6954255800604bc095805f02d209540568c070226364212ac029025e04ac12a85c308c9095612a82fa88cb05a46078d951caa005c0a780490bc210a42258e410566392a17dc68d05f6119213bc12f1609027e60781131b29017e686805f1662007404f8d3d00a602640468daf1b7a32ec464835f1b6636fc13b830306c636d213bcd3d0196070400580f90c1a1f2a04fc05f1662027c0258bea813f36bc001805f166208f45f582771b76027c05685031b66232426080f28a0705ac0898502898310142608cba84ef017c598800317d608f407680ad0a06004c0a780390b1a15d413b80268f9705ac50b41c182d607f40e047b980962fda3d6c149088617823d1c2410ac11e8611b844c8f3b0cdc1a74781809a301a3b5cabd009a2c623a9c233015a02c40768d3e8e9b02b4058809f1a7d1d160cd81b48e5f04bc6ea460d8aa602b439785c50c1a301a397cbe3016234ea35ac49f092d1a3623281bd010918fe4648b588c2b02c40898129164916ae2d58d648c23108421c460d81623522304c0cb01a632ba300c16901f600843004607847a347a2cec16901f607f40a385cb0b16167410bc2170109167609782fb0b39006e0b4812f1b2238c470d842900360122270c0d50196355226fc4e109be15822f4c419085d170e11b80ec8b770cac19684df1d5d) (ReplayFast.packedGroup 6 0x9a11fc30109761724799417783e6045411e82350b1a08a411f8d7f0f7232d45ee8d831af60354108811b024e007c0278d8508862c847688d8108be361c26780f702ed08fe74f8149021e006c28d811f022a03ac11a860f047e031c36980770c2a206a307c3d50792206c369458d829204ec30781fd110e163443f460f82760524442872f0b1b043c00d88130cdd022e0f9814910d60214039808b047a08d407786390b1a04ec444860f113222143d0872f0a3a0f2c08f810f047e224c00d80370db1183e03980a103fa183c5d0814d18ed222609d81490cb61a14033801b1132043c34081fd020621fa2c6c0ef046a08f403981490b1a196c03389cb18662e7463580a1006e054433e867918c60f0c11f458d80e6025405088890c1e2e740a8858c8c1f1e8430a80670ccd16363078c6f18c6070c08f8c68812b2ef464f8d111a2a070c0a88d07023e33fa045c1f3010a163430e808b027618cc00d862f0206204a045c61d1d9e1e8404a8cab0112022c587889b1a8102560438093012a2b74661889b872a00a22c6c1f300e6181c042889b03fa089c2c6489b80e6181c44c889b1762021c5db489b829a053c05a8ced025233a244ccb99029a053c61a812918612256608814f1b2d224e5d88bbb03862f0a444cbef016631aa443c14f02962ffa442c14f02962efa43fcbe1029a362a43ec32505e121be20d842c90db04ec303c60710da02c40598c4a90db181c5ce80af179d21ae11381be9043028401b872f177e052c5de481d879e03ac062481b8cfe1bc43b5870490330dfc10a47cf859a122a3dccd7f196a070c6bb459f8702167a3d6c06500d6031c1e9867a8c2b0f1430a460f8c1e1d3411a8c288f431e8403480670cc91e8630e806b0c511d366108b970162308a307cc2503fa3082109c6a30d12084c3a6863701421bf43d083c50dda183c0ca806d034d1e8635182130e9a18dc05085cd0df91dae09d82cd0ed6376a3a6c689032a1d323c0c13b059a360a3b5ccc10386368a3a6c1f30ce6045407587090e9a3b740634753883604ec166848e8e9b0f4c1e486ed0dfa1a3619a83810c1b01ac1a14213842618dc0f986730d1a183432b874d047a045608a80c08e9b1cbc081871300361c8c09d8bbd02a23442397cbb919fe0534680468d83e619cc08088128c2b0ce41df460d82ae057411e82cb8abe0312109c213059602b40f980730ce6019c5cc8c31029e30ca165c0ad025207cc039867300ce2e6461a814d1865084e34481950406084410986570c1a195c0568619045204a4083815b00e619cc25084ad00ce1c8c36e8b99187e30d401682cb1df9183e0f986728c1b06140ab460b894e056a304c13b0409181e5de8ceb016a30ca302c68b041e1ae2300c2df0db1020e17e80828bf7065410045f1830a056a2f0c10702b916462c8858d8b1a31440598bd08bbb065410145918b2233c22ecc51f0ac1174619882f08b9b0cec1df45cb8da60dfc36745bb8cf60dfc33f45af841e08ba2d5c0b5015e2f2a2cfc3350685167619a83408b2330e405a8bc28b1b02bc0588ba08b1702cc5ed4201827608022c3c2fd049e09fc13982d88b0311fc23d88f28afb11d423c847111d915ee4c487cd0436233a2bac3cf0726044619b81108a1b106c217450385be0b745d1421b82f208b20bfc0f3014714a4051406385ee0a4c031827c828f117c08d40a581a6018405240a38736086a007c01702fd0026180848702da014416f803b0b1216f42e782d505ae002400780f70146051a270c0f9029e050210dc5651db105f60b0817d043605020bfc2df02a200f479c817e89b30874260c19f040d119620c842c88bb0614125445783ee16ba21fc1070369104e1e58560881b0f2c1a744078a563b8a1fbc339069d0f8624d856087bb158c2b043d9894613b21ddced90a0a10ea1dbc19103490ece0ce820a875b099c1aa435384ca0c2e19b8352860f09941ab43058ad2158217dc569064e105217cc51104f709ac21c4277866e0d4212ac267087d08662b680eb048d085e2b5818b049508561a181ff89e214e20f1c0e707e10766277842a83830e4c2074171821606d20b7c3a31dc1044e0c28244822301c41a840fd866a0eda07bc3010ba503761ea80c481a30f1c1df409f81a2034c04f40d181a2328c06d8d2681a3036406a80dd1951027e06b80d519a9020e127829904f6018e519802680bf007c2f28ec90105016625682f280a7108c262404988261564206404386760f0c1f083ba803712740f140038006006c6d1872f1682010c69f8099011a37546f48cc106be37ac4648ddb02de014c68b80cb00420d8c6f083030ba615fc0248027002a0162024c2991bd9010e6ea872f16821ee43978b411a2e292c5248bf70026012466088c9010a1d346ed81bd02de04a46c180f70222010c2df8f0708a2161c01d802705b60a1418585bb1bcd01263978b411a2e15f45fb8013047a00845258a4901a601840488de900be01246ed86050ea603b40798171017e101c6f7856109b206346f68149007216342ba8405004e0aac6f3404982de012202fc0f700b304a46c140498386182a021c02102de0354784401b8006017c024801b00a6015c0258bd7182e301c5e4823d02d203ec0218bb51192021407e8c0e808702440bd8c188037006c024800300c6010c5ac804900be))) (q (q (ReplayFast.packedGroup 6 0x149c23145df9232177a1eec51907b928962598938944704040d54a218212057a50fc06d068d287623e889a9433061c2764a178686285627c81a69427106c2474a118a461f524ebce950fa9221e1be837f0fc91f2e06a87ca90ff11c450040db910e21fa031c05700c5017e06d805e91fb0c2447e49ad853226b24dcc9d7137112d61e684b48157035c05548c58a3a23122c0c4710b010eae2b483aa88db12942364a0f82d63d523a7c2fd0e9d179601185e48c1f0f2c307465b879a196a506c46f08c9176e2b285da806315940184a0b8a9a21aa504c3950f39281e0cf81dc940b149c40d4a038a2611a24fcc421093a10ea4e9c19d040d045e07d8116938b0974286458b93f2162c67d49b187960d424a6c47d08ee12044b548fd8526278a47bc8f7096623f248cc9191da5177e48c8b910bbe2e4a48cc9d3136123d649b825d123123a6237847d08f623d22bec8ef0afa23a22dcc37f0a690c6e105822685ef0f3c2b489c484bf14b4231401985360b8c00c805105ee09344a685e71e8616e42ff825f07020c6a500c5210a6d13ee0c884fa93fb0f441aa49fb80ca02524fcc0b5015e2f324fbc09504d527d60bc823093c7278c14f82a51ce527c6094843a93df26bc1d349ed962a2c6c1438b1693d714b423449ad852226b24f4c28716f1279e1c9807493c7397c1558e6293c3128c3dc49df82763a3a4eec5110a0a0de24edc29505422dc24eccf11037d26e64dc8e61055a398a4dcc2a31371275e1468299052e39a24eac16909c1274e14b829905263a0a38fc1690e3d27465c1828916f1272e7a1827e938f0b8416949c5894e15824ddc9bb16fd270e10f8b64937f09242d249bd9aba0a4c6af49bb96ee0a2c5c949b9854a39da4dac4f3034d26c64d882a9055639da4d8ce71055a39ca4d7c3d1066e0d524d6c28b16e926ae20f843a9353147c74d446b8ad623ca139c27304fd119e235850508cd269e1468e1c934b269467a80b317a9269605a80af178d0eb619b83d10759268e1a683a684e709cc16949a18a2a0de24cfc99f158a2ab40588ac2933f267c55980b315e9267e05a80af156126764cd8b5681031064215407f810201fc78b499b85260a7c70c40b98a5607bc05c4999895615824cbc52910352656035834680a711a4029846a93272d740478ae09323021c570498f931e02340498c26931f313c0448cac931b07d403b498b811a024c615498187aa03ba4a7c41f08d12536126828904f12526211849881570ebc055411782d2045a275c26d04e20d3416344e789ce155c275476581c208ba39ec73d00ce01ac3b2473d8e7a01a43f84947806e02f2479c54d0ac123b62908534918b0cdc457c5310a2d229e2b685609137096c44cc41b0855224e278834291130f3c208488588f621f621684ef0a6d206e0fb80b88f73107c21c467f8a620dba20ec4b3083a122a33ec4ad02b519e633c8010821b12ac086815c8cf3061408381568c2f0a04234461388ea14da008c0110d4912d630982ec876b1414293863c873701c406342d18a4a107427d419980da18da008c19900221caa102c15117e1080e2b38542833301540cbc56702ef14a42a040fd8a220de207bc5270a8102e62b3854080630e6c759401180aa21ac042865901ee05dc101861f0cfe1ee400880430cf9004633d80a1066a03f41da80110cf200dc5d880bb010e02e2008c2ff0142185c32e83cd0d0e196c342813b05a22ef464f8205005600c406d84f70332065c2468011096a3c6232ec3cd0cb91ee62b6851d0c2a0f2c33e80a11a262f0409d80370d0a112433c42038cb203dc042805502ee18e40ca87b9014208145e08ca1029a053c1018d1b1a06070c08e8d088f731ee430a86fe8f731bbc1c38e948cb7006c24f865a8f5b0974215417782ee2074371872f870e172674a867e87df128c2b04177903a0f4c063806500e23b3c33440f780aa05dc74f80f684270f5417840f787ca187c07b85bb0cf6084c06f80c501820f242e4421387e20fbc1eb872f07aa0f2433c867d066a084c1a0472f818e0ef42e4c0650b3e19f207bc3d3018e01c407b417780aa172474f867b0c2a19f405080ad07ca05da31ec4970932126c26345c980d2206211fc10b0875084e17182dd180d05de07780e319dd015604281f7042601542e4823f0c7a05dc40e8e9f0c9905de0f9863b032a05dc30d467786660cd41df864a8cbb129443e465b85e60bc4190826e847f06142bf815b02ae12ac080823f03e6204c338460f873e0d3a11fc10103e608fc29188130cb508fe29c853706f611ec23a84810e1a1b0c1c3823f0dc9172602a81f7042619dc32085230afe1a8429b847b030a1a6c2c6c10902ad15fe0c4860a89a306440d3408b8abe056a02ac1f704260154045867689770194063423f866e08f629684d084230b345d3408b83e619740c8808b0c4205de03381a6812b0f2c1c98276811704540758e9f0d3101560fb821310d602140f9808b022a08f411a858d01ee015404a40f78cb61eb4767405583e6045411e82350b1a05dc07b8055042205445d981c317cd084665e81c31b3d015608d812700a903de6e5815117e5015622180d5042203dc5fb8bb317de2fe455b801f1da201545fa845f17f6133c11f40f78886054400b8cbd167237446e7801f0096020c6e6845f1ba603dc11f857f0902) (ReplayFast.packedGroup 6 0x1e5c3db8523066a13ea3e8cb3910791e5640b841b0f26082c0cf819d031e1f443f7852305ca286c3fc45c9902e1e4c105819f0b911e4e55187930f2a0e3439147958416067c40b87931d2a21823c9c20b033e063c28a881714961e543c94bb3820614323cacbb31d3e1e6a3c9c817071a292c17288170416067c0c78a891d2a1e5451f87929497205c105819f033a292a0d4c3d303512ece1e98a7b883606a2227c4d3089d1ea619b8a7b0f520e5476e827694f711fc44c8a7b034d0bae252826105d52ce60818b3894d315ac5344bb187a6031a5d7c37b04ed2e5e1ca8276902f205c5cb4ba387920efa40bcaa30cae2a8c1d9820b033e205c509886697430a041604b9d867603425cbc1ff15461c4a280c50104152e1e29c84ef0859123643784d5029612325aece950fa12ce6286833f03552c8612e825b11ad2aa62948aa8907b284c41e4aa3932e2a8a58dc26d14712c661cb8276962b14a41cb8ed885cf0b341734a3b850228ea587c31507e12ace0358a1695570e742a24aa9873a07d42a24aa387661072246c41b09192a661668f049513040c0d24a7f80d61342535c25d0b3929561f1837283ff0b940ff47e187921732397c3850fc107fe397853303fd1cbe395872f14aa19d2533c5630aed29560ce81f502e12586085843c83ff0ecc0ff484783ea1502397ca670416063c0d38a7f0349185e18889608c1b07c42a242e58792082c28a83be83ff07fc172867287bb094c2ce4341883e2a92172c1ff05ca19a43fb837f0416067c4eb42d18a5a185a0ffc3dd108e07fc37e83410c1a1c8c1bd8335061a247c74c8a8907ae0b44433460d86820cd430642d185a22a8c4c1434185ca250a0ffc72f0de229ac1bf81ff06fe0d04129853909e614844a5841f14a929ae17286e092530e1c535472f92521cbc1bf859d04a60dfc5338a991d252a96140825e8e5f0c343974aa3850214b4105851506dd2a862978616950f128c4d54a7f8202019421d855f018d29be2518440925324a4172830d1d3e2112494c2e50dc5211e18683dd108d24460ff8340908f0b944948911108e254c48f894594de240a423c37f1d2a211c1bf8e950b3a20ec12b883492230b94494891112cd24a6494894314fe3a54422491191ce251448883830b392446488825711cd2a0e4948a7f8712237a528c38d12512596427837d10650f761ea82e507ba082c28a819f0b9a098c1ea8965018a0e9c75280851d5125961ea84a905e1221e2908810886710cc3f2880106fa1fd2219c433110e0e243ef44338fc20e0c3f743eb907a0e0c41743dd89522a8a1cdce831ae20fac74343138a46148442f42e587a60e6c53f826704ca15341e9843307ba0ca418982e5072e19a4338866f0cc6198433387dd07160b3473d443387a60e6c172881708661364528443385ca29fc4b2881707a6146c2a6856f0ac210cc5418a508fbb0c5418b87dc92cb0f4c4b24a85898a118a53fcaa105ca0f4c19b835500e2205c1868a519496200a4b2c51b094611ae235841d81e6045219cc0f301890b96172831386720f4c1df42e58626259420e86ff04ca099c12983d30a9a1c9452883dd05ca099c36f4a51923e240c1668a50883b25941e98aa5083a28e44a9441d87a61e7453f83d3150a2a1c1668a3907a6262420e833713060d5420f8a8300ca2a240d34a9f823e1502543ca39123d2a1651c898694ff0f4c28d854d09460f74235891f119e0cdc1a7839501ce293c4814965871a2592172c2cd0bae0b94188890092cb0f4c54280c692c30e2c0f1435786f60d5a189c3d30a9a25844a28a8704a6099c132891111ce0b34172831312ca0f744b3838f14fe3a5454f8850950f0f4c5438a3912cd0f7625183dc950f0f4c5434aa7883e0a0a52aca5508792a9625483d305e52a8e533843895430f4c51cc33714712a7e20f8a829537099c1794a35895228d254cc10108792a5e20f843c94730e5c1a7496f82a206aa47cc337147123ae47c847b090223aa47cc96f08fe23e2549c52310c12a462548438951f02141bc4a8d82060edc4264a8b8992139a541c54d150506a608181a894730e5c51c4a898322219a543c337069e0d541bd8a8580ca26d23cec37b0f392a0e0cf88c4835306a453d842e9503094c44c49b5936a14e253fc5390a42257253ec52d0a2d29ee129806506a929e6112820689f7106c27d879694ef097412d88d494e7153474d4a718a4214e2537c25706fa1672503c119140d29b60818e9294d701ac10a4a5d84ba0d1227bc3cd14b90c3e1878208891713dc2454a6983160912236c56b08d9299e289820a94c727c42a04a618a523b8252bc41f0a5e295a236c18b08d9297e2b18a5a89f306ac0d384f909e60d14214853694bb0c942054a5b8a5607c42a045258a4a28a2509c103076d0b9e12e8a1305ce053c4e24a59864e138a503c52f140d05660ba815891db11c44764a57823211a2510c1871441295608081a494a7311c63080b1175d285650a834494a30c441724a4f86220fc2526c18702b5207e76781a70322207a525ce9f0fa9292607183f0948f038c3aa4a45820210c2521c47b08fa23ea520c5230a6d28fe0358f40947704642334a398a520dba51bc5110a0a0dba51ac2630f7128ce23d853a946326d429b4a2f883e2462516c41908de10aa515c1851441289e08d81349233)) (q (ReplayFast.packedGroup 6 0x91c04a834d006a033400b861b029e00ec0aa808d011e2d120aacadd045202646678233004e334c2c280cf0b61033601a8095069a091c3b8822907ca10d41d880df0ada092c023c5c5012900ee06f804d0ee202541a6803513ca15b41e584150692091c11483e50a3a0a140aa803b1d9610d402380cd01d23bb42d9817d08a20b3c04d404787ca0a14765804701be2794576838f15c205f404d815101461cca023c0df13ca02640468ccf008e05f404d4435886a02640468cc8886b10dc56f417d83663b540be851682ab0a1406f89e5086900ee0aa82850ada037c20a822907ca12dc174803b0763011c04dc3b101322ed2023c04d059e026c2c780470b6316dc07444b781be27942b0415582aa023421bc08f16a10ec6593808f15b10db61668bb282ab332456f8297198900ee21b826c806b0f2c04a834d048e1dc428e856d01be103c20a83e50762026401a81c5119206fa01ac08506da013406f8229018a01cc0f385d900122bf45ab8b5904960ba40aa80cb0c4e03a430d803500750ec606f856d082a103c042836d009a08a41f285a70762004c062807303ce38941258e2d0076348406580e8807716d42d98f4308a200ec16d859b050a09e21d8c22907ca2dfc5c48023049e0bf458480cb076203a424185b50b623d0c2e9827f088612dc2648b94876308a41f280cb09b203a42d885d3168a0ec40b48b6b153a2cca3d8cb81075e2dea21ac56105d2166a123c0df0ada2e1c21a82468b37137c1964435812a0d345c384350b360ba43b8856d01be02c43d888c9010a092c00481550dbe00dc32c47b18f62023c0f98ca0970f2e1c04a459b879615b405887710a3a166c2b04b87815a01ca555c7b10132023c56b47b196120234653443581be15b41e58393082905f621a810e81f303e40a5817c8ee30f2c2b680df0eaf3a8401482bd082910e625584388c1b14ac30645cf8ee2039c3ab45bd8b7a22e4071875e8b7b039c07087788b1314a4555442183ea042c0da83018a12144c2a0855708750b5e23d8b8682cf01c477341458f660e043df4143871a0e1c3d841418216002201fc18b0ad62a1c2728421087500f60f38ee68013079c3a24007849e0bf401180d31f1e3c6424486f708a20b4c0a080a1007d0016243816706020b7c004814d000e001416a81431eb617e2004c2df029a121c0b3805d0602002401e85890b7a173c0a280a105ad007600e8f8284f30bf41278278847708ec2b04bb5811a32e2553c10f026529ee1468e66944308dc09b49d98112021c58f44938a2614140f043f784ca1ee2177c49b09250bae1e882ea84ab12a412a407f878a0fda00fc01f00fd0bb6177855f05d925be4b7823093af04244d549a3866a01a41a1423f883e08fa27fc51b094613fc756810b14f610ec0f485110a16144c28283050372268c553880c89ff018c32e806307aa128c54d84fe937726e44dd44ff80c613fc03b88a692cb04bc2ef45a983fa16a227fc3d5094615ac27f843904ce1e4a031c4a31442018a457c0eb042d09ee095811d137d018e251851b00c60f4c13d8029060a0314235c9d9038909ee251827b08d61072210c4210991210e1c6838f0d8109ee251806307a609ec28d8305018a0dfe78a81be84f7062c20e4063894622bc13589e104f60dfc251827b00c615643c9437f8ad23bc213dc4a304d610e42828513088209ec0c5811d0252286c251826b088210e428581010a360c141bf87e112ca3a4c4eb446b8ad6018a219c52f08d10dfe21983b706fd09ee251851b176a09ec1e9846a84f7128c28d8bb50352108413d437f86fe210a5ddc4c909c52a0e54188ce9773364c606814f1bb126464c78b1113222b222d0c97b0b412ed62a6830497672f8c6c6814d1b0508166e482051af92d766eb8df9029a302a06dc0db1b962fcc0a88d7e9673083c3ea4aa38b260ef2249c4bd092525964b289430b3a254a546c19d036d25964b2891e87d70fac576809319610fae043808916390dfe1f5838906fd2a0e450820f10cd22be21084a3092d20ce0cd88ae86ff20b4417837f1065018e19584ec802b00540314a7b8876144c0da4365862614e21adc36506b6145a525cdf31cb607f469b4a1b84460772473c07103750c161e7830486fb0df44738a8292cb240c12b894290872594421437d9206250c1be896691cf0e0c1bf88e6923b2404188891c92ff0f5402c40c38ab2030a453c0f30181221e18888a68fd3221c29b47e38fd20c443f148a784ae0df4732486582120572430c4a1092d20f61e788a6902f09c416244fb89f60c3a406c08506e9200629188648fff11c423d880c8ff3098419083cf05d91f4617484148f7b00a409b47b788e625fa3d4c1f3042d1e5e140839905891e561cc8ba08837097420d479380ee031a2e4c39905f513ee40e81a8891b149c1d2c565074a3b6220dc25b11b1091e0f9824686a311bc259848c83ff0f4c1a841a9835207fc3808817071a07fc105819f102e06a4172ce9510b506a63c9820b033a06a43ff87bd033e2a320d4c7930416145417283d303520dec1a7825308362ecc326441b84161e4c0ce86688353172427d82e507a6106c3c9820b031e14540d487a88b93082c0ce879309f6067c5ae44fb95461e4c105819d1002145417283d30f7e063c53d42e58f2a172440b87930416067c17287d10f62) (ReplayFast.packedGroup 6 0x110c13f85ed1e0e02140de81d7022e2bdc1d78b34803f110c02c8ad715de2ba41d78303049e00ac0b6816115e62b7c00f8272805b0d34137401f95de2ba456b83af155e0b6c16f82e115d62b9426e801f04da052437e402b95d2093c56b80d706060ebc557844300b62bac01582d905a60b6c170801f10e62b92015c303139617d200fc52715d22abc16d82e115ca09b4138848d02de0cba005c44300b2008c3958429010a017c016809f003e2b5c5578add15de2ba41d7816b0606093c02d8aeb00161d3c16c82d315e6120c16d82e10ff62b9415c826c801705ac1d781fd0bf217dc2448f5b1e563e3c05580a90056002c507405b804601441bb402d8852021402f81bf014a185406c805b156e2d0407485930ab20f1c2bb832b04e200b45a140e996822adc2938565091a3b6413783f501d22cf202dc0a50c2a149c221816b03fa2ac4582805b0aca123476c826f07ea2c04074c2ed135a161a02dcb05049e0bf405280230b2615641e383c90aee0cac077827f160e2bd42f7805a81b3029430a81bf01b2164c2ac83c70aee08241958271135a1a4206cc6150a4e159424683c31db209bc1df83f50a2a26b41038690814b028c1f1401f885217cc042805f0886007c5608b0b168e07f40b580d90bce1bdc79084e1014a2ca405680b30b8a2b4a06ccb8b049e0bf413f401f81b2149c2218303003e2c145a081fd02d603a413f827d049a0a145b988f904dd03a65a08abd0606008c2f38f430dee3d24270804f164a04a45a7401f888617942f38f2101d2007c55881fd00c202aa074c5e50bd6171c18180d915f20ebc1ef401f888617947a1830301b2008c0b5801f1e92013c0288afb160e048c128846680bf110c55c8b6715fe2cec02f8ae3003e2db202fcb671572149c02f8565091a03a476c826f07ea26b45b182ed0b0f0b8435d405f96ce2ae40df859307c615641e386150aee0cac1388b69005b26b416f86ba803f034c030824f05fa0ebc02f85e50b0e179c79080450156029c169813d027e00b4019801e8be7149c0df85410b7f155c2ac85650ac60aec2c98919010a03f22d1c13902ba0632214c52703e20ef2089c20900220614089855702b50ef608c84690a26077202ac1ed041201521dac6550e4204ec3504149811e0ef207dc6ed0e261b74138825d059a2dca047c3c30c2a0f1c19782710585016602c808f16ae05242af827501f61c8a0a4c149077e1bf45818b3f100e14b421486a3076a11560fe8b648853082c289819d08d2047c0918b2302ae00e20a4c5070a22145423481cb16062cfc5b282070291072e0e5831a876b1a8c11180a1103a18da0a4c1fd0d4503ee59f8b7b090e2e1438988070576197422a86dd10e61b2c12c8b70811f2c0c59f8b7b0b46149c04785410aae15642b2856304ea0aec2c98b850f620ef42f9408f8a4e28140fa81f1011e110c5818b3f165e11a407d871f0a2616fc37b83b51646043c0a4820b141e270a1dacb3f01f62c0c55d814f13aa283c0fd89c2811f07c40428ae703ea2cfc091811f169a055c591814b0c9e10a45b880a3011e03cc58b40598e3a21d41da80590d0e07dc0fa81f1010a2b9c0478b1701e6197422a826c811f021c0478acd1de62dfa343c3b50d0e07dc0f88085023624943404687876a11bc0fb81f1010a046c343892595ce2cbc0e1822516c9016655d8b7b16e20b84492892b08522c8c0fa8129021e022c02c492b925624bc361839d058924be23984770e2124ae55d8b7b16e20b8449282ed1606129419182f3078e0f5449582a108e626ec31781f7016205ec58b492b96062aec36186bf0c4a10a405080b316461a445668ed50415249636a847308de1aec53386da90eb1c4c239846f0d961c9c22a880690e71b7413882cd0c2a1bf222ac3270cba0b1c22a82c2900f1c4c2d188070b260f8c1e386150dba09c4376825d16e1201e58187b10dfa0cec1e043b596062cfc5bd85a3076a15042ab85590aca158c15d8593077a2e1424a87b10be50ed61da852b0992046c402cb85088e2cba3ffc5290a891fee26285ad09911e1600d8b3f16f62e142438723145e1c5a3bdc7110b5a1c4a27ec55d09fa164a3b8c7ff100a11d44034769875e1fea3a2c3130a6d1d061c689248e671da403587408ba701942ae851d0a3e031c3d045b7926224fc23789368b6b11d423d892a8b6724bc23889348b631e14237878a880f07ac203422d83e629a20acc20f02b208b22cac51d0b29163e081887c82bf12ac0af4585821212ac21d44b787a2099c1a740059b6e36e46d3800517d11156138839f04d905a60b6816902c236aa228c47b0ef50f1628e854b078a158221bc07304ed10d625589d685df108c17743b187a60d521d0c1e90e890d26707844b1b590b3e09d8873059a21d2123c14f05c2191a013c04b004d016e067805b1f1d05f60f681190261055612c842a81d315941d08ed88197026c6e08e6d08aa3a0204dc09b1b6a11146e1409b8896111c737404d809a02cc0578bd2809b2f1405a8cf2807700ec5d240479756310c0588c5a807731540588c3c80731c4c32b81030ce5005e06f83cb018a1dc404a834d006a0334123822907ca00ec0a480170b8a026a00bc04d002e00e42c785b701d2032c555403b8ee202541a68035019a00ec023809a819b264c04c808d199d00ee1f2804d0ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x76076822500e6021400e80890126327200ec023173230fc61c8c3d185e012c009816b019e0a6417e801c80c3007c4cb80250a56296c0f88a5f007201841de85570576168c24a87290e3a11bc33a86a50e4a1c540c981090c121962030c0390981007e00f8053018201dc30a80a511f1014e4cb817e80570a644f1401f932e03b400f87a100560214027c3970c1900ae1cb8025012e0faa00fc073003e18e4023809101321d3462781f10109007e039801f0076154c0158299009e0e74353404f81c22e6c627804b002607c404184430896046c624401f80e61874015801f0c420c34268861e805702e40fb8085131d007e0fd802b010a087c00f402b83e200e463681fd18f5007e01181fd003d008e625808d1849007e628808d1851003e07080671899002e2938ee300a5001e254807c800b00ac00f800700161cac05c852b14b63bd40f88a5f0aae15642b285450b260c3438e801b0b1a01f432c832f04460014261809f00c2008c2228173167e378c6e68bf51bc204842668051001e3602011cdd31a322fec6f28def1be2059406a804f00460bf414884d305be0c7204fc01b0cb2026e352813b0e4901f62e8826305e500ce34b813b0df1008609d8697059a1a4a002c4c3026e01f4197871d013600cc0b48005013e0084011844b05fa343c5f68dc71b8a013c0a680d7089d00866dc8d2d182a39e473a8021009e053406b82ff089d0016019809b088e11140028d0a806700cc22384451b41018659d812101b500ce0198de48057007c003800b003600ac05c84d903160614391871b0d46130c3938657027612cc5a48de5024a00ce2258da48057002c003872b14b6297c2ab88650319007e0038a570015001e005800702da1caa003c0d3006603ec005800700c2006c264802b003e1e12019c00b01a6001c019818d094601840748117040e158c284851314c503a611280338016001c0698061002200cc10540d3814e002a030c061014f12ac4324061825604bc030818d094610ec289850514f23b8c10f811b0d121adc351871b041e0d22030c01104160c043954007800e089418d850910361caa01dc9a5007500ce015850910361c6a003c00b00360524074816f0c321a2439186b7041202143518161041e2bfc59d8ab916ce2d2c571813d027604fc02782fd049e034c03080070f3e3c5c1668f2b0066029a08bc6b70d121c6c08d811702c2083c2258b2c82df002c074816d0e3a00ae005801b0992046c015880482db006c51784c50946158c089401f8016006c00f802b0e2d058659f8455160500ae225802a8227107c2938469153e26aa074c0e902c205bc0b6801b0aae158c0ad868b0e521964392820f02f2044a0b7c2090d4905b62bb802882c31ae40a4c2090b1a0042074c01b0e461a2405486b70b1a195c074811b02422a1c393820902f21a8c10781138276372a074c0a90d1203a438d841f13d502a602a8112813f36ac2258e028017002c054809e81d31adc074820f022f082435140e9869204b407440fd8c16043a04fc09f0e5503ee008821e81d3055c06d865681b31424501409f813e299c01440cb8c9618ec324868d0c9902ae29483a51db21564551409f8a52023c04f8541010a282c2b285590b26155c15d849501fa2a1204fc0ab103604bc09681f5024e055c014805302c60e941d182bf057a03cc03b80c10f42027c34184d10cd9027e17680cb013e140c6338c731752091c64740ab94163b6404285590aca164c1b840a98e56297c2958059011f023c38e409f8daa11bc36d408f8e5211bc38a407d85e20afc2e840598232014a01cc30d044500be2538a4c8017002c38e802f0e2a11bc3958a5f0e5100be0058059007200ae08d8b2b15ee00ac264863d0a260c6c5968207090900ae08d8b3105fa2ad457b8b2b004600ac59b84450e2e125424c84a1093e144c32886d7063601f401b802f0f962cb203ecaf700c2021456d405f872e09ba00fc0850236120c264801f005600e6225871c80572cac2438b36803f046c5b38ae91662026c0e186828017002c00f85090a5e0c6a00fc02b00be007c03e80fd0056017c00f807d134211a404f800a8057002c01580a9078100ae00580ab005618542a580590b2613f42af855907720f1c29682750072023c19782bb135a119c23186cb0a26072c2a040398072144c18d820b044602e42bf87130dda1b7439186a30cae097409d8b3c807311a428b81d3044a089c2bf83b3140a00e4068c7130dda1b744e2872281570f0c1df80a98a0e144428a8469013f046418d402b8c2a2e74138401f8886016400f802b00be18541d48ae9049e0bf4557833b04fe03442f38271008a271c572405f805601641f180a50a5a00d402f839907ea09bc4d686ca80bf1c4c054809e806b0cdc1c983748057002c02c852d06ce0d7c01583e3014a0f9438986fd00be02a404f833d069e09dc13688c909d60a1475280ab157e2c7401a844c81570e443018f1d04f22d62054c65d0e4e11f43658321058d027e376871300b209c436e82c504ba1b2c14a8b7680bf157c1e683cb04ea03ec391402b8c2a173402180d10ab209c476c82c50dda1c2436e86cb0656221a00fc00b003e2be45a08add168e0ebc02f401f803e002c31f800b00b200ac02fc0850a5e07340eb84670866058c28883c11dc61bf2015c24f05fa) (q (ReplayFast.packedGroup 6 0x3bc079802f01be004403180f90e0e11ec24084750e021b0438180fd8502295a07cc38d136a019403580c707a61bba031c6690ce2198c1c68b0e803b00bc00e80f301de15ac07c80fd00c619d207ec57f041606a428980fe81f30f5407c879280c7018c0ba801d01e615fc00880e901be00140f680fd0d32193440981010296081207ec6df0dfe0e343468a4f0cb21bbc366839516b903e628e84a505d61584014846a80c70074079857f002203a40c581ed07c637246fb8d1b1bf62ff41d7864b0d2e053c409405d8462197a00ec02f003a01741bf865d01da018c065810502ea0f3c07480df0f26031c28e8065060a126c07c820902ca03f40b5863a81fb08c435686af0c861a3c35981030f0103e600e844c80bb018c01780fd003a018c01780050a66055c02e806501f207e4186816b0c763b3c320416b8cea069c0c981ab02061a6a0b2c6631d9e1a4a07cc65d00c6007402e8065005e03a406f813900520c9c1d584e7093612c407c81570d5a1abc35486b30c86197c081836c81f303e4335866f0cce2a6433140f982ae03e4329864b0c8e2a6432740f9840a03e40a5814f17f903e64b78bde80bb15c400ec063005e08a42bf80eb021e01cc0c5801d03f6082c1048515046a04e4014832700ba1e841cf89b080bb32046328c7518da017407c401d8316018c017857f021e00440b2849b02fa07b409c801d005105960c5802f00c615fc08783ab005207b409c4063805e018c07580730316128c00d85690cba0eac27284c902c327dc4f04063894603b400d85690cba00bc07480df000a14cc031832707562eec0ba89e104a6099411881498d5a1aac08bc3870b3900be28f83b3022e03cc0768161005e128c11181bf060900be074811701da03cc1e780c700e2058432e8065029200140b2847102d61b8436786e705de1ba401787530c9105ae08b80f301da0f3c063806502d600120b6c33514b905ae1c3821482c303a408b80f301da0f3c063806500e200140b0816508f61bec7a086ea82cb1bcc7a086e482c303a408b80ed01e60f3c063807100ca00140b086ad1e821aaa0b0c11701e603b41e780c700ca01c408680df000a058437589f50c9105860b089f50e51058633b8f3c82930ecc00286951e821a5a091c0050d3611ec350411780fa066c03e8009027e040401e812301de01c408b81490936129438a86ef0e4a271436f414980fa00f409180ef00e204fc03280e9000a059423d86fb0e0e167c375411780fa00f409180ef00e2002409f811700ca079c28f80e9000a05240b085d9047615ac2fe811902ca05a6238847b0e31059637987010b3e1b920b0c54f037e16840208029024226cc0c182b709d9052613d87a2827f050403e412380fa00f408b800900ca079c1d980eb00ea048c0a48141020204fa0a4c237023a17f209fc0eb01d2037c09f81490f7a046438a800508fe11c43624149894a126c2a8832709ce231450484b1082e094c21786f30e1e1f3c36a413f800a04fc23d86f30d363ba4317413f8d421bec7748634824b0014394847b0e29048e2b685d9037e08dc2d08029024201041d58182822f02fc07783cb00e903a63f0804301dd02a611380a880ab08d402a40db81c618da06ac61500ea034e1e480c4819f1c24079833901820f4c032859f0dd90016002872a8197061c08740ab84ca282204fc26305d9023e00783c10abe144424b400f8a962a8a002c005001e0a0c533839d0aee156404f8337069e0994047409f800a003c141839d0aee159c2a780ab013e034c2ab8a67098e12542c480d5061e032c0ad812902b9032e03a87a1019e03c4065809b006618a4316868d0c390356002800f15520a0a069c5670149003e04f8527140a003c0528541013e003c50280f3018202942f18397131902962ac8338801f28140028527013e003c30a8397066e3b6452a8559086e0354042400f940a001400781f10c1a046401c836303b5003e0528029140a00142938519013e282c069800f0ac616b42a0835903ea089406d832b094a139422c85170412068206dc3d909da139c253845f154d003e0428075005203c42938331001e0ecc21081f50a8204e42ab810704ea196404d86290c4a18d43198a1d0c5d003e03a80290f42036c007898b18b1003e15586a70cc21b2431284d3001d036e5618ac5155a2b1c56880b109a618d2069ca05044a027c50280750a4e029401480db0f42001407485ad06b20d741e0830f01e2034c06740e9813e281403a8527014a00a406d87a1019e03c4002818d041203a409480fb0bc60d641ae83c101a503ee2ab815c81d3033c07885270a8217042ac835d0b9a034e2de80d281b707d42a085570ac6168c06bc10703190356293819b03d600e40ef83630b81034e6288c5d185e16a462b40cf81e2181c625862301ce18b204dc09b0c0d02961408004813f028c395409780e60252029c4a104e900761938a8a801707a40cd8170800b0074005800500a61caa030cd3f03fa33da029c42114be023a002c01d00fa002c002802500c2014c35b407d876619e2030c00b003a001401282290e56014e08d81f5026a04dc083818d001b158c0bb400b803a0014006872b03ea149c0058541023216fa025c107087e048c0ab401d800a007439540238576125200fcd45011a332a00ec997003e018400e80530229) (ReplayFast.packedGroup 6 0x26c04f80830c8e194c32580870c81020e07486d10d26020c05080e119d503a601b803301d21a7c07080a1176d00ce01980e1179d03a601b82cd01c22f5a04fc62b0c4218bc31386330ea6186a04dc4a70bc1021e05080e1059a33da02ec13b00b5014617781aa808f0114000801d00060014039866b005e11c4177866c808b000400e800300360114039802e808b0114251801b0002000c08680510c720ecc001805d0c8e194c32082cd014227fc67b80e3008e193202ec3b3000601740418037010e1a7c1668bd71382038c0238698810f000c050813b147a2edc0718047022d020e349813b0db101761d9805b0d2602844f98ceb01c6011c369405b806e2fdc5de82cd01421a7a028c3b30c561b44325803700662f3c4db80e30de2011e2b483cb0bb1011600d8001003a000c03a802f07660434022862b0c9600cc3034045800600740008075005e0ecc02286210c4e18cc30d82cd027631c469f8087198237540f48084808b0ecc0018607016a008437486d90d3e194c034803701422e62010c3b3004205aa017c6670c3a198c33782cd0169000600e8003000a14cc32e84a5000218740398669071a011c017866b01be0e9c191809e805f197400e8669000a11fc33082eb0cca1e8440c4001894a1974002802f05e20bb41e8825300ea03a41318001024605fc002847103860bbc0be83b3094a1974001850d0202057404d8142800300bc176865d094a0bc41e880e904c601d416d84cb00060014022862b0de21b8437980e300d2011c05a847118b22e6c15882bd00a200ec5628001010501161768263050a129417883d100ea094c1d9865d05b6000c265805d008e181c05a82b100760bf412782790bce3d0c02285ff05aa016c371831900d2060a02dc003000a167434a86e51dd6038c52480a1027a11c41ed805b176d03a603a8253000600142998843074e011c315805d8b3a18a2017c0050cba0c8c02e8843061200bc5248624805f001432e832300ba210c18480030a6611e423f802f149218ba017c4a50cba037c03a83a7008e00bc31840478b16011a02ec0050d8211e423f87030e0200be0858a86803b00bc0338005003a01740d180ad00e6000c05a80e91369045e002870500360bbc38084710e0503a630a800502de0e3404a86f101d20b3436940e9800a03a408b84710e0a0bbc38140e980362ebc1e58704816b154c0748cf7016a2f220b7c3d1175d00be02e81a300060014017811500e60e3404a862c805f0074001800502de00bc0608e9314e20404543863082df0074001816f005e03020c9c39f05f500be032802e82df00143178a6d1d26186c080810480bb068c03b816f000603043d0800500ba048c0d38193032213e434a830d0cf5070e1c386e68357001438e84710e29060e62c8c4101622ea20b7c05d000a000c00e81a300ee006c06087a102fa05bc0bfc3870c5105f61c386e882df03a4303801b090e294c0d58101150e132202ec00500060172074c553187d0076001800501d2007402ec1a300ee03043d089b4803b001400e848108ea03a40b7805d136a019c312863104ca1ee42af8a0882df03a4002801d08f6000c4da806500ce030431740e9800a007423a848108f6068c00180e900ee03043d0812300360e1c1c686e70d7a18a437486e3083e28d402185850d9e1b8432480370421048e1c386e481d3001400e847b0346017403980e9071a045e04a870081d30dec5d783cb06a6210a06fc3d1153501760d18003022900760d18003000a007402e838d0e0e018e0e8809480bb000c0178065018205f2017c9b50009007649486ea80070014017801d0006015403180df00ba1b2423c838f0e32107c548825304ce265437540df81d2007403186fb005e000c02a80050e2211fc364822b147e1baa031c02f003a000c02a80e9000a11ec240847500c61b0c06f822b0dc9037e494800480c7017436286bf083e2a441298267022e1af202ec4a9013e098c190898105e50156002867108f6120423a866b0cc228d43364003803a00bc07480df000a018c00186710cce198c23d848108ea19ac330866d0036107c3378585059a18ec02a80eb00e618740b780370f422e9a02ac65f02f20172001c06300aa03b41e784bb003a000c0d3818f0326082c0914003800a007402a80e901be000c0bf81830d521b6c23a86d7083e16144fa86468307006c00282cd0d661c8423a87170462107c0bc85850ca505fe00286ad0df611d437a841f0b0a27d432540038036018c02a80ed079e001400e817f0e42000c23a81a70e2e064408c868482ff001400e817f136a0e1c1c786eb01561b220bfc005003a00bc06f853308ea05fc11886b1083e16140c686431bee373c0fc813b061a1a3a0bfc4cf02cb122c0d3405580c603ac0b28055005e01cc00e80050f4205bc0be848100ce18920bec0670c6905be1e5839f060d0156017806301d601cc074801b00aa30dc6368c7f02de08dc1048c7b03fa05ce34b8693059a1a7a0b7cb9f18fe31b400d8c750b1a0534329864b02d70b343234165805e018c0758073003a03a40b286fb0db618d40338055186e31fc5cf83af05be320c7528c8082cb018c07580e901be001423d862f0de6019c0d38ee9031e082c34d4063803a0494079806301f312ac5154063803a03bc03181a900360492031c01d000a))) (q (q (ReplayFast.packedGroup 6 0x9ec45980e10ee5099e1088266813f0a4404f40338a3a00ca01fc4a3007d009e017841c8027004c0134295872a0d4a147c49d0c210a260008f1512f62992092c51f1065034e0698125052e0a3c1448b7481a7034c14a82a305362df214ace5f05522dc2069c0d31cc109fe4ce8e2284fb15a427b427b81c6039c3ac4273894e1652133c1a9095a29ca131c51b07dd09461e98a08849f149c4d5811f129d09361e78ed6848f11f426b423f850214b419b836e846b12b447942318a362662114c47308320552113c26b13c1072e28e81ca81a7034c738405580aa2eea112c95101421e3210fc983131212cc4c3401f803e2d4a0a9c03702a508562b685d8842703847744211893e29ca103c25b068d07f623e847b120507ee59088db04b224120f5c4c703a613220a6c14d0409079e10788a283a715a40d5413f827e25340e9847f08f225a20e9c94d12ea109c4a687b6839b12942b48e96839715a420941ab8a920f820d1ce151bb207f46914183820e0e820bfc19b0012079c751824482fb05f4034806b0e7d05f63b380670fe505be1c38740828b05146018be502962fe20b5c5570489034e092829f16fd033606680d282d315ac2ec4151893e12b40d44149895a084a0a2c1451ba2053c6c7414582a205346c2414389ba063209fc57d0b0223a447f413d88b6118428b413580022eb2097ceb106f104960928b7705263992092c287051a2e3a08bc0751dcd04361c3838d124503a64618897041e217a06bc85b117e083c44840d586c20d6428b40d39a9a2c440488cac8183050c0a240bb8a620dca05bc0b70e6201ac39640b780ce01a43c840b58a06323a056c0ad192a0b845d440ad85c60b745d3408791ea25aa030c0cb02b9017e00783e280b72114441820f11590156366849b0ac613b402f806100b6158c02f8055010e26b404f8e67051a2e4204fc29313d1021e2b1849b09da017c02a812f010e38d41438e1e810f0a2c1488e1c80c32594759405f86ba0dac76c4055800201542ef8b8313c6016e00d805e80ab000424d856309da04bc713404781ca3ba2019c33714f900be0388bb0804304d406b8136803b046409b4017801201f2002c10f0196182a001c1870b1900060028003003a000405b801b002e008401786670ce219bc06a8475018219b430e841f0c0e161409d863a805f005c05b80010006001401780d5010e1bec24084750d7e1bd44d58a970596099403a402f816e043401081fb002e006c0008003000a0304023806108ea016c085823f0abe12a40dc8515077e18ac32586ad0da200dc0194021802e000c04f83b30d2e035406980470c4204f4347401780060ea400b81d1005d005e00b80b700360004001800507661a8434f848108ea1a4434e810b146a26ac54b869305960994166862100ea02d200bc3a9016e006c0008003000a07ec00b80c1005e0434023802100c2063406f848108ea016c0858a9704ca1aec32288210c4900be00180c1016e006c000801d00aa00ba010c003002e030405b801b021a011c08583a1004218cc30d862313be187a010c017008e07ec05b8003021a0014000801b00c2042c23a805b047e0e8410f841f12c2094c25483a90c0e02d42c881490042083c342405b818218c438b886d0ca1005e000801d00060014032801700b619c431a80c500e20f3c37588190e0d016e00b80b7003a000c002848108ea016c03a80770596021c4d584410dce0e1c1ee4087821602da02dc05b0c3a19b433082cb07ed016e03886250c62042c022c265152d005e03281fb016e006c0008005015a02840398075021a037c02d84751dd202ec06f83a90036021c0718017027e011200bc10d0ca21934321841f002e258202dc655076a016c36d40df8952037a05bc00102490166297828100b1021e07080b680c3030431a83b50c0d0146028871108ea1c32028c1690009000600180050002030406a806100a21be400d82ef0de611c437a40518002000c07480c5079e018408b80c100e20194028801b010d0146000800301d203141e78061022e0304038806500a2021e2cf86e880c3000400180e9018a0f541e783b3018201c406a8065000a05ac0bf80610f52021c35686a90d560b9c3574087810e05bc09d82cd0ea634fc0738700810f05f4368406182d6000400180e9018a0f54002808700c2026c32340618182019406a8071018a0f3c0b780c101aa0ecc03880c507aa05fc16680c5079e030403881830dc6039c030822e830701947a040878136021a0bfc6950d2e1a4c34d838714d505ae000800301d203141e780c100e20ecc06a806502d61a5434b859f0d3105ae000800301d2031408683cf018201c406a806502d6192c326859f0c9105ae000800301d203141ea83cf018201c406a8065000a05bc0b5817d8d9e167c369416f8dc22064378416b8276000c166800101d20304165848f082e10ec0d98dd481d3000c08a80018002027e00e86748003000c00080d50766011c04f808301d104f600183b301aa011c07486150d2a01a407081e9189d03a635280d5043e18142c8409f800a000c00080d50c2a18a41c380831d2a187a041c1e91dcd011e01e807c808b1acc35686a900ba1a3a000c0030002011402380510106026c1d980870f521acc35686a90d5e1d4c34740878f52190a041c0030002011402380510766) (ReplayFast.packedGroup 6 0x1234151801d0e4621bc389449d805627242ef448b84d212921dec18b0ad607cc077824a856304441be85a6855b166c20a408d8562024c0468c2c854f035401542a184d60a6e14d849d055a0a841538b74851b26ec4dc89db091508d625c8af081631524296842301aa11a2026c329046900ee01d899f051a013409a83bd016230ea11ac269046902d624d84ec815b02b405a8c8c877b314c1468c54854715241de429b893a130c151829b1721130e5bc82a91ccd13061c287b2846b12741d283290469127624e84c1053a0a7c5c944c1971e0a94741431591fe236418a88e48977276457844b999ce0a7c66c44b787660042171ce351c3e0b8c60644b391ae234c50688d08953131c24a44a580561b3224ece691cca0aac5bb4499843e12fc744409f91ee2402015c02b013d11de23b847d12d9122e4dc89d0890f3a2c6fa84871cfd0a1e245828705560a745aa428796be0a7c70f427f84fe0a1c4d38b5a81b7036c4b344978622246a143c99b050e2d52247c2810a5a08b4246c075036d118e10f8462891738d45ad82a51c3906ee03a81ba8913149c42342fb81da0bea242c38f11e11206449853488f300043a243ed820221f2030c4a700c2056a055c44b07da11641c78387071a20c4420884d07960fbc055885d10fe21521f6c45908960e1c422844b071a0e3c22c837b000211e41f683cb0901120e1e580aa87db20bc29b852107da212a240c0ab106911e6225800108b20e3c1c68479076a094c44c885a88f3212441783ef10fe212a23ac0e1079911ae189853488c712fc71d444f81da1722182c51f06090f363ad80e70ee90b2e16580e1148e22c21d2c53303f906a62a681a884230f54108424d8ada09321a0c55102b905360ba814c85971d54073876e8583129c0e5404b9c9a2dbc1468e46803b017400e81830a5a0a04227822d101a1444025846880bb1184366401d803a002c02e83a5003a042c543800b08ea210c225405d803a042c5438340803b000416582c103d2118c0c5801d00520f04236841700ba1b7c38a87ad0ddd01761658463058207a40c5801d005211b41e683790c2a1c9432c86a50dbe18e402e86fe88c711e4160445582320f7617f81dc858301f416043a5800214ec000838f14820e92160c3dd05961154160846b0d99116e12d825910f50b061408399064e0b0432e827087bb0ecc22a82cb0a3e0e4c1f78221037e07341ee445588aa112c1bd83ed071e1b32165c45b08c607a424082cb022e207424142cb8002120c1c982cb0e422a0438844838012040400084830a6a13bc216897689071134421448188f2118e22d8801088d116e231845b033614bc0f4811903ba083423c8009079a0404366838f000214d416b84f30f8a2244100897288f30ecc0cd852f03d2046450d446b80020e3c23544758a5a147c2ba8393066e0254406807d076608840df808501da00a40c680cd035e06cc09e813288d714d42918a93108a226c42d446388b614cc0fe8461871e112a22fc33105d9116e22680010a760dec140852d088a203222cc00114811156000844b08a329042dd444f86f6112a226c4c51475112e000853a87db0a0429683ec888f000429b43f787a60fda11fc395047d05e60bc847508a105e63c184710ef9054e0bc8152868313141a044458a0e14445424091999602445a94441872a0c2a21ec47101d110ce291852110a510a613882c8883705bc238810c88270e344ae440d87d208ba1fbc071172d0fbe2968281072a0fb619b880c845b145440641698f5208b4144816885fb12b417e4225844a227a015c02b135a2dc414e8b7c877315a41dc43eb870e0e3449343bf887a110428883be87cf0f9c0df43e981c2173a1e1c3c30ac10f9e4df85a087c30d8c06c43df87260f7613682ca87b73c2c0df43d987a62e5a1e6c21d03da281a1e0c11915410efe2af834e877b108c01943b9894a2a521dac393059504461e98110875f1b2c0fec83503fa29021d4c1f3020e0614014813886d70f341b543a5870e20b20fec8f103fa24020f3c3a5104a0e940f38868874b21e41078834835309cc28e83d303510e8e1bd825300ca0c2a1abc25300ca0d5a1cdc8ef071a238a1bfc02902650b86170837f05be0b74602437f9c360b8c60342e1981238ac1708e1c86f301c404142678a02099a1b9c06714610dae25685d8846b23fc46c836b06e62392108c235042213ea1bbc51f03550dd6277853483b309740ec85b886e70c547324371870e14ea1b6c1d90a6d0dae46e841b11dd0d9e2b48a5886c315ac1ec435f894a0bf21acc56d097106a60d581a886a712940b44349851a358a19dc10b13f10cd60358a14864701c41d88515036d0c761e5840a851f099414741938796064a04fc09f172229ec739431b843e397204fc8fd013e2e0a18cce5d1caa121c6ee40b3863202cc0588c58863304d40578bd8860f227423e8876860723ac4b88a4313090c066b983ed1d09052e0a58bde85ff0ecc11142b7856e1d4217ec51d09d10bce1798d6f07ce0e6a179c3e907350bae4c1898908de25e2173c9430702259a16dc0011c69095625b851104a90b6616c872f0fdd0b661c583810fbd0b562c8863685a71d240368844856f0adc3af42cb866e1032163c73300d2019c3fa42bf96721f5a15ec20f0bb90ade10787488563317c4ec8cb284f7)) (q (ReplayFast.packedGroup 6 0xf241f1855f0576021400082ef01fe0a0c75f839d06f611ac067424589b60bc2121c88d1172083c4284217842e007c00b80a502ed08e625f84910951077e36683230262077a10bc017003e085604283390abe0f2415d83e3019e02ac4ee80fe819f033c37e42019282289449e41f3895605720f5cb6f1cae0a4c7264193827e0c6a0b4c0d700b6064c1034131826205a449841e18942178207dc0ab150603ea0efc0011c8d06ee21186b4835709ac54b41958b6624fa0c9ca830706016a0bfc32d091502e60f380d7017203a20b6c0ab130503ee447885912e2065407d416984ae096c48a413184b2096c48340fb911e08043e140cd9d1a0c5205aca83012303c416a405f91da03a200fc0cd003e01d4546401f803e017c2ed80cd0376042c00f80cd00be03ec0dd801704420e6404280b50156113c541855f012204ac1d540b587320c9c2b4851f0a9202d40e6827102560b2207dc0cd01f6042c00b805f003e0e6424781310732123c1108e1500a3014417540918122384a098c0d71506036643f80e880bf007c2c483b300be03ec00b822102160334098816880bf03ec00f80cd0502017c09080d882d7038c07088b682632a0c02d8387026105a60008e1482630adc541812500b601a424040d981b2123202fc01701ea033403a805e81f706ec066c3b3019a005c00f810b02020fbc00080fa824b035c21e8a8281f7088470a80d708ca03a2066c01f002e06d428a8509019a04c409283cb0c1e03ec0768415055e2032098c1b50a26142428a801f002e04941e5860f01da064c0c6813902620acc3ab811b0aae09d45424125836a03342848515010a185452a40cd872a007e014801701da0214066801f002e03b44f3805e821b39145b582a51cb503be2a4844881a7152c1e140b9883210ac114825b08b620dc10788a480fb2a0c10f8e16803f005c1d982ff0052021407a801f0c0a1a9202fc0851321003600683a6807b03a423980d6801f0f1c007401783e600f400b88af00fa045c01e81f3002e034c0c5832709ce12c41d5855f0ada02d42ed836108da132c28f839f0c2a07ac00e877b0e461bf454c86dc80b3254c02f8942802f00f440e807d03e6045c01e80170172042c08380d30796016400080bf042a12bc130832105d902fe02081be817301f40f98117007a005c069810b00b218f4288860f04a60404000808f88621c5202cc07d00b2034a02fc9a30f1d00f600b810700be00f425b405f8002005c032807d01a602e402f846d03e6085c2b580ef00e202fc28f81ab02d21544047810b02da1094092833302d604341c685cb14ba1b8a0b6c01700ca01f406980b900be11b40f982170ad603bc03880bf0a3e06ac0b48551011e042c2128125066606c40b5c6ed0e26297436e408f821600742e686ed0dfa1c4c0b686dc80bf01f402f821d13a5017e00080d3002e01f402c810b00be109400b816b00fa05fc03880b9011e0b9c1c6870a811f034c02c804100e202e403281de80bf005c069807d02fe016403880b902160404254855f00be07841c682e680bf017c04741df824a0ccc0d883430dd9023e04784a9093e06c437686dd0dfa29ac38941b18a6a148438e40418a9212fc020812b0b2d05ae03e853102fe01c406980b9002e06c4032810b03e6077c0ee811d02420464122816b0a9e08e42638495084a04941998369058a094c1218249068a1bb2124c1c307d628b408642438002292c352423983e6005c03e85310362077408e82450a9e05ac08c81df0216147c1ad84a9084905fe03e81f3022e01f400b80ef01a60cdc0d8810b03e605fc12585570a9e15640928593057608fc24a842482ff07cc29882430216041c069822b072a040411c817f049212bc1e282ad00020cbc1f184c51cfe121c7428601183d0ab6115839507ae08fc00081e1065e0bca124c0d304560e542a482a30952157c0008593065e0784179830083c31c0c3808a0d0e0d05fe0f980011c71036e3e6878f01b6251c48f414184ba24fa069c02902fe2074124817f03e6059c06980b90559034e124817f0282034c20384fe81a707cc0bf8249007a05042b58009020214c40b3826f10361ea425283a7017e0a0c1a983770656034c35d86c30d7a2714363414184920504124817f03e6059c00480b9066204041be83a703c21b2c36482d70d850ab61d382b084930ea425b41e184de0a6a0ebc92d04ae244a0cbc085025d05fe0f9817f0a1e09240da417f80fa14c40f9819b032e05fc0eb81e10232045c141803483af15b412281d70f7905fe03e8531032e15b4156823702fd0ab603e81970ada07cc28f811707260f2c1da82ad0fa21582183c7c308fa1f22171c307111d0ab61c983cb0559065e0f981c5032d09260df85a50b420474124419783e6065c03e82e3077a002c259856b06be0e9c13786cd05060a32259c07d05c6002c259826f08bd12ce1de807d0016066c17183d1118a109424f85d0877b01f429881f3077a12960cd87a9023212ca1dec07d05c607cc0a080090202066c0008331022e0bb41518253003a10c438942e380fa02e403e81f305c61294141424383ba047412142e380fa002c1de81f3094a04fc01e82e300e912ce51081dc85c701f401e833700160ef4194849d001204040f9861509660b8c1f1867e85c70d3417144a580160024080819b0002) (ReplayFast.packedGroup 6 0xbe029800d035e147c0178033024e02c2019c1bb00ea01c4006802103ea005c019819304e2108c12f8797042900ce017800d035e147c058402f837601d400681b3084600840178127006614fc4f5403380e209c45d0402f80e210a40178193102d00be00b813302862522010c029006600841e780c7004200340fa8071075e09bc0108071005e005c1d98221007a0a0c0254021802e00bc00681f500760ecc010403b8052013401d8033012a09ba01dc00d03ea0ebc026802f0066005c01583b304420a0c146804b080a00ec15b404d805200bc08d800d036604cc00b81e1031900be0148033009a15cc017804d00e209ba017c069009a00cc1e780c7009a00cc037802f0cb60cb2037c00d035e07d41d784230a92147c074404d809a01a600681f5013d0136019804d001a03fc04a404d82fe00340fa8017076603bc0268269010a0ba42f083af04a601a40374085809a09a425a803280df03ec0b8404d81de01bc00b83b3044200340fa817f075e01a42cc80330096013408683630112100c2028091010a04c4152830305c60dac0468aca8113012c086836303ce0004044408d860e04ec04640ef884606040b4806f002e0ecc110800d03ea05fc1d780690066014c1d783090a3e065c0868403080a0ff407781310121065e2608385126224fc12388aa82d3108c0378017001a07d40bf83b300a60ebc034822102d2060635a826882d3012c0f3829b06c6022407dc169060d022611a808916dd01be28f8017001a07d4019817f076606bc07d826f0302065c1bd83fd00dd065e1d7822100d2043402683ae830300340fa817f075e09bc032829b06f625e4103894281f70ebc110806904de108c07d804d021905a60b48975043622f20b4c47d02d105fe019817f012a09bc00b800d03ea07f428f83b300d206040d68017044200340fa80690156065c029818c832f012c05581330327051c4a441818442012c05584230a9203541c7810c82ff02ac03ac00d035e0a8c03a40fb8a9203a41fe840301de0cb2074c2a7053502466438b6301263542037c0ab0b9a0162026c385128500ce014800d03ea00cc28f801700de00bc09f856f06fa0e9c026809107aa03ba037c00d03ea00cc09f801701f60ecc11086cd004205fc0c0837b01d20ca40378365150501be0f5836300dd03a611080f5027e27bc12980e919162dbc0498d5a83031b3413b83d106520a0c2ef417f8ade147c0bf81b5069a0ca4015c283005505fe28f817f032e03d409f856f0a3e0f440da84bf043e02446ba879d05962a0413d417f8ade06dc05540fb802e00340fa83b302fd02460558498806700a40c9802f0065023665f80891675021604684bb15a901be5b78c8b0112335a019c017001a07d40c983b3039a077c11080ab15060ca401981af012100ce00b8221001a07d40558a830b320cdc3668033082e01bc0dc8101020e03ec042842c80df08840558a830b32147c24e818100dd077e15181af04da0cdc1aa81d78abe09d20e6c193001a07d400b856f0a3e06d404f41b7836a065e1368196836b0f44077419786520a6c1d74193801a07d400b856f0a3e0df41d3804d07660884366817f07aa03bc05589791506262423e807c82ff0df41d386cd044201a4137810c82e325e444c8986802b2c4c6ab8d39002a354a0b4c78b0eca232a07fc1af0545012e0b4804a816b088428980ff015602d20b4c16916c60a6471f4169854a0a2c5b2403d807a016c06b825b01d104be44a8ddc81d303a404080d682430e7c17d40c581561f3405589871142233c4ef8866804312fc0558221004101a615b805b00d205a2042c47f08fa262203ec3a706fa396a010ca830325007e11c8494801b0ecc00680210cba003401080c5064e007c1e7807d021615d401880170a3e074c055808504e21e52062c00d0042197400b800d006201f408586cd003e0f3c28f802103a602ac5418575044209a40988e0c810b1324037407d803e00341e780210ad206d428782630a123b8c00b851f03a602ac54181cd0a2a088403e8399010a01bc11e84c880fb06d42848ee311ce02ac13481de80430ecc00680310042031425f80170156088403e40c5801a00c400b801f018a06dc03881b50216088401080011c2a2a0c1898a83024a016c1c38534818b0084289863c817300a451340218766003400f857500620f3c00b8021087e06d40b880c5031a048414087bd028e02e2090c52d032e144422284690cb60484138879702fd02e64a4809f81561caa010c01f001a14b40188017013e0a040148021028e2524055806e813f14541e78085025e0312006c3b3001901be00082210e462a0c18c400d802e085c00f83390abe1254055800d0b121caa006c01f002e085c19c855f092a02ac2f083d507921564013800104d601bc210800d0912150405c8507013d01be37e86dd0e122514376400d801a01ba04fc22103ae2e8c04f41d783ae07ec23b897683f70ca423e8473122e07ec4ad83111c85075e7238e5d0632075c53b820083cf3224565829f190d027e1108329013e079c72c8e491bbe237c4788a7705ba0b3c3d341e783ce088404f88df11e23c14724825d11a9085e00b801f042e09261ea8338842f007c10b8017044202140a383390abe15641e485e1049202ac26484890e461bf436e86570d461dac34442498672)))) (q (q (ReplayFast.packedGroup 6 0x93203ac44b108601d4225837b001601f61e5843680eb0074225406f8a3610ec285856080b301b4518405394820b4c518404d942214da01dc265073e0efa010c56901a500761c7838711bd005e3d6838706e900561f783de801f000429d8a0102dd003625183aa8017003c0f4819b0016046429681dd002e0bfa005c017001600340fa80310492014c00681f50a523b8c018800b07a2150c11585570ba1003600e872a8017005c010800d002a002c01880a514b5002e01d8021001a00541d0810100160de400e80d080770054010801d002e00ec0068531067202941e48541019d00ee00a8021003a147c2ba83cf0062074c006800b01060e84032810100e900561d98021001a045c30a80530042003400e8017002a0e543068058806709941df40158042005421085430ab22c6a00ac0330042003400b8183003a3b9c032800b002a01bc06d4015897e087c09f803b07be03d400a8d748067008400680170306066c00e8549067602241ef88c500ca105c136828300020f8c195802911f200cc3658085009901d64bc8075010e283403e408980423b9c006408582aa243c3b18881008e242a02cc0591dcd01f60a0891a80eb10bc27a8419068a24da02fc26d06a9016603280588077232c45e803b1181013602687a480b318dc35186b704261bf2026c75d115201344a3401d803a002c00e810b007b27e4055401d80b200f4177801c807b00f4007819b002e017c21283db118901c6014859680df0f2c22783de80d31094462405f807a01a4080844b024600040374053801e008408b403d80a601a402c849b0a92003c010803d07a20d7c1228494807b017c08e83b9007a045a029c00f0042014c02fc19b002e14c41ee4053876601a402f800f0042059c08e81010002016400b863d082e01c41ef8ee700ca1854421805280e3059c24d800107563b9c30a806500e2014a02fc0690c7a105c080800100be00040d840698742003a02cc00f033601a402c800f0336000403483a100ea109405f88c480eb003c225837b00d20e8408083370002066c2a488c5003e157c1a78253011d01c6216838d0e0101a6007819b0042005c034852f08a901be437842d083225f202dc00100b501a622581c310fe048a02fc42d0245016e50081c280b300742a484231189014e29a85210f0e225c4a58213118500f600b8248804307a4007c071002e00340fa83b3001e042c4fc80ab150608840858001025e195a00ac0e701c21dda007c017001a0ecc00781f51506035c00a80ab05de0362007c015013600f40108015001e15a400b83b3001a07d402983cf06ee0312029c00d03ea1d943c7403d802a003c00b80ab09361524182802107660bbc01e885b10fe217a01ec053007a016443f878680b3290415e84710142010c4a5403d9d2a121401e812280a7225c2928890807b0f2c0904021802e00340fa86b7002a005c45f882b0a4602ac1778a291185003e0108017001a07d41d9800f01562a0c00a803d12be222c42785fb0f7e041c2538158807b008400b800d03ea0ecc00780ab15063b7a010c017001a07d41d9800f01560054463802101361e92010ca83105217ec438400f802a026c00681f5002e0ecc00a803d001e090c541838d00a60164107883b0c2e0d9401086cc80b32a0c1c68e951045014e74a882a801f00340fa800f002e259c76f88ce801f003c00681f5002a01f41bd811106fa16ec0108052807b003c00a849b0a92005c05289a8801f00340fa801707660054007803d1506233c2de822e807b00f41898059024a14da02cc31304420d9402c853708e21034461405981ea0b2c5e8838d0f761dbc01b890c807b00f4010c4bd004100f636682ef007a2a0c03489790452260a01ec3130d9a02140378538801f003c00681f5007a08ac02d82e7001a07d4115805880b701d401e822b00b60d92025c16b009a039c3bb403d802e0ecc110800d03ea017c541807505061b344bc898308e600f4726829700522dba01ec017076600340fa86cd00be25e403a82211506260c2398015050600f402580f51ab2396c026847307d100f600b800d03ea25e41d98a830d9a03d411083a71ab201341f484730079021623f853680fb01d41b2403d802e0ecc00681f50d9a088401e807c80bf00340fa86cd00ea0214044838f08fe00541d980750506005c00681f50442017c72d804b866e012c4fe8253148a0232025c34d0052012a046c0b50371022603782e4810b0df41b2407585de0052038c09b002901be1c7839a80d3243c3b18edb1151016e2dd805388362902026c16b0eb900ce07a82cb11de27b44de829f0691005600a8068805f23ec46c82cd11c1005619d800d03ea00bc0558989002a005c01780ab001a07d410f803304422a0c25f8051009a05b2028c0ab12f101362378e5c8077231c1a887a4805f0ecc00b800d03ea00ec08384a1005e2284467815910cd00ee00681f50766005c0178a830af500be00681f5002a0c4c0174033833a005c53c402f80a214da00ac00d03ea027c017801503ae031a010c4231549005601080150a5a0e54140822d0545005601083b3006606ec1bd80170442108c221800d03ea14b4140839908d2047c093803b04a60ae400a8a831222016a00ac0f50b7a005201dc281065e0b0a019c02f08460084006852d050208b4234811f0371) (q (ReplayFast.packedGroup 6 0x1b600684ff002e000c0448019003601bc00e800b0ad2024404b806d15a9025e58f80af1619022600d806f003a002c00180190112024c6b98087012233f403387688113003427f80190112317c00580030ad201b2044c0170b2e002c2b48099010e098c1e583fd011102463c4876d059a1d8a043c00d09fd01b603d83cb0381007600684ff0946005c0008597001600740e5807a803b01bc0068161001a006c000856900de128c00c8003015614ec1bd8049081e0f2c00e82f91d4e19fa00bc029001b000c193839900d9000e00d84a300060d9c00684c9150e107c08e82d0800701bc05184ff003615a400184a309ca002c26489e1012e09aa001c01b00de028c27f8003010e00640008017001e04a40958d4f16be026471c408780de006c251856907ea0e4c1138bba80df0c942518ec0803315a4251806f080a13b400c83ff025204ac0e2826280df028c00c801b094615a403783f909da000432e8129023a04ac00980ab0dba021c71a4013837a38d45af8e39181a376405082a9002501be037806c802f000432b86370e461b7400b86fc80df128c28d8eaf0512024200cc06f00160062037ca87094610141fc843b14de14442828ea706dd00662518569003201ba048c51b094615a4200809080330ffc1f98018816f218408740458ee2011205ac26b0f71004e229801281671ce4409874a8163158c07b40ad801601ca052c39300f502860008db0813f273c4e68560813700042c74091837e1582047c06701c602f2046c1ed08b901b60058019811e01b42b4840b079e0c7400c8001011301e464d40198112000400c408981220234044809b13c20a0a04dc5690816157c27683cf04fa032c00440198ad20c7420583cf011e01b40488079026a324464c80191925024613e856901120c74135408f8ad2102c2af8089079e09f4046800901220c74150406d811215a420583cf063a198435e806d0c490236046808f0ad2102c2af84ed0252151a048c12b09d9023e3398569063a023420583cf14460664376408d811215a4205855f011a10ec4d58283146d0236051856908160f3c13e8089063a09a431b86dd0ce61bb403c806d015902262b4840b079e157c02483ab031603b2022c0451011021e71882df181902167488536810703d4627407f86ba093a03ec1ef040501de0e381f8803b0ed400e40558946158c02a405b879a038c23a88b480b3000443e4053820617a2026c0b319f202cc2d58c40808f002c03b4045902a11bc4074035819a258c24b88fe8067002c01e841d0023002c0084015870e2942008c001007a005401a851d002212b402380330ff20112023c1890cf900ce01e801507aa00d400884ad006609842e84033807a00544bf8011807a00cc07580350a3a00541ea80110a9a054411d8208808b01c441e4035807a00541ea8792806700f406e8015802a00cc29d8451084e00d41f7887f082500d61c783a4802b005401e856b006600d4022886b04e500562138061002a00ce40e803c802b00cc00a40458a6e148c0238a10807b0004005804d007a014c026403d807a0f4402240478b1e1e6a01ec00107da0026004800f0e2900260058009007a000402d87ec808b14ec1b68357146100f6005800900020db401e87ed146201b4484403d8e721d84518833f0a75002600580590012067c000803d01060db412982590fce14dc29d84f10a420dec408807f047e0a8c3fe83d71d3219ba01ec001007a0004022400980fa000400487d7008e00f2004c0090fb5020e000805a80fb00041b68a3104a601943d0807d0a75011e1b6853b0e86094c1bd807f076a0c2c3fe880300ca011a03ec37b0615016e1b6853b074628c201ec03d06d90166000805914622904033874880b3002c026403f8866111a00bc037059a3072004c0010012112c005838d0ef20dcc401401590061fdc0ec87ec8013005c00a8009001e00fc02d83de807f000402c4017802e0054004803f00b70e7c03e403f802e003c1ef4017802a00040048017030a055c00bc05b0fee005c3f640158002003c3a28015007d016e2c78a310f6a01b439a40598e7a28c43f88387090100fe01f800b008b1e84518403f80160dc43fb403d84ba1fda01dc23302ad00ce2c78032806b15ac0d440338f821ebc0ec87b4801f003c21a803d001e00fc0198045150e04640c6837e806700f4007852f150e107c01f8033152e046423482b3031a04ca019c1ab001f00ec0198035001d00ee2258843006b016c01d81f3007a016402d803f0a620a0c014818d006a04cc0e7813880b7016c225405993f2016429984a309fe0c9c2b48bba80b3020c225805900160004421829500ca28c43f4408380b201d6005809680b3002c00085370a421e1c4088059127100fe0058075007e020c54b89ab04ca157c3c9408380ea00cc07c803f0016020c04282370229021601e81ed007e00042998359028a030429d4083807e00f40f68219001d00fe03a803f0067112c1bd8032807f01d401e80fd001e01d4225837b006601d401e80fd007a021410e89f9089600fc0058001010605d404384d5070e0802043c043010d020e0af8082810b112c1bd8075006602140c28083801600f400081ed0105021e03d817d044a3112041c07b1772020a042c03d0ada3c7a041c0b7190901d6225837b00ea14cc27f8843065a) (ReplayFast.packedGroup 6 0xf4026405584ae1b3201cc0390421014601c82f6809f00e40e9404d88b2209a025c27f0d9901261c586cc808b0014019404384b61b32020c005015500fe002803c80771b8c0358668807315742aa851d0ab6147c00085d30f2601e404f403586f62aca010c0350cd100761ea85d08037006c0874019840a00840a58bfc802f00e42a580170ac6146c2bb801d0031005e00b8563094616b403f80f68073005c00183e28033005c02a80030655005e00b85630946297c00c839d0a5205dc09489f1150e14441418a8e80330eec0948eb2802f158c25184ed14c23b0c5308a5f0946002c2b184ed09ca146c00b8147056a04dc0fb8283083e0f9c06a830f0341005e25185630226006c25185631de1003e05186e2800b003c00a8005076a094c04a8065088e13cc27780010016069c215880a801f005400280010a760dec241800f001604042308016802b1bbc0008370800b000429d837b002a0014007810100720e2400580190cd100e622385210e3a000429d837b002a0014007810101fa002c00bc0190fcd001600a8005000214ec223852100760e2401f80390f8e005c4b6403f8d86005c3d5403b92b2005c3e04039809208fa00ac001002a14ea01ac7dd0fc500be07b8557135500ae00d80aa804308140a6814f1b1100761e38582802f000429d838d0016026c3344013821e04e2008c00507de004c002802b005e005c008871b04a600040404017805e00ac132897900560994002803e802700bc0158265000a0084009801700a1004e0098021058200bc002801d00560e5419e8035002f004c1608016806b0f9414280ab08c6087c25f871b0722180c2ea8f1d0bfe38cc13c8e29055e0acc71e8e3716c211bc02b82f5063d0086005802b04ca018400280350042009c01e4021806a00bc005802b04ca094c002871b007228b443180810042134201cca2d0ce100d6017802b04ca002c1ca8005066e00d440488590322069c032806703fe1dfa01ac0350866255c3098954806b10cc74e402f80160e5422b80a30aee15640368b968057002c02140178942008a009ca0b000b029c017802b002606fc01d800b000a000402040138056005c00980a7005e14c419b851d0b8600d41fb8005089900d628e80170026029c0158531066e170c30a823f00ea0f8a015c02b005e029c00980170a620cdc28e85c3000229d40968596805700d401582fd095a0f4428e82f102b6137c2e880950812002c0e8402b866e029c02783df04da00ac1aa832b015a025c19c402b805e157c2f8802b00260464298803903b900d60008070805f029c00980170a620cdc28e802f084a0d0428b402f805e0a0401a83f7014e14c40308a3b0232058a01ac02f015a00d201dc50b078100d65cb855f02b900be053802f066e05742af84ad00bd00be0538013002e05742a888c5084a04640ae84a7006a00bc233853102c500d600b80a7002605742a88068805f002c28e8337002e004c053815d0aa22314017813d084900be19b85310026029c0ae8551095a23141ef855f04da0d3c1b1849303ca00ec03640138a26004c21c8013033600d4017804388820944039403580260112017c02f0336045401a819b00e500d600983b5005e066c0c7833707620c2c4d7835506f6157c2ac808d02ba04040268a4d0652112c01a8043009604b46a5404d8d860164042404380260cdc1aa855f02ba0a1c015c12902b5004e017819b00c6029c026819b0056010c017800104da0cbc08a8073172e157c045815d025604a408e8012809b0414084819b00c1010e11583d1095a037c026815c805700bc0cd801706f60e541cb834d0696032430a802b00de010c1d6804d8ba2032c0ad404386960dec1ca8397005e0d340648615002e00ac0378a4d005e0d341a580c90c2a0dec1ca8397002e00ac08082530652067c0cd844b006a013402180b280df0404017819b031e155c25684a7011a112c01a804b07e201ba015c25302ba0414256802b001200d4026876300871ddc3c580910bad00be044808701f2143c02182fd0112021c2bf832f00fa005c017826d012f15fc0c281ed02ae0b8408086db0dba221436a402f872a18540cf833707c602ec0ea81c9005d0226287804305fa14741da83cb04a6158411884a704da005c2628a3b0e521c54516871c8087067c0cd8017066e02241c98095008610241fd80bb00e607540e48149005d02262ab815b0482021e01380f0810b06943f240178942057400b85130016006c05b406f834a19a2036c41d00e5005e2a488c50af212840c38016809318541f1404594720e5c2ac8ee4805f00040d181731c6100ae17483288043002c022806b0042019c09f806500560f640bc402b827e0f642d8877e804306542da85b6803f158c2538a18803b002c0fc401980020212007c255001d005e211801e801b2c642ac8b148007128c001851b0041000e0518017001a01bc00d801d00da021c017800313c200aa001c01b00de00742b48019000601b444480870122002c20883cb058e01241bd8253012e02243f58a1f120d025e3378a1f1275022616683471241021e00d800b0ad2128c03684e30032000c444801d08220f2c163807b0962003400b80890fca021c47d4089992e32541558ace810f0b1c0b2406d800200640368d6b002e2e34043800b0126026464b80a51cf9))) (q (q (ReplayFast.packedGroup 5 0xc402e806f002e004c026870b01ce00140068057003a01cc3cd88450086014a039ca1314fe1ed202bc00d001601ec3d08056803b00c4256801c80df021c04d400580ba004c005880b000a1064005800d0fee010c215401380ba004c04e837b001625b4408800d1272010c4ca404d8026002c006808700ba020c04d804d00e601bc034c04306690136006808300ce0134034401380ba00c404f8013002f0ca400b82da8027028405383090292027c01480770016004a050c0a1013e00c405180a78062027c052c33105b5028e00880378016003401b40a180621c2a040c0050086020202dc2bf00e1005e02d870a8007005c001402f805e000a00fc01f0005027e0588002813b1ffc0014027804e229a04dcee3000502665338002812f009c20e4095804e05ea048c5ad0005023e1ce8002811b3b64001408b8aca000a044c52b0005021e2948002810b158c0014083804e1aaa03fc0270e6d01f6013822280f3009c1104077804e063203ac02701e901ce01387d880e3009c3ed406f804e22ea036c541000501a601388cc80cf009c45f40638a7a000a030c5770005017e01380f2801f003c39d40318062000a024c01500921b8a02ec5890005016e008891c80b30ca40108d6e80af000c01380310105014600881e2807b028c001400f800600f4007404f83e2000a01ec0270d5603941f280270006002c3fb80f500f61e8462781f109a2211201bc02702fa00f2015c02b006d01360218a2c804f265c001402380462d5c01180271c4d00f600580f500b601ec627403780d60272013c0271c45008e01e8023006e2d6a01ec03d16bd011600886708083000464c400d80060034005839708ae028c036403f8702285a01ec0331c6900de14886cc80670a4c366402b853e1b32013c2ab0d99008e14c86cc80370a743664019854a1b3200ac3850d99004618b86cc80130c44366400380061caa002c4730d99000e00880050012000c22c80230d01004601e8011002a002c011802b08b2001401987470f32212441c87d3006e023a004c02b002a00cc00280110012040401e803f00461164026874710ae1e640a988388023017400a8011003200fc01380148033008c00580450cd600540228023003200144fd881e80330054020804507a6013c01f800b004614cc10582090c9e006c0c680770031011600a828f008100fe02e803f09b200541f78478807f0014054403d802a004402e402b800a00aa019c22b00b9008e01f8005015600cc01e854909420144011403f808a010401f847b14660db429b82530a4600141da8387108900fe005803f079e013c3388001079e013c2c78654809b) (ReplayFast.packedGroup 4 0x4006801700d61bba000c01d000200f402f40018002018400b80650186001600687a0800300f402f800d009219a401081bd002e000403880e700b235c46ad800500f20cc41338d6f002205f2010c0070fa9005e01e8016803b001c106820900b5005e0058097001a008402f8017001619a403d800f070200740478c5a8043003402f8017001619a4198802101ba01ec02280408043003400b800b0cd2008413587f700e21fb407380551abd007607380e300fd0066006837b0092022c0464017801a134401e8007108a00fc428401381ce00ac0f1400580c60012003c04f000b00c400280070232004c186807c80270014044809d03b60f840ee4007813a023c014806f000e0274047800d0016005c5648013004e005e0068046802700dc01d80110149001e04e808f0506001404e808f000e00cc16d8089013602740478330800f001c04e800d0016004c7798c7d004e1e82009c003004a0274047804b08be0ca2003c09d011e004c00380171a8e0274047802d012631f200bc0950139004e012809d011e008a003ce190032389a002c005000e00bc00b4007800a0174001810900260014043806d0ab201740188003000e021c0368557001a02d200bc05d0171004e08d80770f790016026803100ba1c2c04e837b00de00140288976800b)) (q (ReplayFast.packedGroup 3 0x5200bc005001201a44b6400d801a1ed200ac00d1271004e00689328013004c0088015000a00240068083142600043da8087007a007c00c86e30612078a004c009002700040428061001a004c01e8048802700340018933000a000c0358067007a1c2c0098346802b00340018007002e20fc0088015001a001c0018017000a2acc41f4017800e0024007c00d10890026000808500c20202002c00d002201c40008085007a19a416c8005001e00e43f6800903c5003e00387d500e200f433480e70b5e1f5a002c00d00e200f433480e700220b64007807500f6001462f834700360fc2008c0990001000e00180018016) (ReplayFast.packedGroup 1 0x440058003000a00240038001006a0242003c0050002004c003800f03220edc5448101020a0032004c0170012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25191 : (runProg 6 (evenMask 217) (s25191,get4 s25191 0) p25191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h94 h107 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u12 := (R (R (R u69 (R Z4048 u63 63) 69) u76 76) u127 127)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5401,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6276 u77 77),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2495,(R (R Z6986 u70 70) u101 101),Z2495,Z2495⟩,⟨Z3696,(R Z7712 u101 101),Z3696,Z3696⟩⟩,⟨⟨(R u12 Z499 12),Z5540,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u107 Z1799 107),Z6584,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2683,(R Z7132 u28 28),Z2683,Z2683⟩,⟨(R u69 Z4348 69),(R (R Z7842 u101 101) u116 116),(R u69 Z4348 69),(R u69 Z4348 69)⟩⟩,⟨⟨Z864,(R (R Z5706 u63 63) u127 127),Z864,Z864⟩,⟨(R u7 Z1993 7),(R Z6771 u77 77),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),(R Z7309 u77 77),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R u69 Z4652 69)⟩,⟨⟨Z1206,(R (R Z5867 u63 63) u127 127),Z1206,Z1206⟩,⟨(R u12 Z2255 12),Z6866,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3352,(R Z7505 u85 85),Z3352,Z3352⟩,Z5047⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5427,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z6356 u85 85),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2538 121),(R Z7037 u77 77),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R u69 Z4068 69),(R (R Z7748 u28 28) u101 101),(R u69 Z4068 69),(R u69 Z4068 69)⟩⟩,⟨⟨Z609,(R (R Z5586 u63 63) u127 127),Z609,Z609⟩,⟨Z1832,(R Z6672 u101 101),Z1832,Z1832⟩,⟨(R u126 Z2807 126),(R (R Z7178 u28 28) u77 77),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R u69 Z4412 69)⟩,⟨⟨(R u84 Z999 84),Z5766,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2067,(R Z6794 u85 85),Z2067,Z2067⟩,⟨(R u57 Z3020 57),(R (R Z7358 u28 28) u77 77),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R u69 Z4712 69)⟩,⟨⟨(R (R Z1282 u73 73) u81 81),(R Z6008 u101 101),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2280,(R Z6892 u70 70),Z2280,Z2280⟩,⟨Z3425,(R Z7571 u85 85),Z3425,Z3425⟩,Z5227⟩⟩,⟨⟨⟨(R u7 Z303 7),Z5469,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1652,(R Z6452 u85 85),Z1652,Z1652⟩,⟨(R Z2612 u116 116),(R Z7063 u77 77),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R u69 Z4200 69),(R Z7770 u101 101),(R u69 Z4200 69),(R u69 Z4200 69)⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z5645,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨(R Z1865 u116 116),(R Z6728 u70 70),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2873 u87 87) u127 127),(R (R Z7232 u85 85) u101 101),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R u69 Z4488 69)⟩,⟨⟨(R Z1044 u5 5),(R (R Z5787 u63 63) u127 127),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6823 u85 85) u101 101),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R Z3119 u116 116),(R Z7430 u85 85),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4950⟩,⟨⟨Z1355,(R (R Z6080 u70 70) u101 101),Z1355,Z1355⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R (R Z6922 u28 28) u70 70) u77 77),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3501,(R (R Z7621 u101 101) u116 116),Z3501,Z3501⟩,(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5505 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1749,Z6520,Z1749,Z1749⟩,⟨Z2659,Z7081,Z2659,Z2659⟩,⟨(R u69 Z4268 69),Z7799,(R u69 Z4268 69),(R u69 Z4268 69)⟩⟩,⟨⟨(R u12 Z770 12),Z5685,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1931,(R Z6754 u28 28),Z1931,Z1931⟩,⟨Z2924,(R Z7280 u101 101),Z2924,Z2924⟩,(R u69 Z4560 69)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5849 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2223 107),(R Z6847 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7468 u101 101),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩,Z5002⟩,⟨⟨Z1391,(R Z6212 u101 101),Z1391,Z1391⟩,⟨(R u107 Z2428 107),(R Z6950 u70 70),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3613,(R (R Z7667 u85 85) u101 101),Z3613,Z3613⟩,Z5356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5406,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R Z6292 u77 77),(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨Z2500,(R (R Z6996 u28 28) u70 70),Z2500,Z2500⟩,⟨Z3756,(R Z7720 u101 101),Z3756,Z3756⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5565 u63 63) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1820,Z6600,Z1820,Z1820⟩,⟨Z2738,Z7140,Z2738,Z2738⟩,⟨(R u69 Z4364 69),(R Z7851 u116 116),(R u69 Z4364 69),(R u69 Z4364 69)⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5716 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2030,(R Z6775 u77 77),Z2030,Z2030⟩,⟨(R u121 Z2957 121),(R (R Z7322 u28 28) u77 77),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R u69 Z4668 69)⟩,⟨⟨Z1223,(R (R Z5872 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2259,(R Z6870 u101 101),Z2259,Z2259⟩,⟨Z3372,(R Z7512 u28 28),Z3372,Z3372⟩,Z5052⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z5441,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨Z1606,(R Z6380 u101 101),Z1606,Z1606⟩,⟨Z2576,Z7044,Z2576,Z2576⟩,⟨(R u69 Z4084 69),(R Z7753 u28 28),(R u69 Z4084 69),(R u69 Z4084 69)⟩⟩,⟨⟨(R Z623 u5 5),Z5606,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1836,(R Z6704 u116 116),Z1836,Z1836⟩,⟨(R u126 Z2815 126),(R Z7185 u77 77),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R u69 Z4428 69)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5773 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z2077 u103 103),Z6803,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7371 u77 77) u101 101),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R u69 (R Z4728 u63 63) 69) u127 127)⟩,⟨⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6024 u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2295,(R Z6896 u70 70),Z2295,Z2295⟩,⟨Z3443,(R Z7582 u101 101),Z3443,Z3443⟩,Z5251⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z5488,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1656 u94 94),(R (R Z6470 u85 85) u101 101),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2622,Z7069,Z2622,Z2622⟩,⟨(R u69 Z4216 69),Z7775,(R u69 Z4216 69),(R u69 Z4216 69)⟩⟩,⟨⟨(R (R Z704 u70 70) u94 94),(R (R Z5649 u63 63) u127 127),(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨(R Z1870 u116 116),(R Z6738 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z7244,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,(R u69 Z4504 69)⟩,⟨⟨Z1076,Z5829,Z1076,Z1076⟩,⟨Z2171,(R Z6828 u85 85),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7447 u28 28) u101 101),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z1370,(R (R Z6096 u70 70) u116 116),Z1370,Z1370⟩,⟨(R u126 Z2384 126),(R (R (R Z6926 u70 70) u77 77) u101 101),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,(R (R Z7633 u28 28) u85 85),Z3519,Z3519⟩,Z5310⟩⟩,⟨⟨⟨(R u12 Z453 12),Z5509,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1759 u97 97),(R Z6536 u28 28),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R Z2663 u116 116),(R Z7095 u85 85),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R u69 Z4288 69),(R Z7813 u116 116),(R u69 Z4288 69),(R u69 Z4288 69)⟩⟩,⟨⟨Z782,Z5693,Z782,Z782⟩,⟨Z1962,(R Z6758 u101 101),Z1962,Z1962⟩,⟨Z2928,(R Z7293 u77 77),Z2928,Z2928⟩,(R u69 Z4576 69)⟩,⟨⟨(R u7 Z1141 7),Z5854,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2230 107),Z6851,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3304 126),(R Z7476 u101 101),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z5019⟩,⟨⟨(R u84 Z1422 84),(R Z6228 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2461,(R Z6964 u70 70),Z2461,Z2461⟩,⟨Z3645,(R (R Z7674 u85 85) u101 101),Z3645,Z3645⟩,Z5370⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z5411 u63 63) u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1564,Z6316,Z1564,Z1564⟩,⟨Z2504,(R (R Z7007 u70 70) u116 116),Z2504,Z2504⟩,⟨Z3854,(R (R Z7735 u28 28) u101 101),Z3854,Z3854⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5576 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1824,Z6640,Z1824,Z1824⟩,⟨Z2746,(R Z7150 u116 116),Z2746,Z2746⟩,(R u69 Z4376 69)⟩,⟨⟨(R Z938 u20 20),(R (R Z5737 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2041,(R Z6783 u28 28),Z2041,Z2041⟩,⟨(R u121 Z2961 121),(R (R Z7332 u77 77) u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R u69 Z4684 69)⟩,⟨⟨(R u57 Z1239 57),Z5972,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2263 u43 43),(R Z6876 u116 116),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3378,(R (R Z7525 u28 28) u101 101),Z3378,Z3378⟩,Z5198⟩⟩,⟨⟨⟨Z264,Z5450,Z264,Z264⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6416,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7054 u77 77),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R u69 Z4104 69),(R (R (R Z7757 u28 28) u101 101) u116 116),(R u69 Z4104 69),(R u69 Z4104 69)⟩⟩,⟨⟨Z654,Z5632,Z654,Z654⟩,⟨Z1846,(R (R Z6715 u70 70) u77 77),Z1846,Z1846⟩,⟨Z2825,Z7198,Z2825,Z2825⟩,(R u69 Z4452 69)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5777,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6812 u101 101),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7384 u77 77) u101 101),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4927⟩,⟨⟨Z1322,(R Z6044 u70 70),Z1322,Z1322⟩,⟨Z2313,(R (R Z6901 u70 70) u77 77),Z2313,Z2313⟩,⟨Z3469,(R (R Z7595 u28 28) u116 116),Z3469,Z3469⟩,Z5270⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5493 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1674 1),(R Z6484 u85 85),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2630,Z7073,Z2630,Z2630⟩,⟨(R u69 Z4236 69),(R Z7783 u101 101),(R u69 Z4236 69),(R u69 Z4236 69)⟩⟩,⟨⟨(R u7 Z714 7),Z5657,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1888,Z6743,Z1888,Z1888⟩,⟨Z2888,(R Z7259 u101 101),Z2888,Z2888⟩,(R u69 Z4524 69)⟩,⟨⟨Z1088,(R (R Z5836 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2185,Z6835,Z2185,Z2185⟩,⟨(R u126 Z3197 126),Z7453,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z1377,(R Z6172 u77 77),Z1377,Z1377⟩,⟨(R u126 Z2391 126),(R Z6937 u70 70),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,(R (R Z7641 u85 85) u116 116),Z3545,Z3545⟩,Z5320⟩⟩,⟨⟨⟨Z485,Z5519,Z485,Z485⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6552 u28 28),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2668,(R (R Z7112 u85 85) u101 101),Z2668,Z2668⟩,⟨(R u69 Z4304 69),Z7823,(R u69 Z4304 69),(R u69 Z4304 69)⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5697 u63 63) u127 127),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z6762 u116 116),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u57 Z2940 57),(R Z7298 u77 77),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R u69 Z4624 69)⟩,⟨⟨(R u7 Z1148 7),Z5858,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2237 107),Z6856,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3318,(R Z7484 u116 116),Z3318,Z3318⟩,Z5037⟩,⟨⟨(R u84 Z1429 84),(R Z6244 u77 77),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z6972 u28 28) u70 70) u85 85),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3661,(R Z7681 u85 85),Z3661,Z3661⟩,Z5376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5418,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1578 u63 63),Z6340,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2509 57),(R (R Z7023 u70 70) u101 101),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R u69 Z3966 69),(R Z7741 u28 28),(R u69 Z3966 69),(R u69 Z3966 69)⟩⟩,⟨⟨(R u12 Z564 12),Z5581,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1828,(R Z6656 u101 101),Z1828,Z1828⟩,⟨(R (R Z2771 u85 85) u101 101),(R Z7165 u116 116),(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,(R u69 Z4396 69)⟩,⟨⟨(R u84 Z952 84),Z5745,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2051,(R Z6787 u101 101),Z2051,Z2051⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7342 u77 77) u85 85),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R u69 Z4700 69)⟩,⟨⟨(R u57 Z1254 57),Z5988,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2273 107),(R (R Z6885 u70 70) u77 77),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3386,(R Z7546 u101 101),Z3386,Z3386⟩,Z5216⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5458,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1641,Z6436,Z1641,Z1641⟩,⟨(R Z2607 u116 116),(R Z7059 u77 77),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R (R u69 (R Z4120 u63 63) 69) u127 127),(R (R Z7764 u28 28) u116 116),(R (R u69 (R Z4120 u63 63) 69) u127 127),(R (R u69 (R Z4120 u63 63) 69) u127 127)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5637 u63 63) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1855,(R Z6722 u70 70),Z1855,Z1855⟩,⟨Z2848,Z7211,Z2848,Z2848⟩,(R (R u69 (R Z4468 u63 63) 69) u127 127)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R Z5782 u63 63) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 Z2115 121),(R Z6818 u85 85),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7402,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,Z4941⟩,⟨⟨(R Z1339 u94 94),(R Z6060 u70 70),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2322,(R (R Z6918 u70 70) u77 77),Z2322,Z2322⟩,⟨Z3489,Z7617,Z3489,Z3489⟩,Z5286⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5497,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1724,Z6500,Z1724,Z1724⟩,⟨Z2651,Z7077,Z2651,Z2651⟩,⟨(R (R u69 (R Z4252 u63 63) 69) u127 127),Z7790,(R (R u69 (R Z4252 u63 63) 69) u127 127),(R (R u69 (R Z4252 u63 63) 69) u127 127)⟩⟩,⟨⟨(R u7 Z722 7),Z5661,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1897 u5 5),Z6750,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2908,(R Z7270 u116 116),Z2908,Z2908⟩,(R u69 Z4540 69)⟩,⟨⟨(R (R Z1124 u85 85) u94 94),(R (R Z5842 u63 63) u127 127),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u107 Z2217 107),(R (R Z6842 u28 28) u101 101),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3202 126),Z7457,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4987⟩,⟨⟨Z1386,Z6192,Z1386,Z1386⟩,⟨Z2403,(R Z6941 u70 70),Z2403,Z2403⟩,⟨Z3608,(R (R (R Z7650 u28 28) u85 85) u116 116),Z3608,Z3608⟩,Z5347⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),(R (R Z5531 u63 63) u127 127),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R Z1787 u43 43),Z6572,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2674,(R Z7122 u101 101),Z2674,Z2674⟩,⟨(R u69 Z4328 69),Z7831,(R u69 Z4328 69),(R u69 Z4328 69)⟩⟩,⟨⟨(R u1 Z817 1),Z5702,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),(R (R Z6767 u77 77) u85 85),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z7302 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R u69 Z4636 69)⟩,⟨⟨Z1197,(R (R Z5862 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u107 Z2241 107),(R Z6861 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3322,(R Z7495 u101 101),Z3322,Z3322⟩,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R Z1443 u76 76),(R Z6260 u77 77),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2489,(R (R (R Z6980 u70 70) u85 85) u116 116),Z2489,Z2489⟩,⟨Z3668,(R Z7693 u28 28),Z3668,Z3668⟩,Z5390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5402 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6280 u77 77),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2497,(R (R Z6990 u70 70) u116 116),Z2497,Z2497⟩,⟨Z3725,Z7717,Z3725,Z3725⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5550 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z6588,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨Z2719,(R Z7134 u28 28),Z2719,Z2719⟩,⟨(R u69 Z4352 69),(R Z7844 u116 116),(R u69 Z4352 69),(R u69 Z4352 69)⟩⟩,⟨⟨Z882,(R (R Z5707 u63 63) u127 127),Z882,Z882⟩,⟨(R u7 Z1995 7),(R Z6772 u77 77),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R (R Z7310 u28 28) u77 77),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R u69 Z4656 69)⟩,⟨⟨(R Z1207 u20 20),(R (R Z5868 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2256,(R Z6867 u116 116),Z2256,Z2256⟩,⟨Z3353,(R (R Z7506 u85 85) u101 101),Z3353,Z3353⟩,Z5048⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5430 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z6360,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u121 Z2544 121),Z7038,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R u69 Z4072 69),(R Z7749 u28 28),(R u69 Z4072 69),(R u69 Z4072 69)⟩⟩,⟨⟨Z615,(R (R Z5597 u63 63) u127 127),Z615,Z615⟩,⟨Z1833,Z6680,Z1833,Z1833⟩,⟨(R u126 Z2809 126),(R Z7179 u77 77),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R u69 Z4416 69)⟩,⟨⟨(R u84 Z1001 84),Z5768,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2068,Z6799,Z2068,Z2068⟩,⟨(R u57 Z3022 57),(R (R (R Z7360 u28 28) u77 77) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R u69 Z4716 69)⟩,⟨⟨Z1288,Z6012,Z1288,Z1288⟩,⟨Z2282,(R Z6893 u70 70),Z2282,Z2282⟩,⟨Z3427,(R (R Z7572 u85 85) u101 101),Z3427,Z3427⟩,Z5231⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5471,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1653 u94 94),(R (R Z6456 u28 28) u85 85),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2613,(R Z7064 u77 77),Z2613,Z2613⟩,⟨(R u69 Z4204 69),Z7771,(R u69 Z4204 69),(R u69 Z4204 69)⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R (R Z5646 u63 63) u127 127),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨(R Z1867 u116 116),(R Z6732 u77 77),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z7234 u85 85),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R u69 Z4492 69)⟩,⟨⟨(R Z1046 u5 5),(R (R Z5788 u63 63) u127 127),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6824 u85 85),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3120,(R Z7438 u101 101),Z3120,Z3120⟩,(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z1358,(R Z6084 u70 70),Z1358,Z1358⟩,⟨(R u126 Z2377 126),(R (R Z6923 u70 70) u77 77),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3503,(R Z7622 u101 101),Z3503,Z3503⟩,Z5301⟩⟩,⟨⟨⟨(R u1 Z405 1),Z5506,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1750,Z6524,Z1750,Z1750⟩,⟨(R Z2660 u116 116),(R Z7083 u85 85),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R u69 Z4272 69),(R Z7801 u116 116),(R u69 Z4272 69),(R u69 Z4272 69)⟩⟩,⟨⟨(R u12 Z771 12),Z5687,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1937,Z6755,Z1937,Z1937⟩,⟨(R Z2925 u116 116),(R (R Z7281 u101 101) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R u69 Z4564 69)⟩,⟨⟨(R u7 Z1135 7),Z5850,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2224 107),Z6848,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3301 126),Z7469,(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z5010⟩,⟨⟨Z1392,Z6216,Z1392,Z1392⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z6953 u70 70) u101 101),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3633,(R Z7668 u85 85),Z3633,Z3633⟩,Z5360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5407 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z6300,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2501,(R (R Z6997 u28 28) u70 70),Z2501,Z2501⟩,⟨Z3821,(R (R Z7721 u101 101) u116 116),Z3821,Z3821⟩⟩,⟨⟨(R u12 Z550 12),Z5570,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1821,(R Z6624 u116 116),Z1821,Z1821⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7143 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R (R u69 (R Z4368 u63 63) 69) u127 127),(R Z7852 u116 116),(R (R u69 (R Z4368 u63 63) 69) u127 127),(R (R u69 (R Z4368 u63 63) 69) u127 127)⟩⟩,⟨⟨(R u84 Z905 84),Z5730,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2031,(R Z6776 u77 77),Z2031,Z2031⟩,⟨(R u121 Z2958 121),(R Z7325 u77 77),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R u69 (R Z4672 u63 63) 69) u127 127)⟩,⟨⟨(R u84 Z1226 84),(R Z5956 u70 70),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u12 Z2260 12),(R Z6871 u101 101),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3373,Z7513,Z3373,Z3373⟩,Z5054⟩⟩,⟨⟨⟨Z261,(R (R Z5442 u63 63) u127 127),Z261,Z261⟩,⟨Z1614,(R Z6404 u85 85),Z1614,Z1614⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7048,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R u69 Z4092 69),(R (R Z7754 u28 28) u101 101),(R u69 Z4092 69),(R u69 Z4092 69)⟩⟩,⟨⟨(R Z625 u5 5),Z5615,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1837,Z6708,Z1837,Z1837⟩,⟨(R u126 Z2816 126),(R Z7190 u85 85),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R u69 Z4432 69)⟩,⟨⟨(R u84 Z1008 84),Z5774,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6806 u85 85),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u121 Z3048 121),(R (R Z7377 u77 77) u101 101),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R u69 (R Z4732 u63 63) 69) u127 127)⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6028,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2306,(R Z6897 u70 70),Z2306,Z2306⟩,⟨Z3445,Z7587,Z3445,Z3445⟩,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5489,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1658 u94 94),(R (R Z6472 u85 85) u101 101),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2623,(R Z7070 u85 85),Z2623,Z2623⟩,⟨(R u69 Z4224 69),(R Z7776 u101 101),(R u69 Z4224 69),(R u69 Z4224 69)⟩⟩,⟨⟨(R u7 Z707 7),Z5650,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1874,Z6739,Z1874,Z1874⟩,⟨Z2878,(R Z7248 u28 28),Z2878,Z2878⟩,(R u69 Z4508 69)⟩,⟨⟨Z1077,(R (R Z5831 u63 63) u127 127),Z1077,Z1077⟩,⟨Z2173,Z6830,Z2173,Z2173⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7448 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4968⟩,⟨⟨Z1372,(R Z6122 u85 85),Z1372,Z1372⟩,⟨(R u126 Z2386 126),(R (R Z6927 u70 70) u77 77),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,(R Z7634 u85 85),Z3521,Z3521⟩,(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u12 Z456 12),Z5510,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6544 u28 28),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R Z2664 u116 116),(R Z7107 u85 85),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R u69 Z4292 69),(R Z7819 u101 101),(R u69 Z4292 69),(R u69 Z4292 69)⟩⟩,⟨⟨Z800,Z5694,Z800,Z800⟩,⟨(R Z1971 u101 101),Z6759,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R Z2929 u116 116),(R (R Z7295 u77 77) u85 85),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R u69 Z4580 69)⟩,⟨⟨(R u7 Z1143 7),Z5855,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2232 107),Z6852,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3305 126),(R (R Z7477 u101 101) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z5031⟩,⟨⟨Z1424,Z6232,Z1424,Z1424⟩,⟨Z2463,(R (R Z6965 u70 70) u101 101),Z2463,Z2463⟩,⟨Z3647,(R (R Z7675 u85 85) u101 101),Z3647,Z3647⟩,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5414 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1565,Z6324,Z1565,Z1565⟩,⟨Z2505,(R (R Z7010 u70 70) u101 101),Z2505,Z2505⟩,⟨Z3866,(R Z7737 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u12 Z557 12),Z5577,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1825,Z6644,Z1825,Z1825⟩,⟨(R Z2766 u101 101),(R Z7156 u116 116),(R Z2766 u101 101),(R Z2766 u101 101)⟩,(R u69 Z4380 69)⟩,⟨⟨(R Z940 u20 20),Z5739,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2042,Z6784,Z2042,Z2042⟩,⟨(R u121 Z2962 121),(R (R (R Z7333 u28 28) u77 77) u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R u69 Z4688 69)⟩,⟨⟨(R u57 Z1242 57),Z5976,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2269 107),(R Z6879 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3382,(R (R Z7529 u28 28) u116 116),Z3382,Z3382⟩,Z5212⟩⟩,⟨⟨⟨Z265,Z5452,Z265,Z265⟩,⟨Z1637,Z6424,Z1637,Z1637⟩,⟨Z2592,(R (R Z7056 u77 77) u85 85),Z2592,Z2592⟩,⟨(R u69 Z4108 69),(R (R Z7758 u28 28) u101 101),(R u69 Z4108 69),(R u69 Z4108 69)⟩⟩,⟨⟨Z657,Z5634,Z657,Z657⟩,⟨Z1848,(R Z6716 u70 70),Z1848,Z1848⟩,⟨Z2826,(R Z7200 u116 116),Z2826,Z2826⟩,(R u69 Z4456 69)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R Z5778 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2083,Z6814,Z2083,Z2083⟩,⟨Z3071,(R (R Z7385 u77 77) u101 101),Z3071,Z3071⟩,Z4935⟩,⟨⟨Z1328,(R Z6048 u70 70),Z1328,Z1328⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z6905 u70 70) u85 85),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3470,(R Z7599 u101 101),Z3470,Z3470⟩,Z5275⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5494,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1712,(R (R Z6488 u85 85) u116 116),Z1712,Z1712⟩,⟨Z2631,Z7074,Z2631,Z2631⟩,⟨(R u69 Z4240 69),(R Z7784 u101 101),(R u69 Z4240 69),(R u69 Z4240 69)⟩⟩,⟨⟨(R u7 Z716 7),Z5658,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1893 u5 5),Z6745,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2897,Z7261,Z2897,Z2897⟩,(R u69 Z4528 69)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5837 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2186,(R Z6839 u28 28),Z2186,Z2186⟩,⟨(R u126 Z3198 126),Z7454,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4983⟩,⟨⟨Z1378,Z6176,Z1378,Z1378⟩,⟨(R u126 Z2393 126),(R Z6938 u70 70),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3546,(R Z7642 u85 85),Z3546,Z3546⟩,Z5321⟩⟩,⟨⟨⟨(R (R (R Z487 u66 66) u73 73) u76 76),Z5521,(R (R (R Z487 u66 66) u73 73) u76 76),(R (R (R Z487 u66 66) u73 73) u76 76)⟩,⟨Z1765,(R Z6560 u28 28),Z1765,Z1765⟩,⟨Z2669,(R Z7113 u85 85),Z2669,Z2669⟩,⟨(R u69 Z4308 69),(R Z7825 u116 116),(R u69 Z4308 69),(R u69 Z4308 69)⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z5699,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1975 u70 70) u101 101),Z6763,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R u57 Z2941 57),(R Z7299 u77 77),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R u69 Z4628 69)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5859 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2238 107),(R Z6857 u101 101),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3319,(R Z7486 u116 116),Z3319,Z3319⟩,Z5038⟩,⟨⟨(R u84 Z1431 84),(R (R Z6248 u77 77) u85 85),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2484,(R (R Z6973 u70 70) u85 85),Z2484,Z2484⟩,⟨Z3663,(R (R Z7683 u85 85) u116 116),Z3663,Z3663⟩,Z5379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5420,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1579 u63 63),(R Z6344 u116 116),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2512 57),(R (R Z7024 u70 70) u101 101),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R u69 Z4056 69),(R (R Z7742 u28 28) u101 101),(R u69 Z4056 69),(R u69 Z4056 69)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),(R (R Z5583 u63 63) u127 127),(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨Z1829,(R Z6660 u101 101),Z1829,Z1829⟩,⟨(R u126 Z2800 126),(R Z7168 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R u69 Z4400 69)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5750,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2052,Z6788,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7343 u28 28) u77 77),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R u69 Z4704 69)⟩,⟨⟨(R u121 Z1265 121),(R Z5992 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2274 107),(R Z6886 u70 70),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3388,(R Z7552 u101 101),Z3388,Z3388⟩,(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5463 u63 63) u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1642,Z6440,Z1642,Z1642⟩,⟨(R Z2608 u116 116),(R Z7060 u77 77),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R u69 Z4192 69),(R Z7765 u28 28),(R u69 Z4192 69),(R u69 Z4192 69)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5638,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1857,(R Z6724 u70 70),Z1857,Z1857⟩,⟨(R Z2850 u63 63),(R Z7221 u101 101),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R u69 Z4472 69)⟩,⟨⟨Z1032,Z5784,Z1032,Z1032⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6820 u85 85),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7405 u101 101),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,Z4942⟩,⟨⟨(R Z1340 u94 94),(R (R Z6064 u28 28) u70 70),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2342 u101 101),(R (R Z6919 u70 70) u77 77),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3491,(R Z7618 u101 101),Z3491,Z3491⟩,Z5292⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5498 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1726,Z6508,Z1726,Z1726⟩,⟨Z2655,Z7078,Z2655,Z2655⟩,⟨(R u69 Z4256 69),(R Z7792 u116 116),(R u69 Z4256 69),(R u69 Z4256 69)⟩⟩,⟨⟨(R u7 Z723 7),Z5669,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1924,Z6751,Z1924,Z1924⟩,⟨Z2912,(R Z7272 u101 101),Z2912,Z2912⟩,(R u69 Z4544 69)⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),Z5844,(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨(R u107 Z2219 107),(R Z6843 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3204 126),(R Z7459 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4988⟩,⟨⟨Z1388,(R Z6196 u28 28),Z1388,Z1388⟩,⟨Z2405,(R Z6942 u70 70),Z2405,Z2405⟩,⟨Z3609,(R (R Z7654 u85 85) u101 101),Z3609,Z3609⟩,(R (R Z5351 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z492 u66 66) u76 76),Z5532,(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨Z1788,Z6576,Z1788,Z1788⟩,⟨Z2677,(R Z7128 u28 28),Z2677,Z2677⟩,⟨(R u69 Z4332 69),(R Z7833 u101 101),(R u69 Z4332 69),(R u69 Z4332 69)⟩⟩,⟨⟨(R u1 Z823 1),Z5703,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),(R Z6768 u77 77),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7303 u77 77),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R u69 Z4640 69)⟩,⟨⟨Z1198,Z5863,Z1198,Z1198⟩,⟨Z2242,(R Z6863 u101 101),Z2242,Z2242⟩,⟨Z3326,(R Z7501 u85 85),Z3326,Z3326⟩,Z5042⟩,⟨⟨Z1447,(R Z6264 u77 77),Z1447,Z1447⟩,⟨Z2490,(R (R Z6981 u70 70) u85 85),Z2490,Z2490⟩,⟨Z3670,(R Z7694 u28 28),Z3670,Z3670⟩,Z5395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5403,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6284 u77 77),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2498,(R (R Z6993 u28 28) u70 70),Z2498,Z2498⟩,⟨Z3727,(R Z7718 u101 101),Z3727,Z3727⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),Z5559,(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,⟨Z1818,Z6592,Z1818,Z1818⟩,⟨Z2732,(R (R Z7135 u28 28) u116 116),Z2732,Z2732⟩,⟨(R u69 Z4356 69),(R Z7846 u116 116),(R u69 Z4356 69),(R u69 Z4356 69)⟩⟩,⟨⟨(R Z887 u20 20),Z5714,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1996 7),(R (R Z6773 u77 77) u101 101),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R (R Z7314 u77 77) u101 101),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R u69 Z4660 69)⟩,⟨⟨(R u84 Z1219 84),Z5869,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u12 Z2257 12),Z6868,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3355,(R (R Z7510 u85 85) u116 116),Z3355,Z3355⟩,Z5049⟩⟩,⟨⟨⟨Z141,Z5431,Z141,Z141⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z6364 u28 28),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z7041 u85 85),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨(R u69 Z4076 69),(R Z7750 u28 28),(R u69 Z4076 69),(R u69 Z4076 69)⟩⟩,⟨⟨(R Z620 u5 5),Z5598,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1834,Z6688,Z1834,Z1834⟩,⟨(R u126 Z2812 126),(R (R Z7182 u77 77) u101 101),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R u69 (R Z4420 u63 63) 69) u127 127)⟩,⟨⟨(R u84 Z1002 84),Z5769,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2070,(R Z6800 u101 101),Z2070,Z2070⟩,⟨(R u57 Z3033 57),(R (R Z7364 u77 77) u101 101),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R u69 (R Z4720 u63 63) 69) u127 127)⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6016,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2285,(R Z6894 u70 70),Z2285,Z2285⟩,⟨Z3428,(R Z7577 u85 85),Z3428,Z3428⟩,Z5245⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5472 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1654 u94 94),(R Z6460 u85 85),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2619,(R (R Z7066 u77 77) u116 116),Z2619,Z2619⟩,⟨(R u69 Z4208 69),Z7772,(R u69 Z4208 69),(R u69 Z4208 69)⟩⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),Z5647,(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨(R Z1868 u116 116),Z6733,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z7241,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,(R u69 Z4496 69)⟩,⟨⟨(R Z1047 u5 5),(R (R Z5822 u63 63) u127 127),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6825 u85 85),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R Z3121 u116 116),(R Z7444 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4955⟩,⟨⟨Z1359,(R Z6088 u70 70),Z1359,Z1359⟩,⟨(R u126 Z2380 126),(R (R Z6924 u70 70) u77 77),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,Z7626,Z3505,Z3505⟩,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨Z440,(R (R Z5507 u63 63) u127 127),Z440,Z440⟩,⟨Z1752,(R Z6528 u116 116),Z1752,Z1752⟩,⟨(R Z2661 u116 116),(R Z7085 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R u69 Z4276 69),Z7808,(R u69 Z4276 69),(R u69 Z4276 69)⟩⟩,⟨⟨Z774,Z5691,Z774,Z774⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6756,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2926 u116 116),(R Z7282 u101 101),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R u69 Z4568 69)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2225 107),Z6849,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3302 126),(R Z7474 u101 101),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z5015⟩,⟨⟨Z1393,Z6220,Z1393,Z1393⟩,⟨Z2454,(R (R Z6957 u70 70) u116 116),Z2454,Z2454⟩,⟨Z3642,(R Z7672 u85 85),Z3642,Z3642⟩,Z5361⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5409,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1553,(R Z6304 u85 85),Z1553,Z1553⟩,⟨Z2502,(R (R (R Z6999 u28 28) u70 70) u116 116),Z2502,Z2502⟩,⟨Z3823,(R Z7733 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5571 u63 63) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1822,(R Z6632 u101 101),Z1822,Z1822⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7146 u101 101),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4369⟩,⟨⟨Z908,Z5732,Z908,Z908⟩,⟨Z2033,(R (R Z6777 u77 77) u116 116),Z2033,Z2033⟩,⟨(R u121 Z2959 121),(R (R Z7326 u77 77) u101 101),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R u69 Z4676 69)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),Z5964,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u12 Z2261 12),(R (R Z6872 u101 101) u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3375,(R Z7516 u101 101),Z3375,Z3375⟩,(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨Z262,Z5444,Z262,Z262⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6408,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7051 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R u69 Z4096 69),(R (R Z7755 u28 28) u101 101),(R u69 Z4096 69),(R u69 Z4096 69)⟩⟩,⟨⟨Z652,(R (R Z5616 u63 63) u127 127),Z652,Z652⟩,⟨Z1838,(R Z6713 u70 70),Z1838,Z1838⟩,⟨(R u126 Z2818 126),(R Z7192 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R u69 Z4440 69)⟩,⟨⟨(R u84 Z1010 84),Z5775,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6809,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7382 u77 77),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4921⟩,⟨⟨Z1316,(R Z6036 u70 70),Z1316,Z1316⟩,⟨Z2308,(R (R Z6899 u70 70) u116 116),Z2308,Z2308⟩,⟨Z3446,(R Z7588 u28 28),Z3446,Z3446⟩,Z5261⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5490,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1663 1),(R Z6476 u85 85),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2625,Z7071,Z2625,Z2625⟩,⟨(R u69 Z4228 69),(R Z7780 u116 116),(R u69 Z4228 69),(R u69 Z4228 69)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5651 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1879,Z6741,Z1879,Z1879⟩,⟨Z2884,(R (R Z7251 u28 28) u101 101),Z2884,Z2884⟩,(R (R u69 (R Z4512 u63 63) 69) u127 127)⟩,⟨⟨Z1079,Z5832,Z1079,Z1079⟩,⟨Z2177,Z6832,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7449 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4971⟩,⟨⟨Z1373,(R Z6162 u116 116),Z1373,Z1373⟩,⟨(R u126 Z2388 126),(R (R Z6928 u70 70) u77 77),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,(R Z7636 u85 85),Z3522,Z3522⟩,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨Z459,Z5513,Z459,Z459⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6546 u28 28) u101 101),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2665,(R (R Z7108 u28 28) u85 85),Z2665,Z2665⟩,⟨(R u69 Z4296 69),(R (R Z7821 u101 101) u116 116),(R u69 Z4296 69),(R u69 Z4296 69)⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z5695,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1972 u70 70) u101 101),Z6760,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R Z2930 u116 116),(R Z7296 u77 77),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R u69 Z4584 69)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5856 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2233 107),Z6853,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3306 126),(R Z7478 u101 101),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z5034⟩,⟨⟨(R u84 Z1425 84),(R Z6236 u77 77),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2472,(R Z6970 u70 70),Z2472,Z2472⟩,⟨Z3649,(R (R (R Z7676 u85 85) u101 101) u116 116),Z3649,Z3649⟩,(R (R Z5372 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5415,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1574,(R Z6328 u101 101),Z1574,Z1574⟩,⟨Z2506,(R Z7021 u70 70),Z2506,Z2506⟩,⟨Z3868,(R (R Z7739 u28 28) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u12 Z559 12),Z5578,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1826,(R Z6648 u116 116),Z1826,Z1826⟩,⟨(R (R Z2769 u85 85) u101 101),(R Z7158 u101 101),(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,(R u69 Z4384 69)⟩,⟨⟨(R Z942 u20 20),Z5741,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2044,Z6785,Z2044,Z2044⟩,⟨(R u121 Z2963 121),(R (R Z7334 u77 77) u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R u69 (R Z4692 u63 63) 69) u127 127)⟩,⟨⟨(R u57 Z1248 57),Z5980,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2270 107),Z6880,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3384,(R Z7533 u101 101),Z3384,Z3384⟩,Z5214⟩⟩,⟨⟨⟨Z266,(R (R Z5453 u63 63) u127 127),Z266,Z266⟩,⟨Z1638,(R Z6428 u101 101),Z1638,Z1638⟩,⟨Z2596,(R Z7057 u77 77),Z2596,Z2596⟩,⟨(R u69 Z4112 69),(R (R Z7761 u28 28) u116 116),(R u69 Z4112 69),(R u69 Z4112 69)⟩⟩,⟨⟨Z663,Z5635,Z663,Z663⟩,⟨Z1849,(R Z6718 u70 70),Z1849,Z1849⟩,⟨Z2829,(R Z7203 u85 85),Z2829,Z2829⟩,Z4457⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5780,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u57 Z2089 57),Z6815,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z7386 u77 77) u101 101) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R Z1336 u94 94),(R Z6052 u70 70),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6911 u70 70) u101 101),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3471,(R Z7612 u101 101),Z3471,Z3471⟩,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5495,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1713,(R Z6492 u85 85),Z1713,Z1713⟩,⟨Z2632,Z7075,Z2632,Z2632⟩,⟨(R u69 Z4244 69),(R (R Z7785 u101 101) u116 116),(R u69 Z4244 69),(R u69 Z4244 69)⟩⟩,⟨⟨(R u7 Z719 7),Z5659,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1894 u5 5),(R Z6746 u116 116),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7262,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R u69 Z4532 69)⟩,⟨⟨Z1115,Z5838,Z1115,Z1115⟩,⟨Z2187,(R Z6840 u28 28),Z2187,Z2187⟩,⟨(R u126 Z3200 126),(R Z7455 u101 101),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4985⟩,⟨⟨Z1379,Z6184,Z1379,Z1379⟩,⟨(R u126 Z2394 126),(R Z6939 u70 70),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3547,(R (R (R Z7646 u28 28) u85 85) u101 101),Z3547,Z3547⟩,(R (R Z5326 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z5524,(R (R (R Z488 u66 66) u73 73) u76 76),(R (R (R Z488 u66 66) u73 73) u76 76)⟩,⟨Z1766,(R (R Z6564 u28 28) u116 116),Z1766,Z1766⟩,⟨Z2671,(R Z7118 u28 28),Z2671,Z2671⟩,⟨(R (R u69 (R Z4312 u63 63) 69) u127 127),Z7826,(R (R u69 (R Z4312 u63 63) 69) u127 127),(R (R u69 (R Z4312 u63 63) 69) u127 127)⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5700,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u7 Z1981 7),(R Z6764 u77 77),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z7300 u77 77),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R u69 Z4632 69)⟩,⟨⟨Z1182,Z5860,Z1182,Z1182⟩,⟨(R u107 Z2239 107),Z6858,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3320,(R Z7488 u116 116),Z3320,Z3320⟩,Z5039⟩,⟨⟨(R u84 Z1435 84),(R Z6252 u77 77),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2485,(R (R Z6975 u70 70) u85 85),Z2485,Z2485⟩,⟨Z3665,(R (R Z7685 u85 85) u116 116),Z3665,Z3665⟩,Z5380⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5423,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1580,Z6348,Z1580,Z1580⟩,⟨(R u57 Z2518 57),(R (R (R Z7025 u70 70) u101 101) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R u69 Z4060 69),(R Z7743 u28 28),(R u69 Z4060 69),(R u69 Z4060 69)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),Z5584,(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨Z1830,(R Z6664 u101 101),Z1830,Z1830⟩,⟨(R u126 Z2803 126),(R Z7173 u77 77),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R u69 Z4404 69)⟩,⟨⟨(R u84 Z997 84),(R (R Z5751 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2053,Z6789,Z2053,Z2053⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7347 u77 77) u101 101),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R u69 (R Z4708 u63 63) 69) u127 127)⟩,⟨⟨(R u121 Z1268 121),Z5996,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2276 107),(R (R Z6889 u70 70) u85 85),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3390,(R (R Z7555 u101 101) u116 116),Z3390,Z3390⟩,Z5222⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5466,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1649,(R Z6444 u116 116),Z1649,Z1649⟩,⟨(R Z2610 u116 116),(R Z7061 u77 77),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R u69 Z4196 69),(R (R Z7768 u28 28) u116 116),(R u69 Z4196 69),(R u69 Z4196 69)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5641,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1859,(R (R Z6725 u70 70) u101 101),Z1859,Z1859⟩,⟨Z2852,(R Z7227 u85 85),Z2852,Z2852⟩,(R u69 Z4476 69)⟩,⟨⟨Z1038,(R (R Z5785 u63 63) u127 127),Z1038,Z1038⟩,⟨Z2136,(R Z6821 u85 85),Z2136,Z2136⟩,⟨Z3116,(R Z7417 u101 101),Z3116,Z3116⟩,Z4946⟩,⟨⟨Z1341,(R Z6068 u70 70),Z1341,Z1341⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R (R Z6920 u70 70) u77 77) u85 85),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3498,(R Z7619 u101 101),Z3498,Z3498⟩,Z5294⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5499,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1729,(R Z6512 u101 101),Z1729,Z1729⟩,⟨Z2656,Z7079,Z2656,Z2656⟩,⟨(R u69 Z4260 69),(R Z7796 u116 116),(R u69 Z4260 69),(R u69 Z4260 69)⟩⟩,⟨⟨(R u7 Z725 7),Z5670,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1925,(R Z6752 u85 85),Z1925,Z1925⟩,⟨Z2914,(R Z7278 u101 101),Z2914,Z2914⟩,(R u69 Z4548 69)⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R Z5846 u63 63) u127 127),(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨(R u107 Z2220 107),(R Z6844 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3205 126),Z7461,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4989⟩,⟨⟨Z1389,Z6200,Z1389,Z1389⟩,⟨(R Z2423 u43 43),(R (R Z6947 u70 70) u85 85),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3610,(R (R Z7658 u85 85) u116 116),Z3610,Z3610⟩,Z5352⟩⟩,⟨⟨⟨Z493,Z5534,Z493,Z493⟩,⟨(R Z1790 u43 43),(R Z6578 u101 101),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2678,(R Z7130 u28 28),Z2678,Z2678⟩,⟨(R u69 Z4340 69),(R (R Z7838 u101 101) u116 116),(R u69 Z4340 69),(R u69 Z4340 69)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5704 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1990 7),(R (R Z6769 u28 28) u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),(R (R Z7305 u77 77) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R u69 Z4644 69)⟩,⟨⟨(R Z1203 u20 20),(R (R Z5865 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2253,Z6864,Z2253,Z2253⟩,⟨Z3328,(R (R Z7502 u28 28) u85 85),Z3328,Z3328⟩,Z5044⟩,⟨⟨Z1461,(R Z6268 u77 77),Z1461,Z1461⟩,⟨Z2491,(R (R Z6982 u28 28) u70 70),Z2491,Z2491⟩,⟨Z3689,(R Z7699 u101 101),Z3689,Z3689⟩,(R (R Z5396 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5405,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z6288 u77 77) u116 116),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2499,(R (R (R Z6995 u28 28) u70 70) u101 101),Z2499,Z2499⟩,⟨Z3754,(R Z7719 u101 101),Z3754,Z3754⟩⟩,⟨⟨(R u12 Z547 12),Z5562,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1819,(R Z6596 u116 116),Z1819,Z1819⟩,⟨Z2735,Z7137,Z2735,Z2735⟩,⟨(R u69 Z4360 69),(R Z7849 u116 116),(R u69 Z4360 69),(R u69 Z4360 69)⟩⟩,⟨⟨(R u84 Z901 84),Z5715,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1997 7),(R Z6774 u77 77),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R (R Z7320 u77 77) u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R u69 Z4664 69)⟩,⟨⟨(R u84 Z1221 84),(R (R Z5871 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u12 Z2258 12),(R Z6869 u101 101),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3357,(R Z7511 u85 85),Z3357,Z3357⟩,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5437,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6368,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2560,(R Z7043 u28 28),Z2560,Z2560⟩,⟨(R u69 Z4080 69),(R (R Z7752 u28 28) u116 116),(R u69 Z4080 69),(R u69 Z4080 69)⟩⟩,⟨⟨(R Z621 u5 5),Z5601,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1835,Z6700,Z1835,Z1835⟩,⟨(R u126 Z2813 126),(R Z7184 u77 77),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R u69 Z4424 69)⟩,⟨⟨(R u84 Z1004 84),Z5771,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2073,Z6802,Z2073,Z2073⟩,⟨(R u121 Z3046 121),(R Z7367 u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R u69 Z4724 69)⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6020,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2294 u76 76),(R (R Z6895 u70 70) u101 101),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3441,Z7581,Z3441,Z3441⟩,Z5247⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5487 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1655 u94 94),(R Z6468 u85 85),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2620,(R Z7067 u77 77),Z2620,Z2620⟩,⟨(R u69 Z4212 69),(R Z7774 u116 116),(R u69 Z4212 69),(R u69 Z4212 69)⟩⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z5648,(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨(R Z1869 u116 116),Z6737,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7242 u101 101),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R u69 Z4500 69)⟩,⟨⟨(R Z1049 u5 5),Z5828,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6826 u85 85),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R Z3123 u116 116),(R Z7446 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩,Z4960⟩,⟨⟨Z1368,(R Z6092 u70 70),Z1368,Z1368⟩,⟨(R u126 Z2382 126),(R (R Z6925 u70 70) u77 77),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3517,Z7631,Z3517,Z3517⟩,(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u12 Z452 12),(R (R Z5508 u63 63) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1755,Z6532,Z1755,Z1755⟩,⟨(R Z2662 u116 116),Z7090,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R u69 Z4284 69),(R Z7810 u116 116),(R u69 Z4284 69),(R u69 Z4284 69)⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5692 u63 63) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6757,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z2927 u116 116),(R Z7285 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R u69 Z4572 69)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2228 107),(R Z6850 u101 101),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3303 126),(R Z7475 u101 101),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z5018⟩,⟨⟨Z1421,Z6224,Z1421,Z1421⟩,⟨Z2459,(R (R Z6959 u70 70) u85 85),Z2459,Z2459⟩,⟨Z3644,(R (R Z7673 u85 85) u101 101),Z3644,Z3644⟩,(R (R Z5362 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5410,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1554,Z6308,Z1554,Z1554⟩,⟨Z2503,(R (R Z7003 u70 70) u101 101),Z2503,Z2503⟩,⟨Z3824,(R Z7734 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u12 Z553 12),Z5575,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1823,Z6636,Z1823,Z1823⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7147,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R u69 Z4372 69)⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5736,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2036,(R Z6781 u85 85),Z2036,Z2036⟩,⟨(R u121 Z2960 121),(R Z7331 u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R u69 Z4680 69)⟩,⟨⟨Z1235,(R Z5968 u77 77),Z1235,Z1235⟩,⟨(R u12 Z2262 12),Z6874,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3376,(R Z7520 u116 116),Z3376,Z3376⟩,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨Z263,Z5447,Z263,Z263⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6412 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7053 u77 77),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R u69 Z4100 69),(R (R Z7756 u28 28) u101 101),(R u69 Z4100 69),(R u69 Z4100 69)⟩⟩,⟨⟨Z653,(R (R Z5631 u63 63) u127 127),Z653,Z653⟩,⟨Z1845,(R Z6714 u70 70),Z1845,Z1845⟩,⟨Z2821,(R Z7196 u101 101),Z2821,Z2821⟩,(R u69 Z4448 69)⟩,⟨⟨(R u84 Z1013 84),Z5776,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6811,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u121 Z3059 121),(R (R Z7383 u77 77) u101 101),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4923⟩,⟨⟨Z1317,(R (R Z6040 u70 70) u77 77),Z1317,Z1317⟩,⟨Z2310,(R Z6900 u70 70),Z2310,Z2310⟩,⟨Z3447,(R (R Z7591 u28 28) u101 101),Z3447,Z3447⟩,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5492,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1672 1),(R Z6480 u85 85),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,(R Z7072 u28 28),Z2626,Z2626⟩,⟨(R u69 Z4232 69),(R Z7782 u101 101),(R u69 Z4232 69),(R u69 Z4232 69)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5652 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1885,(R Z6742 u101 101),Z1885,Z1885⟩,⟨Z2885,(R Z7253 u28 28),Z2885,Z2885⟩,(R u69 Z4516 69)⟩,⟨⟨Z1082,(R (R Z5834 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2183,(R Z6833 u101 101),Z2183,Z2183⟩,⟨(R u126 Z3195 126),(R (R Z7451 u28 28) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4975⟩,⟨⟨Z1375,(R Z6164 u116 116),Z1375,Z1375⟩,⟨(R u126 Z2390 126),(R (R Z6934 u70 70) u85 85),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,(R (R Z7637 u85 85) u101 101),Z3524,Z3524⟩,Z5319⟩⟩,⟨⟨⟨Z465,Z5517,Z465,Z465⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6548 u28 28) u101 101),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2667,(R Z7109 u85 85),Z2667,Z2667⟩,⟨(R u69 Z4300 69),(R Z7822 u101 101),(R u69 Z4300 69),(R u69 Z4300 69)⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5696,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1973 u70 70) u101 101),Z6761,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u57 Z2939 57),(R (R Z7297 u28 28) u77 77),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R u69 (R Z4588 u63 63) 69) u127 127)⟩,⟨⟨(R u7 Z1146 7),Z5857,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2236 107),(R Z6854 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3315 u127 127),(R Z7481 u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩,Z5036⟩,⟨⟨Z1427,(R Z6240 u77 77),Z1427,Z1427⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6971 u70 70) u85 85),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3651,(R (R Z7677 u85 85) u101 101),Z3651,Z3651⟩,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5417 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1577 u63 63),Z6336,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2507,(R (R Z7022 u70 70) u101 101),Z2507,Z2507⟩,⟨(R u69 Z3914 69),(R Z7740 u28 28),(R u69 Z3914 69),(R u69 Z3914 69)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5580 u63 63) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1827,Z6652,Z1827,Z1827⟩,⟨(R (R Z2770 u85 85) u101 101),(R (R Z7161 u101 101) u116 116),(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,(R u69 Z4392 69)⟩,⟨⟨Z943,Z5744,Z943,Z943⟩,⟨Z2047,Z6786,Z2047,Z2047⟩,⟨(R u121 Z2964 121),(R (R (R Z7337 u77 77) u85 85) u101 101),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R u69 Z4696 69)⟩,⟨⟨(R u57 Z1253 57),(R Z5984 u85 85),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2271 107),(R Z6884 u70 70),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3385,(R Z7537 u116 116),Z3385,Z3385⟩,Z5215⟩⟩,⟨⟨⟨Z267,Z5454,Z267,Z267⟩,⟨Z1640,Z6432,Z1640,Z1640⟩,⟨Z2605,(R (R Z7058 u28 28) u77 77),Z2605,Z2605⟩,⟨(R u69 Z4116 69),(R Z7762 u28 28),(R u69 Z4116 69),(R u69 Z4116 69)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5636,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1851,(R (R Z6719 u70 70) u85 85),Z1851,Z1851⟩,⟨Z2838,(R Z7209 u101 101),Z2838,Z2838⟩,(R u69 Z4464 69)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5781,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6817,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7393 u77 77) u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,Z4939⟩,⟨⟨(R Z1337 u94 94),(R (R Z6056 u70 70) u85 85),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6917 u70 70) u77 77),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3472,Z7613,Z3472,Z3472⟩,Z5285⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5496,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1723,(R Z6496 u28 28),Z1723,Z1723⟩,⟨Z2633,(R Z7076 u101 101),Z2633,Z2633⟩,⟨(R u69 Z4248 69),(R Z7789 u116 116),(R u69 Z4248 69),(R u69 Z4248 69)⟩⟩,⟨⟨(R u7 Z720 7),Z5660,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1895 u5 5),(R Z6748 u77 77),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7263 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,(R u69 Z4536 69)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z5840,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨Z2188,(R Z6841 u28 28),Z2188,Z2188⟩,⟨(R u126 Z3201 126),Z7456,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4986⟩,⟨⟨Z1384,(R Z6188 u85 85),Z1384,Z1384⟩,⟨Z2401,(R (R Z6940 u70 70) u101 101),Z2401,Z2401⟩,⟨Z3550,(R (R Z7648 u28 28) u85 85),Z3550,Z3550⟩,(R (R Z5339 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z490 u66 66) u73 73) u76 76),Z5530,(R (R (R Z490 u66 66) u73 73) u76 76),(R (R (R Z490 u66 66) u73 73) u76 76)⟩,⟨Z1771,(R Z6568 u28 28),Z1771,Z1771⟩,⟨Z2672,Z7119,Z2672,Z2672⟩,⟨(R u69 Z4316 69),(R Z7828 u116 116),(R u69 Z4316 69),(R u69 Z4316 69)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5701 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),(R Z6766 u77 77),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R (R Z7301 u77 77) u101 101),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4633⟩,⟨⟨Z1196,(R (R Z5861 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u107 Z2240 107),Z6859,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3321,(R Z7489 u85 85),Z3321,Z3321⟩,Z5040⟩,⟨⟨(R u84 Z1438 84),(R (R Z6256 u28 28) u77 77),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2487,(R (R (R Z6976 u70 70) u85 85) u101 101),Z2487,Z2487⟩,⟨Z3666,(R (R Z7691 u28 28) u101 101),Z3666,Z3666⟩,(R (R Z5381 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5425,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1600 u79 79) u87 87),Z6352,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u121 Z2535 121),(R (R Z7034 u70 70) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R u69 Z4064 69),(R (R Z7746 u28 28) u116 116),(R u69 Z4064 69),(R u69 Z4064 69)⟩⟩,⟨⟨Z603,(R (R Z5585 u63 63) u127 127),Z603,Z603⟩,⟨Z1831,(R (R Z6668 u101 101) u116 116),Z1831,Z1831⟩,⟨(R u126 Z2806 126),(R (R Z7176 u77 77) u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R u69 Z4408 69)⟩,⟨⟨(R u84 Z998 84),(R (R Z5752 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2055,(R Z6791 u116 116),Z2055,Z2055⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7356 u28 28) u77 77) u101 101),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4709⟩,⟨⟨(R u121 Z1274 121),Z6004,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2279,(R (R Z6891 u28 28) u70 70),Z2279,Z2279⟩,⟨Z3413,(R Z7567 u85 85),Z3413,Z3413⟩,Z5224⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5467,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1651,Z6448,Z1651,Z1651⟩,⟨Z2611,(R (R Z7062 u77 77) u101 101),Z2611,Z2611⟩,⟨Z4197,Z7769,Z4197,Z4197⟩⟩,⟨⟨Z691,(R (R Z5642 u63 63) u127 127),Z691,Z691⟩,⟨Z1862,(R Z6727 u70 70),Z1862,Z1862⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7229 u85 85),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R u69 Z4484 69)⟩,⟨⟨Z1041,Z5786,Z1041,Z1041⟩,⟨Z2151,(R Z6822 u85 85),Z2151,Z2151⟩,⟨(R Z3118 u116 116),(R (R Z7428 u85 85) u101 101),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4949⟩,⟨⟨Z1352,(R Z6076 u70 70),Z1352,Z1352⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z6921 u70 70) u77 77),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3500,(R Z7620 u101 101),Z3500,Z3500⟩,Z5296⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5502 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1734,Z6516,Z1734,Z1734⟩,⟨Z2658,(R Z7080 u116 116),Z2658,Z2658⟩,⟨(R u69 Z4264 69),Z7798,(R u69 Z4264 69),(R u69 Z4264 69)⟩⟩,⟨⟨Z758,(R (R Z5671 u63 63) u127 127),Z758,Z758⟩,⟨Z1928,Z6753,Z1928,Z1928⟩,⟨Z2920,(R Z7279 u101 101),Z2920,Z2920⟩,(R (R u69 (R Z4552 u63 63) 69) u127 127)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),Z5848,(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨(R u107 Z2222 107),(R (R Z6846 u28 28) u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3207 126),Z7463,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z1390,Z6208,Z1390,Z1390⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z6949 u28 28) u70 70),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3611,(R Z7659 u85 85),Z3611,Z3611⟩,Z5353⟩⟩,⟨⟨⟨(R u12 Z496 12),Z5535,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1791 u43 43),(R Z6580 u101 101),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2680,(R (R Z7131 u28 28) u101 101),Z2680,Z2680⟩,⟨(R u69 Z4344 69),(R (R Z7840 u101 101) u116 116),(R u69 Z4344 69),(R u69 Z4344 69)⟩⟩,⟨⟨(R u1 Z827 1),Z5705,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1992 7),(R Z6770 u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),(R (R Z7308 u77 77) u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R u69 (R Z4648 u63 63) 69) u127 127)⟩,⟨⟨(R Z1205 u20 20),Z5866,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2254,Z6865,Z2254,Z2254⟩,⟨Z3351,(R Z7503 u85 85),Z3351,Z3351⟩,Z5045⟩,⟨⟨Z1464,(R (R Z6272 u77 77) u101 101),Z1464,Z1464⟩,⟨Z2493,(R Z6983 u70 70),Z2493,Z2493⟩,⟨Z3691,(R Z7706 u101 101),Z3691,Z3691⟩,Z5399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25191 ok25191)
