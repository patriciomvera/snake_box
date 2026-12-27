import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s18917 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819749695819005996) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 1008926169741606996) (lf 24741897609229) (lf 24741897609229)) (lf 16711950551) (lf 3244331)) (node (node (lf 2214731785) (lf 900818887158333492) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 6493929528659879837704) (lf 1499191) (lf 1499191)) (lf 15772475619) (lf 3457393)) (node (node (lf 10805780629) (lf 8855446061760190873654) (lf 10805780629) (lf 10805780629)) (node (lf 7121298999747529801888) (lf 12349374500) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 62129856716849) (lf 8855247886883911794712)) (node (node (lf 15235080355) (lf 8855419045659984740416) (lf 15235080355) (lf 15235080355)) (lf 13490512009) (lf 16040845503) (lf 8412526031313100505116))) (node (node (node (lf 872488965) (lf 94563637755948) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 1117024657037197396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 122610245001371) (lf 3359031)) (node (node (lf 12013723795) (lf 1080962874132299828) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 7453205258689818394636) (lf 106115288719541) (lf 106115288719541)) (lf 61029808136231) (lf 83567984181255)) (node (node (lf 1286173) (lf 123151745384506) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 13557497930) (lf 15235342531) (lf 15235342531)) (lf 679987) (lf 7896071238244798824472)) (node (node (lf 15369347237) (lf 981894675970031688) (lf 15369347237) (lf 15369347237)) (lf 5436448843) (lf 3162371) (lf 1035913683047759900))) (node (node (node (lf 11074183301) (lf 8855401020266358947884) (lf 11074183301) (lf 11074183301)) (node (lf 11216124826914795126800) (lf 9150639028225121796196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1826911) (lf 3178821)) (node (node (lf 99516071190675) (lf 864791189650931766) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622809) (lf 891813891221798932) (lf 16711622809) (lf 16711622809)) (lf 61030076604459) (lf 126450682920971)) (node (node (lf 1826977) (lf 1117012562409111610) (lf 1826977) (lf 1826977)) (lf 125357748953282) (lf 2023543) (lf 1080947480969445400)) (node (node (lf 127005875298467) (lf 125351037141068) (lf 127005875298467) (lf 127005875298467)) (lf 62127843418185) (lf 3326217) (lf 1026906483658948636))) (node (node (node (lf 106507) (lf 9150404814656219037748) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 16443031590) (lf 12282388643) (lf 12282388643)) (lf 15101321425) (lf 3318163)) (node (node (lf 118209782161559) (lf 981884780365381686) (lf 118209782161559) (lf 118209782161559)) (node (lf 35738356211759) (lf 114359276273686) (lf 35738356211759) (lf 35738356211759)) (lf 16175177901) (lf 8633778871607937433624)) (node (node (lf 12953329821) (lf 1053947873035124800) (lf 12953329821) (lf 12953329821)) (lf 127008023060679) (lf 16577650871) (lf 8855473066865280729112)) (node (node (lf 101166882259080) (lf 1117012562409111628) (lf 101166882259080) (lf 101166882259080)) (lf 14698569923) (lf 3277083) (lf 9150566931048665137180)))) (node (node (node (node (lf 548875) (lf 94563100737580) (lf 548875) (lf 548875)) (node (lf 1351104630041640972) (lf 1080983764853276756) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 15101141145) (lf 3440941)) (node (node (lf 5436088337) (lf 981883680853688372) (lf 5436088337) (lf 5436088337)) (node (lf 65424633159703) (lf 7453205256490795139080) (lf 65424633159703) (lf 65424633159703)) (lf 15772442787) (lf 3252619)) (node (node (lf 101715631349897) (lf 105558217064506) (lf 101715631349897) (lf 101715631349897)) (node (lf 9445602264933327044768) (lf 107763280150566) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 132507192107217) (lf 7896026202248525037592)) (node (node (lf 1351717) (lf 8855464081656258527296) (lf 1351717) (lf 1351717)) (lf 14027399305) (lf 140753462083774) (lf 819740899189112860))) (node (node (node (lf 1409392645) (lf 1026915279751970860) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 8486529212276024311894) (lf 4228259887) (lf 4228259887)) (lf 120410617757850) (lf 3359035)) (node (node (lf 1220629) (lf 9150566944242804670516) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 882806691430170636) (lf 106115288719513) (lf 106115288719513)) (lf 131407143526599) (lf 85767544340491)) (node (node (lf 18143888187405) (lf 131948912148538) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 107764890763326) (lf 1613893) (lf 1613893)) (lf 2007251) (lf 8486367048604578218008)) (node (node (lf 125906229502117) (lf 1053952271081701448) (lf 125906229502117) (lf 125906229502117)) (lf 5167947789) (lf 3293443) (lf 8043645193033766928412))) (node (node (node (lf 188423) (lf 8412724198492798189612) (lf 188423) (lf 188423)) (node (lf 131954281685164) (lf 134702523580428) (lf 131954281685164) (lf 131954281685164)) (lf 15101321435) (lf 3227975)) (node (node (lf 99516339626117) (lf 8265042165009354391606) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414164371814629402) (lf 111060607123476) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 131407546245323) (lf 117653516222475)) (node (node (lf 1564823) (lf 1053967664244621370) (lf 1564823) (lf 1564823)) (lf 125357547602052) (lf 7986798679) (lf 1026904284635758616)) (node (node (lf 11208532105) (lf 136347495596108) (lf 11208532105) (lf 11208532105)) (lf 131956429430984) (lf 3244303) (lf 1116978477548535836))) (node (node (node (lf 1155085) (lf 981883680853540916) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 2007224) (lf 29140480991253) (lf 29140480991253)) (lf 1153045214564843680) (lf 3424613)) (node (node (lf 13745439023113) (lf 1053942375477051446) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 12349292570) (lf 1581247) (lf 1581247)) (lf 62129856929895) (lf 774702702684110872)) (node (node (lf 106113677893785) (lf 981890277923520576) (lf 106113677893785) (lf 106113677893785)) (lf 1035945575462789314) (lf 25233924214) (lf 774704903452196892)) (node (node (lf 58827831861283) (lf 1080987063388209228) (lf 58827831861283) (lf 58827831861283)) (lf 5704933397) (lf 3277089) (lf 8634103132980131954716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053936877918699564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 1053965465221333076) (lf 95119232770189) (lf 95119232770189)) (lf 136354475983000) (lf 3244337)) (node (node (lf 5570207763) (lf 1053941275965358132) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 909828288926007304) (lf 101717107957911) (lf 101717107957911)) (lf 195719848542244) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 1008911876090232890) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5570601027) (lf 12349423658) (lf 5570601027) (lf 5570601027)) (lf 1153054011731837136) (lf 83568521330712)) (node (node (lf 10773132750418740527108) (lf 981894675969966152) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 99739700883462732043010058) (lf 2105569) (lf 8412535038512355262492))) (node (node (node (lf 4630814725) (lf 1116987273641558060) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 8855446081551400173658) (lf 7449468971) (lf 7449468971)) (lf 745501) (lf 3244351)) (node (node (lf 29139004497941) (lf 100061195747382) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526453) (lf 108861046964236) (lf 12953526453) (lf 12953526453)) (lf 135805189808295) (lf 100060658843659)) (node (node (lf 720662262378037388) (lf 123151745450042) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412161093) (lf 111063962566726) (lf 46734412161093) (lf 46734412161093)) (lf 2023603) (lf 8412616101106624823320)) (node (node (lf 1368103) (lf 8486484168583169130568) (lf 1368103) (lf 1368103)) (lf 7449747535) (lf 3482023) (lf 8855301932278463594524))) (node (node (node (lf 9739988966106397196292) (lf 7379517383576880857140) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3557187619) (lf 16442884116) (lf 3557187619) (lf 3557187619)) (lf 1843423) (lf 3178833)) (node (node (lf 810733704834072708) (lf 981884780365316150) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559197) (lf 90170020102166) (lf 12953559197) (lf 12953559197)) (lf 1071986469458690218) (lf 1080989262411497483)) (node (node (lf 1318945) (lf 900825483691229248) (lf 1318945) (lf 1318945)) (lf 56630687899719) (lf 16712130791) (lf 1116976278525345816)) (node (node (lf 11879620745) (lf 1053959967663112268) (lf 11879620745) (lf 11879620745)) (lf 5839167571) (lf 3277077) (lf 1026906483659014172))) (node (node (node (lf 94568470126724) (lf 864790089602433076) (lf 94568470126724) (lf 94568470126724)) (node (lf 101716973740181) (lf 16443326538) (lf 101716973740181) (lf 101716973740181)) (lf 6778806339) (lf 3408231)) (node (node (lf 1261021641035644936) (lf 8486466144289054965814) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 175926223028272) (lf 909828290536620064) (lf 175926223028272) (lf 175926223028272)) (lf 61030076833871) (lf 9150359763266782461976)) (node (node (lf 2617548835) (lf 1053947873035190336) (lf 2617548835) (lf 2617548835)) (lf 44535120453701) (lf 2105589) (lf 8486276978811053899804)) (node (node (lf 11544125602) (lf 1080990361923141708) (lf 11544125602) (lf 11544125602)) (lf 52232641372183) (lf 3309861) (lf 810742496027377708)))) (node (node (node (node (lf 1335443) (lf 900814488574951468) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 1080989262411497556) (lf 130303739076749) (lf 130303739076749)) (lf 6376087627) (lf 3391797)) (node (node (lf 10134659219) (lf 1008905279020630068) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 111059801817096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1099008066820260004) (lf 3187075)) (node (node (lf 10404368996933625331722) (lf 981894675969933370) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14161584323) (lf 12752191550) (lf 14161584323) (lf 14161584323)) (lf 1153054011597390000) (lf 1080947480969297944)) (node (node (lf 12148056227) (lf 1053952271081635912) (lf 12148056227) (lf 12148056227)) (lf 15705260235) (lf 17249018049) (lf 85767544586268))) (node (node (node (lf 13221568645) (lf 1026915279752036396) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446959) (lf 9150639022727563657306) (lf 62126769446959) (lf 62126769446959)) (lf 696397) (lf 3440961)) (node (node (lf 46732801155093) (lf 1026920777309962294) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 828744804740546580) (lf 16711622837) (lf 16711622837)) (lf 1108012517094375590) (lf 5637619723)) (node (node (lf 846764701413179532) (lf 131948912214074) (lf 846764701413179532) (lf 846764701413179532)) (lf 55531042021381) (lf 1108019663920054450) (lf 981868287690899480)) (node (node (lf 10847144907794593103878) (lf 9150611991234194735176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7449731143) (lf 3178761) (lf 85767544733724))) (node (node (node (lf 9740205143287027277830) (lf 8043600170231632674868) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3691405331) (lf 16442982432) (lf 3691405331) (lf 3691405331)) (lf 1827031) (lf 3342675)) (node (node (lf 10256632912558071889926) (lf 1053942375476985910) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 864795044384964764) (lf 12349259798) (lf 864795044384964764) (lf 864795044384964764)) (lf 16175177963) (lf 702645109854011416)) (node (node (lf 10625612834976674545680) (lf 981890277923455040) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 98531217785703672605851654) (lf 2023639) (lf 8412697165899917639704)) (node (node (lf 101166882275492) (lf 1026940568519524428) (lf 101166882275492) (lf 101166882275492)) (lf 5839151123) (lf 3326231) (lf 1116978477548601372))) (node (node (node (lf 1140957193) (lf 8265006135112823734324) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 7453115184498247565320) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15504023779) (lf 3441003)) (node (node (lf 10268893333) (lf 8486484158687564480566) (lf 10268893333) (lf 10268893333)) (node (lf 106115691389105) (lf 111061412429856) (lf 106115691389105) (lf 106115691389105)) (lf 16175194343) (lf 810731501447970840)) (node (node (lf 11208532131) (lf 8412679173491640680512) (lf 11208532131) (lf 11208532131)) (lf 114912455614661) (lf 2007229) (lf 810733699934355484)) (node (node (lf 15704875170) (lf 1035945568885194836) (lf 15704875170) (lf 15704875170)) (lf 14967038103) (lf 3309863) (lf 8855247897879028072492))))) (node (node (node (node (node (lf 286725) (lf 8043600165833586163756) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 1026940568519524436) (lf 26941055082509) (lf 26941055082509)) (lf 15101255833) (lf 3260715)) (node (node (lf 3288473609) (lf 8412616116499787612212) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680295) (lf 828744803935240200) (lf 34638307680295) (lf 34638307680295)) (lf 15504007363) (lf 3482023)) (node (node (lf 101715094446217) (lf 8855464076158700388406) (lf 101715094446217) (lf 101715094446217)) (node (lf 9445602264933595545776) (lf 108862657576996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 202317723713616) (lf 9150395792063801491480)) (node (node (lf 12013887651) (lf 9150566950839874437184) (lf 12013887651) (lf 12013887651)) (lf 14027399365) (lf 140753999085790) (lf 8633886960198017777692))) (node (node (node (lf 1409359877) (lf 963864884029259820) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 8486484176279750525014) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 122060489244874) (lf 3408183)) (node (node (lf 14161207443) (lf 1116991671688134708) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 90169349013516) (lf 12416639157) (lf 12416639157)) (lf 13208400242012121219142) (lf 83567984181259)) (node (node (lf 18143888236557) (lf 125351037075514) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 13960151120) (lf 14161633475) (lf 14161633475)) (lf 1666396739890462770) (lf 8043645190834743672856)) (node (node (lf 12148056197) (lf 1008916274136907848) (lf 12148056197) (lf 12148056197)) (lf 44535388921869) (lf 3195139) (lf 1080949679992553500))) (node (node (node (lf 13221666949) (lf 8265123224305089069100) (lf 13221666949) (lf 13221666949)) (node (lf 12953460909) (lf 1103472077786349576) (lf 12953460909) (lf 12953460909)) (lf 1576312652513886286) (lf 3227973)) (node (node (lf 99516339626131) (lf 7896071254737473241142) (lf 99516339626131) (lf 99516339626131)) (node (lf 9150449853405433594008) (lf 12349243412) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1630363545429098570) (lf 131948912148491)) (node (node (lf 1269911) (lf 1026943867054456890) (lf 1269911) (lf 1269911)) (lf 109964384813188) (lf 8121147495) (lf 1116976278525280280)) (node (node (lf 126456052375714) (lf 126450682986572) (lf 126456052375714) (lf 126456052375714)) (lf 101553310987325458780586000) (lf 3195149) (lf 1035913683047907356))) (node (node (node (lf 221195) (lf 864790088797077556) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 16443064362) (lf 12282388627) (lf 12282388627)) (lf 15101321377) (lf 3342687)) (node (node (lf 963870386017198226) (lf 1008906378532257846) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1432179320012849198) (lf 122055857782806) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 15906676909) (lf 8855139800492854706200)) (node (node (lf 15100813469) (lf 1080969471202000960) (lf 15100813469) (lf 15100813469)) (lf 127008023044291) (lf 2039929) (lf 9150638986443679940632)) (node (node (lf 1400875) (lf 1026943867054456908) (lf 1400875) (lf 1400875)) (lf 14698569875) (lf 3178785) (lf 8412724189696705167388)))) (node (node (node (node (lf 286739) (lf 94563637608492) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 1117012562409111636) (lf 97318390292645) (lf 97318390292645)) (lf 16711950489) (lf 3457325)) (node (node (lf 5436219409) (lf 1008905279020564532) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 87970057289736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 8634112179769926238370) (lf 3375481)) (node (node (lf 10805780617) (lf 105558753935418) (lf 10805780617) (lf 10805780617)) (node (lf 9445602263833815416992) (lf 108862791794726) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 132507191877809) (lf 8264961083723387158552)) (node (node (lf 55528894275619) (lf 8855491103254022799424) (lf 55528894275619) (lf 55528894275619)) (lf 936859236700815496) (lf 135255903944894) (lf 819740899725983772))) (node (node (node (lf 2483134469) (lf 1035922479140929580) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 8412724223781565628506) (lf 7449485359) (lf 7449485359)) (lf 794715) (lf 3391803)) (node (node (lf 29138736029715) (lf 8634112153373526245428) (lf 29138736029715) (lf 29138736029715)) (node (lf 136902151184567) (lf 891813890684928012) (lf 136902151184567) (lf 136902151184567)) (lf 127008828350631) (lf 1053936877918584843)) (node (node (lf 2214830101) (lf 136347495530554) (lf 2214830101) (lf 2214830101)) (node (lf 55530236715075) (lf 108864805060676) (lf 55530236715075) (lf 55530236715075)) (lf 2007219) (lf 900803493458673688)) (node (node (lf 125905692565637) (lf 1080973869248577608) (lf 125905692565637) (lf 125905692565637)) (lf 5436465227) (lf 3318163) (lf 8265006121918684200988))) (node (node (node (lf 319495) (lf 8855446056262632734764) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 16442818572) (lf 1466419) (lf 1466419)) (lf 15101321435) (lf 3293511)) (node (node (lf 702645114753925252) (lf 8633977046484216512566) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1414162721943142426) (lf 122055723565076) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131407411962059) (lf 119852807913483)) (node (node (lf 1826967) (lf 1080989262411497530) (lf 1826967) (lf 1826967)) (lf 125357748953220) (lf 7986798647) (lf 1035911484024717336)) (node (node (lf 12416589991) (lf 981902372551442508) (lf 12416589991) (lf 12416589991)) (lf 16107839688) (lf 3293455) (lf 963856087936303132))) (node (node (node (lf 80999653353768227677749252) (lf 1035926877187293236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 169328347856932) (lf 16443228222) (lf 169328347856932) (lf 169328347856932)) (lf 1859683) (lf 3457381)) (node (node (lf 18143619768329) (lf 1080963973643927606) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564855) (lf 108861986488346) (lf 1564855) (lf 1564855)) (lf 62129856929871) (lf 7084324427007554584600)) (node (node (lf 123705863938201) (lf 1008911876090396736) (lf 123705863938201) (lf 123705863938201)) (lf 126458200129735) (lf 3080313) (lf 7895981168451274506268)) (node (node (lf 90067113590792198824411146) (lf 1117015860944044108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 5704818709) (lf 3195173) (lf 8855473069064303984668)))) (node (node (node (node (lf 1204357) (lf 864785692092792876) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1080987063388209236) (lf 97318390243469) (lf 97318390243469)) (lf 136353804779672) (lf 3260721)) (node (node (lf 1812127763) (lf 1080962874132234292) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 12349145096) (lf 105015777091751) (lf 105015777091751)) (lf 125909316706469) (lf 3473785)) (node (node (lf 1269787) (lf 1026926274868150330) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 107763548586026) (lf 5033746499) (lf 5033746499)) (lf 1153054011731837104) (lf 981868287690752024)) (node (node (lf 10773348927599370608674) (lf 1008916274136842312) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 129207314768067) (lf 2105537) (lf 8486322014807327686684))) (node (node (node (lf 9463472261) (lf 963864884029325356) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 8855464095949909688410) (lf 4228243495) (lf 4228243495)) (lf 794709) (lf 3350935)) (node (node (lf 46731190542357) (lf 963870381587251254) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288703129) (lf 111060070252556) (lf 106115288703129) (lf 106115288703129)) (lf 1108016365720846534) (lf 100061195714571)) (node (node (lf 846764701413228692) (lf 125351037141050) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 55530505183301) (lf 114362497499206) (lf 55530505183301) (lf 55530505183301)) (lf 1859795) (lf 8633977029991542095896)) (node (node (lf 56628540137507) (lf 8634058121173113978952) (lf 56628540137507) (lf 56628540137507)) (lf 5302214727) (lf 3514795) (lf 900805692481929244))) (node (node (node (lf 79791760533807327459983364) (lf 819754093328646196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3557187603) (lf 1103496267982045206) (lf 3557187603) (lf 3557187603)) (lf 14967070935) (lf 3244369)) (node (node (lf 810733705035423876) (lf 1008906378532192310) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12685058221) (lf 882806692101259286) (lf 12685058221) (lf 12685058221)) (lf 1071986469458493610) (lf 1080992560946429963)) (node (node (lf 35736342732825) (lf 900825484228100160) (lf 35736342732825) (lf 35736342732825)) (lf 56630687883331) (lf 16712130775) (lf 8043744270026546003992)) (node (node (lf 12416491657) (lf 1080981565829988428) (lf 12416491657) (lf 12416491657)) (lf 6107603027) (lf 3162391) (lf 1035913683047972892))) (node (node (node (lf 10470137988) (lf 864790090139303988) (lf 10470137988) (lf 10470137988)) (node (lf 99517816152213) (lf 16443375696) (lf 99517816152213) (lf 99517816152213)) (lf 7181492323) (lf 3457383)) (node (node (lf 1261025489527685128) (lf 8855401025763917086774) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 175926223028256) (lf 12349341728) (lf 175926223028256) (lf 175926223028256)) (lf 61030076833839) (lf 810731499703140376)) (node (node (lf 2885984291) (lf 1080969471202066496) (lf 2885984291) (lf 2885984291)) (lf 40136939708425) (lf 2105581) (lf 8633850931400998748188)) (node (node (lf 128654404575394) (lf 1117019159478976588) (lf 128654404575394) (lf 128654404575394)) (lf 12618104422856248672326) (lf 3162407) (lf 810742496564248620)))) (node (node (node (node (lf 1597587) (lf 900814489111822380) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 1117018059967332436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6107586635) (lf 3424565)) (node (node (lf 10403094675) (lf 1026919677798547508) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 114358336749576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1099004218327990436) (lf 3219847)) (node (node (lf 10537361555) (lf 5637767226) (lf 10537361555) (lf 10537361555)) (node (lf 15235326147) (lf 13154844740) (lf 15235326147) (lf 15235326147)) (lf 974947) (lf 1116976278525132824)) (node (node (lf 15369281699) (lf 1080973869248512072) (lf 15369281699) (lf 15369281699)) (lf 128657491845314) (lf 17248952545) (lf 981870486714007580))) (node (node (node (lf 10000375941) (lf 1035922479140995116) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446957) (lf 9150666044325327929434) (lf 62126769446957) (lf 62126769446957)) (lf 696349) (lf 3473729)) (node (node (lf 46732801187861) (lf 1080963973643714614) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614280857) (lf 82473304375316) (lf 136901614280857) (lf 136901614280857)) (lf 1108016365720617126) (lf 105558753935371)) (node (node (lf 1319067) (lf 1080981565829988410) (lf 1319067) (lf 1319067)) (lf 97926090784102505085681668) (lf 2040053) (lf 1026904284635693080)) (node (node (lf 12282290339) (lf 117653516222540) (lf 12282290339) (lf 12282290339)) (lf 7449862223) (lf 3211529) (lf 963856087936237596))) (node (node (node (lf 13490004101) (lf 8264961099116549947444) (lf 13490004101) (lf 13490004101)) (node (lf 12282405043) (lf 1103489671851704356) (lf 12282405043) (lf 12282405043)) (lf 1843297) (lf 3391829)) (node (node (lf 10256777027746147745798) (lf 1080963973643862070) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564735) (lf 107762206408726) (lf 1564735) (lf 1564735)) (lf 15906726117) (lf 702645110390882328)) (node (node (lf 10625756950164750401552) (lf 1008911876090331200) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 98531217821735768159698950) (lf 2023607) (lf 8486484142194890063896)) (node (node (lf 96768164659336) (lf 1035947767908483148) (lf 96768164659336) (lf 96768164659336)) (lf 102157552558725185994768402) (lf 3490073) (lf 8043744272225569259548))) (node (node (node (lf 2214731789) (lf 8486367063997741006900) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 6493920521460625080328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15772459235) (lf 3457387)) (node (node (lf 10268893321) (lf 8634058111277509328950) (lf 10268893321) (lf 10268893321)) (node (lf 141300197744825) (lf 122056528871456) (lf 141300197744825) (lf 141300197744825)) (lf 16040943847) (lf 8412526029114077249560)) (node (node (lf 11476967587) (lf 8486466149786613104704) (lf 11476967587) (lf 11476967587)) (lf 13490512069) (lf 1941693) (lf 810733700471226396)) (node (node (lf 1417261) (lf 1053959967663112276) (lf 1417261) (lf 1417261)) (lf 14430036119) (lf 3326247) (lf 9150395803058917769260))))) (node (node (node (node (node (lf 548869) (lf 8855256905078282829868) (lf 548869) (lf 548869)) (node (lf 1351106279510458404) (lf 1035947767908483156) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14430052505) (lf 3309867)) (node (node (lf 5435957257) (lf 98961684267060) (lf 5435957257) (lf 5435957257)) (node (lf 30239992635415) (lf 82472499068936) (lf 30239992635415) (lf 30239992635415)) (lf 15504007331) (lf 3359091)) (node (node (lf 10268876937) (lf 9150611981338590085174) (lf 10268876937) (lf 10268876937)) (node (lf 9445602264933595545760) (lf 122056797306916) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 202317723713584) (lf 819738700165857304)) (node (node (lf 15235113123) (lf 8486511185782886891584) (lf 15235113123) (lf 15235113123)) (lf 114912455598217) (lf 140753999085758) (lf 8855247889082935050268))) (node (node (node (lf 2483101701) (lf 981879282807177260) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 8634058128869695373398) (lf 3288719403) (lf 3288719403)) (lf 122060489244826) (lf 3424567)) (node (node (lf 14161240211) (lf 8043744285419708792884) (lf 14161240211) (lf 14161240211)) (node (lf 101717107974297) (lf 93467883945996) (lf 101717107974297) (lf 101717107974297)) (lf 13208400242012121219110) (lf 83568521052171)) (node (node (lf 2214830107) (lf 126450682921018) (lf 2214830107) (lf 2214830107)) (node (lf 15235375299) (lf 14899675230) (lf 15235375299) (lf 15235375299)) (lf 2023669) (lf 8265006119719660945432)) (node (node (lf 15369412773) (lf 1026930672914825288) (lf 15369412773) (lf 15369412773)) (lf 5167996997) (lf 3227907) (lf 864776895462899740))) (node (node (node (lf 13221798021) (lf 8855419034664868462636) (lf 13221798021) (lf 13221798021)) (node (lf 16174686381) (lf 1103489669972656136) (lf 16174686381) (lf 16174686381)) (lf 1576312652513853518) (lf 3162439)) (node (node (lf 99516339658901) (lf 900819986133090358) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576050203) (lf 107762072190996) (lf 34638576050203) (lf 34638576050203)) (lf 1630363545429098538) (lf 136347495530507)) (node (node (lf 1564827) (lf 1080987063388209210) (lf 1564827) (lf 1564827)) (lf 1026930679425286276) (lf 8121147479) (lf 963853888913047576)) (node (node (lf 11879637157) (lf 128649974677580) (lf 11879637157) (lf 11879637157)) (lf 101553901350691461298454544) (lf 3162383) (lf 1053928081825824796))) (node (node (node (lf 352267) (lf 98961147248692) (lf 352267) (lf 352267)) (node (lf 819754100241744018) (lf 1103496269726875696) (lf 819754100241744018) (lf 819754100241744018)) (lf 17248821457) (lf 3375461)) (node (node (lf 1253401) (lf 1026920777310175286) (lf 1253401) (lf 1253401)) (node (lf 12953575607) (lf 93468823470106) (lf 12953575607) (lf 12953575607)) (lf 1080994218402152620) (lf 9150287705672744402968)) (node (node (lf 12953329817) (lf 1116998268757835840) (lf 12953329817) (lf 12953329817)) (lf 117661167575234) (lf 25233924214) (lf 6641602571436743295004)) (node (node (lf 58827831877675) (lf 1035951066443415628) (lf 58827831877675) (lf 58827831877675)) (lf 981902380672499858) (lf 3211553) (lf 8486511165991677591580)))) (node (node (node (node (lf 548883) (lf 981879282807029804) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 1026943867054456916) (lf 97318390292621) (lf 97318390292621)) (lf 136354475983048) (lf 3178801)) (node (node (lf 1204243) (lf 1026919677798481972) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 91268592222216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1876069) (lf 3408249)) (node (node (lf 12416458905) (lf 963875879145439290) (lf 12416458905) (lf 12416458905)) (node (lf 4765294659) (lf 96768432144426) (lf 4765294659) (lf 4765294659)) (lf 132507057660081) (lf 8412535036313332006936)) (node (node (lf 55528894341157) (lf 109956800544840) (lf 55528894341157) (lf 55528894341157)) (lf 1663051) (lf 2105593) (lf 8043600157037493141532))) (node (node (node (lf 2483200005) (lf 1053936877918847020) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 8486511200076538052698) (lf 3154468903) (lf 3154468903)) (lf 745557) (lf 3440955)) (node (node (lf 46730922074131) (lf 900819985864540214) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416639129) (lf 12349177868) (lf 12416639129) (lf 12416639129)) (lf 135805726941383) (lf 98961147199499)) (node (node (lf 88521223397525) (lf 117653516222522) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505150531) (lf 114362363281476) (lf 55530505150531) (lf 55530505150531)) (lf 2023651) (lf 900803493995544600)) (node (node (lf 125906229436549) (lf 1117002666804412488) (lf 125906229436549) (lf 125906229436549)) (lf 5436465223) (lf 3326211) (lf 8412580074508629049372))) (node (node (node (lf 581639) (lf 8634103141776224976940) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 134702523645972) (lf 3691421747) (lf 3691421747)) (lf 15101321431) (lf 3342663)) (node (node (lf 810733705035423890) (lf 100061195894838) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953559221) (lf 828750302432985110) (lf 12953559221) (lf 12953559221)) (lf 131407411765419) (lf 126450682986507)) (node (node (lf 1827007) (lf 1053968763756265530) (lf 1827007) (lf 1827007)) (lf 1630279) (lf 7986667575) (lf 1053925882802634776)) (node (node (lf 12416508041) (lf 1026938369496236108) (lf 12416508041) (lf 12416508041)) (lf 16107962577) (lf 3326223) (lf 981870486714220572))) (node (node (node (lf 81000833945388945089052676) (lf 1080962874132086836) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 169328347856916) (lf 16443277380) (lf 169328347856916) (lf 169328347856916)) (lf 6913040483) (lf 3539301)) (node (node (lf 18143619751945) (lf 8043744286519220420662) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 882806692772347936) (lf 1581121) (lf 1581121)) (lf 62129856929839) (lf 774702703892070424)) (node (node (lf 123708011454621) (lf 1026926274868314176) (lf 123708011454621) (lf 123708011454621)) (lf 126458200121538) (lf 16712130745) (lf 8043555121041219354652)) (node (node (lf 90068884478223274941366282) (lf 1035953265466703948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1531270608053633044) (lf 3227941) (lf 8855491083462813499420)))) (node (node (node (node (lf 1335429) (lf 7896071249239915102252) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 1117015860944044116) (lf 130304007577741) (lf 130304007577741)) (lf 136354475868312) (lf 3309873)) (node (node (lf 5570224147) (lf 963869282075836468) (lf 5570224147) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 107761266884616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 130307497435301) (lf 3506553)) (node (node (lf 50031738724379) (lf 109956263641146) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 12349472816) (lf 13356277955) (lf 13356277955)) (lf 1085498367919390896) (lf 1026904284635545624)) (node (node (lf 10773348923200854310916) (lf 1026930672914759752) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14631395522) (lf 17249018097) (lf 8855256896282189807644))) (node (node (node (lf 10000343173) (lf 981879282807242796) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 9150612001129799385178) (lf 7449468967) (lf 7449468967)) (lf 794701) (lf 3375425)) (node (node (lf 29138736029701) (lf 981884780365168694) (lf 29138736029701) (lf 29138736029701)) (node (lf 136902151184565) (lf 122055186694156) (lf 136902151184565) (lf 136902151184565)) (lf 1108016365720846502) (lf 5100748811)) (node (node (lf 846764701413228684) (lf 126450682986554) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 55531042054213) (lf 122059079008326) (lf 55531042054213) (lf 55531042054213)) (lf 1859763) (lf 83568521478168)) (node (node (lf 56628540203047) (lf 9150566955237920948296) (lf 56628540203047) (lf 56628540203047)) (lf 7449731147) (lf 3547567) (lf 900805693018800156))) (node (node (node (lf 9740205138888510980100) (lf 819754093865517108) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959873587) (lf 16442900502) (lf 3959873587) (lf 3959873587)) (lf 14967070935) (lf 3342673)) (node (node (lf 47830433718291) (lf 1026920777310109750) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685058205) (lf 891813891356016662) (lf 12685058205) (lf 12685058205)) (lf 1062978719843958954) (lf 6346382606463792283672)) (node (node (lf 35736342700049) (lf 105558754033728) (lf 35736342700049) (lf 35736342700049)) (lf 56630687948871) (lf 16712130743) (lf 8486466127796380549144)) (node (node (lf 12416589961) (lf 1117010363385823308) (lf 12416589961) (lf 12416589961)) (lf 6107619411) (lf 3227927) (lf 1053928081825890332))) (node (node (node (lf 11543879812) (lf 7896071253637961613364) (lf 11543879812) (lf 11543879812)) (node (lf 101716973625493) (lf 16443490398) (lf 101716973625493) (lf 101716973625493)) (lf 7181459523) (lf 3359083)) (node (node (lf 84122774184073) (lf 8265123229802647207990) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926222913568) (lf 107762877497376) (lf 175926222913568) (lf 175926222913568)) (lf 132507192090855) (lf 7084360455804573614104)) (node (node (lf 2886000675) (lf 1116998268757901376) (lf 2886000675) (lf 2886000675)) (lf 44535120453641) (lf 2105533) (lf 8855211860285916020764)) (node (node (lf 15704883371) (lf 981902372551442516) (lf 15704883371) (lf 15704883371)) (lf 12618104422856248672278) (lf 3211559) (lf 8043591158634331406380)))) (node (node (node (node (lf 1597603) (lf 8043681230626878980140) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 1117019159478976596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6107586587) (lf 3473717)) (node (node (lf 12013707411) (lf 1035926877187506228) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 122054918258696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1099008066820014244) (lf 3416479)) (node (node (lf 14698127515) (lf 117653516156986) (lf 14698127515) (lf 14698127515)) (node (lf 13624729795) (lf 909835988728627270) (lf 13624729795) (lf 13624729795)) (lf 974899) (lf 864774696439644184)) (node (node (lf 125905692565667) (lf 1117002666804346952) (lf 125905692565667) (lf 125905692565667)) (lf 128657491845314) (lf 17248952513) (lf 1008892084880883740))) (node (node (node (lf 11074117765) (lf 1080958476085788716) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446929) (lf 8855491120846208843872) (lf 62126769446929) (lf 62126769446929)) (lf 630813) (lf 3522881)) (node (node (lf 83418980732527781374738436) (lf 7379562420672666271798) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526425) (lf 828750302298767380) (lf 12953526425) (lf 12953526425)) (lf 9076870067985174806694) (lf 5637767175)) (node (node (lf 1319063) (lf 1008926169741606970) (lf 1319063) (lf 1319063)) (lf 125907571876035) (lf 2007269) (lf 1035911484024651800)) (node (node (lf 15503515811) (lf 119852807913548) (lf 15503515811) (lf 15503515811)) (lf 1712209) (lf 3227913) (lf 981870486714155036))) (node (node (node (lf 13490135177) (lf 8412535051706494795828) (lf 13490135177) (lf 13490135177)) (node (lf 12148170915) (lf 16443015204) (lf 12148170915) (lf 12148170915)) (lf 53332689952801) (lf 3359063)) (node (node (lf 10256777044238889312262) (lf 1116992771199696950) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 35738356244535) (lf 108861718052886) (lf 35738356244535) (lf 35738356244535)) (lf 15906726061) (lf 8043483061248158040088)) (node (node (lf 10625756967207516176400) (lf 1026926274868248640) (lf 10625756967207516176400) (lf 10625756967207516176400)) (lf 118210990497987) (lf 16577781975) (lf 9150566928849641881624)) (node (node (lf 101166211170440) (lf 1053962166686400588) (lf 101166211170440) (lf 101166211170440)) (lf 14698602707) (lf 3162395) (lf 8265123215508996046876))) (node (node (node (lf 3288473613) (lf 8855301945472603127860) (lf 3288473613) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 828743704423596040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15369789635) (lf 3285391)) (node (node (lf 12416393367) (lf 8855419040162426601526) (lf 12416393367) (lf 12416393367)) (node (lf 106115691323553) (lf 93469494558756) (lf 106115691323553) (lf 106115691323553)) (lf 131957436268774) (lf 8486313005409049673752)) (node (node (lf 11476983971) (lf 8855401031261475225664) (lf 11476983971) (lf 11476983971)) (lf 110514274869385) (lf 140753864851644) (lf 8043591149838238384156)) (node (node (lf 26941055131685) (lf 1080981565829988436) (lf 26941055131685) (lf 26941055131685)) (lf 9076798001593970114710) (lf 3162411) (lf 7379517379178834346028))))) (node (node (node (node (node (lf 286731) (lf 9150404810258172526636) (lf 286731) (lf 286731)) (node (lf 1351106279510458380) (lf 1053962166686400596) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 16711950537) (lf 3391789)) (node (node (lf 3288604689) (lf 963869282075770932) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 828750301493461000) (lf 34638307581975) (lf 34638307581975)) (lf 15772442819) (lf 3391859)) (node (node (lf 12416393365) (lf 8855491097756464660534) (lf 12416393365) (lf 12416393365)) (node (lf 9445602264933595480224) (lf 12349390886) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 202317723467824) (lf 819738700702728216)) (node (node (lf 8338730055520019054755) (lf 8855446067257749012544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13490495625) (lf 140753998954686) (lf 9150395794262824747036))) (node (node (node (lf 4630585349) (lf 1008900880974053420) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 9150566962934502342742) (lf 3288719399) (lf 3288719399)) (lf 122060489179290) (lf 3522871)) (node (node (lf 7748434236364146507923) (lf 8855419039062914973748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 96766418878476) (lf 12953526455) (lf 12953526455)) (lf 13208400238163494748198) (lf 85767544340487)) (node (node (lf 1946378261) (lf 128649974612026) (lf 1946378261) (lf 1946378261)) (node (lf 8338874188302428700867) (lf 15973417070) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2007267) (lf 8412580072309605793816)) (node (node (lf 15369281669) (lf 1035937872303784008) (lf 15369281669) (lf 15369281669)) (lf 5436448837) (lf 3260675) (lf 864776895999770652))) (node (node (node (lf 73735) (lf 9150566939844758159404) (lf 73735) (lf 73735)) (node (lf 16174817457) (lf 16442785800) (lf 16174817457) (lf 16174817457)) (lf 123710025195735) (lf 3211591)) (node (node (lf 99516071190661) (lf 900819986669961270) (lf 99516071190661) (lf 99516071190661)) (node (lf 1414164371814629418) (lf 108861583835156) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1630361895557480490) (lf 117653516222471)) (node (node (lf 1826971) (lf 1035953265466703930) (lf 1826971) (lf 1826971)) (lf 1026930679425286276) (lf 8121147447) (lf 981868287690965016)) (node (node (lf 12416508069) (lf 131948912214092) (lf 12416508069) (lf 12416508069)) (lf 132506252353737) (lf 3211535) (lf 1080949679992700956))) (node (node (node (lf 614411) (lf 98961684119604) (lf 614411) (lf 614411)) (node (lf 1482805) (lf 16443113520) (lf 1482805) (lf 1482805)) (lf 15101206689) (lf 3391845)) (node (node (lf 18143619768341) (lf 1035927976699134006) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575607) (lf 882806692369694746) (lf 12953575607) (lf 12953575607)) (lf 1957999) (lf 6641602569237720039448)) (node (node (lf 15101075617) (lf 963875879145603136) (lf 15101075617) (lf 15101075617)) (lf 126457260597442) (lf 25233924214) (lf 774704902915325980)) (node (node (lf 58827831894059) (lf 1053965465221333068) (lf 58827831894059) (lf 58827831894059)) (lf 5704933445) (lf 3244321) (lf 9150593952646429409308)))) (node (node (node (node (lf 548899) (lf 1008900880973905964) (lf 548899) (lf 548899)) (node (lf 103915460059301) (lf 1035951066443415636) (lf 103915460059301) (lf 103915460059301)) (lf 123159665246360) (lf 3211569)) (node (node (lf 1543675923) (lf 1035926877187440692) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 891813890416492552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 195719848542276) (lf 3424633)) (node (node (lf 12416393353) (lf 981890277923356730) (lf 12416393353) (lf 12416393353)) (node (lf 5033730115) (lf 909828291207708714) (lf 5033730115) (lf 5033730115)) (lf 141303419117745) (lf 83567984459800)) (node (node (lf 55528894275589) (lf 963880277192048712) (lf 55528894275589) (lf 55528894275589)) (lf 58829979623499) (lf 2105585) (lf 8264961085922410414108))) (node (node (node (lf 4630683653) (lf 1080958476085723180) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 8634085152666482901082) (lf 4228243499) (lf 4228243499)) (lf 745549) (lf 3473723)) (node (node (lf 29139004465171) (lf 100060658876470) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622839) (lf 107761535320076) (lf 16711622839) (lf 16711622839)) (lf 131407143297191) (lf 98961684070411)) (node (node (lf 88521223348365) (lf 119852807913530) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021443) (lf 122058944790596) (lf 55531042021443) (lf 55531042021443)) (lf 2023635) (lf 8043681219631762702360)) (node (node (lf 8412526040113556504708) (lf 8265123239698251857992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6376005711) (lf 3449251) (lf 8633941003393546321948))) (node (node (node (lf 1122313) (lf 8855464070661142249516) (lf 1122313) (lf 1122313)) (node (lf 3959857203) (lf 1103496267847827476) (lf 3959857203) (lf 3959857203)) (lf 15101321431) (lf 3244363)) (node (node (lf 810731505810817156) (lf 963870381587398710) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953559213) (lf 87970996813846) (lf 12953559213) (lf 12953559213)) (lf 1071986469458690250) (lf 136347495596043)) (node (node (lf 999903581619568790) (lf 1080992560946430010) (lf 999903581619568790) (lf 999903581619568790)) (lf 56630151028807) (lf 2040055) (lf 1080947480969510936)) (node (node (lf 12416589989) (lf 1035945568885194828) (lf 12416589989) (lf 12416589989)) (lf 131956429430984) (lf 3195157) (lf 1008892084881096732))) (node (node (node (lf 95118293049477) (lf 7379562419573154644020) (lf 95118293049477) (lf 95118293049477)) (node (lf 169328347742228) (lf 16443293766) (lf 169328347742228) (lf 169328347742228)) (lf 7181475939) (lf 3359079)) (node (node (lf 1261025489527685140) (lf 8412679167994082541622) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738356162593) (lf 891813892027105312) (lf 35738356162593) (lf 35738356162593)) (lf 62129856897103) (lf 774702704428941336)) (node (node (lf 123708011454617) (lf 1035933474257272896) (lf 123708011454617) (lf 123708011454617)) (lf 1646665) (lf 1153058410315284664) (lf 8412490002516081475612)) (node (node (lf 129204227498147) (lf 1117018059967332428) (lf 129204227498147) (lf 129204227498147)) (lf 1761367) (lf 3260709) (lf 7084360466799689891884)))) (node (node (node (node (lf 1597573) (lf 8265006130714777223212) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 1053967664244621396) (lf 103915460010125) (lf 103915460010125)) (lf 1794139) (lf 3375413)) (node (node (lf 5570256915) (lf 981883680853753908) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 108860778528776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1099008066820260036) (lf 3539321)) (node (node (lf 10404224881745549475850) (lf 109956800512058) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13624713411) (lf 107763951239216) (lf 13624713411) (lf 13624713411)) (lf 1153054011731607728) (lf 1035911484024504344)) (node (node (lf 11611185315) (lf 1035937872303718472) (lf 11611185315) (lf 11611185315)) (lf 15705137346) (lf 17249018081) (lf 85767007715356))) (node (node (node (lf 11074084997) (lf 1008900880974118956) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 8855491117547673960538) (lf 1450033) (lf 1450033)) (lf 794653) (lf 3408193)) (node (node (lf 46730922074117) (lf 1008906378532044854) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416622745) (lf 6493929535256949604372) (lf 12416622745) (lf 12416622745)) (lf 1071983720075411622) (lf 5637619719)) (node (node (lf 846763051944411276) (lf 128649974677562) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55531042086981) (lf 122059347443786) (lf 55531042086981) (lf 55531042086981)) (lf 1728691) (lf 963853888912982040)) (node (node (lf 10846928735012479320070) (lf 8634085142770878251080) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 6375989319) (lf 3383707) (lf 8265042150715703230492))) (node (node (node (lf 9740205143286557491204) (lf 7896026217641687826484) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3691405347) (lf 1103496268653133856) (lf 3691405347) (lf 3691405347)) (lf 1827035) (lf 3277139)) (node (node (lf 47832447000599) (lf 1035927976699068470) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 909828289865531414) (lf 12684992669) (lf 12684992669)) (lf 1071985919098699946) (lf 7084252369413516525592)) (node (node (lf 53330676293657) (lf 963875879145537600) (lf 53330676293657) (lf 53330676293657)) (lf 98530627489893313900199942) (lf 2023655) (lf 8634040080386325397528)) (node (node (lf 828759099600830600) (lf 1008926169741606988) (lf 828759099600830600) (lf 828759099600830600)) (lf 5839151171) (lf 3293463) (lf 1080949679992766492))) (node (node (node (lf 9961593105863934033926) (lf 8043645206227906461748) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 9002857885867424759972) (lf 16443621486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7181459491) (lf 3391851)) (node (node (lf 101715094462613) (lf 8412697182392592056374) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691421881) (lf 108862389141536) (lf 106115691421881) (lf 106115691421881)) (lf 16175194347) (lf 810731500911099928)) (node (node (lf 3422904355) (lf 8043744292016778559552) (lf 3422904355) (lf 3422904355)) (lf 44535120437257) (lf 2007277) (lf 7084360458003596869660)) (node (node (lf 128654404575394) (lf 1026938369496236116) (lf 128654404575394) (lf 128654404575394)) (lf 12618104419007622332438) (lf 3227943) (lf 8486313016404165951532)))) (node (node (node (node (lf 106663500726404) (lf 8265042159511796252716) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707655931444491223180) (lf 1080992560946430036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6107521051) (lf 3522869)) (node (node (lf 14161191059) (lf 1053941275965423668) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 82472767504396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892455) (lf 3383707)) (node (node (lf 120407060603027) (lf 119852807847994) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 13289062470) (lf 14161600707) (lf 14161600707)) (lf 811059) (lf 864774696976515096)) (node (node (lf 12148121765) (lf 963880277192114248) (lf 12148121765) (lf 12148121765)) (lf 44535388921925) (lf 17248821441) (lf 1026906483658801180))) (node (node (node (lf 13221601413) (lf 1116987273641623596) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132681342992) (lf 8855491123045232099428) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12839366270349736509468) (lf 3547567)) (node (node (lf 83418980840616371454885892) (lf 864791189114060854) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711688377) (lf 87970862596116) (lf 16711688377) (lf 16711688377)) (lf 1925227) (lf 5637767179)) (node (node (lf 1564833) (lf 1080983764853276730) (lf 1564833) (lf 1564833)) (lf 125907571875973) (lf 2007221) (lf 1053925882802569240)) (node (node (lf 15503646887) (lf 123151745450060) (lf 15503646887) (lf 15503646887)) (lf 62127843434569) (lf 3293449) (lf 1008892084881031196))) (node (node (node (lf 109961364447364) (lf 8855256909476329340980) (lf 109961364447364) (lf 109961364447364)) (node (lf 12148170899) (lf 1103496269055787046) (lf 12148170899) (lf 12148170899)) (lf 6510223393) (lf 3178845)) (node (node (lf 14429659287) (lf 963870381587464246) (lf 14429659287) (lf 14429659287)) (node (lf 35738356244527) (lf 111060741341206) (lf 35738356244527) (lf 35738356244527)) (lf 16175177957) (lf 8412417942723020161048)) (node (node (lf 10805813401) (lf 1035933474257207360) (lf 10805813401) (lf 10805813401)) (lf 127007083520195) (lf 16577781943) (lf 8486529178191163850776)) (node (node (lf 101166882275464) (lf 1080983764853276748) (lf 101166882275464) (lf 101166882275464)) (lf 14430134467) (lf 3195163) (lf 8412697168098940895260))) (node (node (node (lf 5435957261) (lf 900818886621462580) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424645268) (lf 81372987424776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15369789603) (lf 3408241)) (node (node (lf 88520954912905) (lf 9150566945342316298294) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288670369) (lf 96768029491236) (lf 106115288670369) (lf 106115288670369)) (lf 1974385) (lf 8633886957998994522136)) (node (node (lf 12013854883) (lf 8265123235300205346880) (lf 12013854883) (lf 12013854883)) (lf 14027399367) (lf 16577847487) (lf 8264952078723155656732)) (node (node (lf 26941055131661) (lf 1117010363385823316) (lf 26941055131661) (lf 26941055131661)) (lf 15101255881) (lf 3195179) (lf 819749695282135084))))))
set_option maxRecDepth 524288 in
private def p18917 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9b25e3c47f08fa007a5e2c51d0ad12f0e0b1846897831e0c17946cd82a211a2103c23b040d1b0636084390d992efe15e830a977b093c1654bbb80ce01942634b838d1e19e2550c2430605131e23784c6800f012c32586491706172400381b88c8f170c3234a8986b22ebc02a4a798902133a03dc07b151201e4550407b810201ec53c4bb98a1613f25dbc3dd0845036614380d88d3b0f7422384228c63136c34e44ad807e01d2254c02500a90c862448630863f12a42568538845f0c8418f8538822f01941178116975b0b5413b4b958be216a25c8c67b0685085610a8074970f096c13b463f875e18fa5bfc5590b2211342c345e38ba6178a34fc47b092d134e26c84f709a5143e287850d0af9084e10980748bdb05cc0f685ed0329048e010812302b11a7623d84d48bcf179c0ad421984d6186431b82f0842f086410b857c85f70bec2be469b8c7e178a34cc019035d1a4605e85d10b4d1a2626a847b091206ba342c5bd00a91a0e29f853b0585087e2ac85828437087c2bd821a8cfb0c541a346518ca2015233dc31b063214e2339c5910ab211342c145ed8bda180214ec041053900ae03e802b040619ca14ec275019d0a5614a8531053919d65ca83588ce701845c8466f80962dfa162c04b058919ae0428bac8bff08b42ff4055808e0152028c04700a1015e023805680a7011c02941b7809606da0f6c06503d90466031811886b301341ac406b80c201aa1abc04d06ad0d6e026835a81b7012406d40dd809203721c8c067072101b6030806c8c4b1a4431246698d2219a2303c69d0c0d169634485a48bdb1a242f6463f8d322e1a2d0c6990b4118f631f863c8c3f18fc30f46638d0619ea330c6830ce5197e341866a8a471a7c29146598d3e19d2319c69f0cdd0f6e31983da8caf18cc33146558c6619522f8c6610be116b633e85ac8bd319f42f445a38d36168a2f5c69b0bd5148e3428522887f197c21f43db8cb20f6a2d6c65707b500462d680108b5316a400845a78b4e00422d2c5a50021168e2d180108b43168400841598102011c0ac40d9809203625dac03f00e52d8629d8b60893314f424c427b8a7e09ea13ec53f04f9125e29e8496893b14f424e449b8a7a126a13cc53f04f109fe29f827e84ef14fc13b456f8a7615ba5d9c31d06c92df62c8857c82b305640284631890e007a305c6830c15180e114808705de08fa2fbc12f0bc9178627b83098b1e1622171c6030bc10b1611982c516fa0b8c2fb86890c610c0618485750601177634c85dc969700e45a541b9809606e22e8c67d0ba12ec61e38518975f19142dc467189461a1c3384bad86ee0f0a328c5bd0c0117361d5804706260dd41ac40778b9a01da2e2c0770b8a1a642dc805488bb11743284b898b7a194a5bfcb7f03711a1e34e86870a45184618a83428baf011c2eb45f98b7a184202cc081008e01622f2c03b00e5175e0128050800303ac04082270001002e0238b6e8003011c00086610bf206dc00580030bc9000602385bf0bae00022e3c01100ee171c2d146058cc21812321c6890c851936319864c822f0b1403b8b89022d194603b83c50ca217125d5c78305e92ea610581f682b3179c0ac41eb80ca07aa5d3c13b027118ae34e862a8c0719f43014071842601c23c1c68f0c711bfe37086ff113e02cc3c146e18dc202c405c87d48dc31d3405d86e0974b181400886610b511a3e348868e8b97172c03b465b8d3a196a314c24f04d916de17885b70c512e8e5b9826a974305b41834b9f849e09aa14dc149053517f634c85fc8bcf179c2dec6890b7906060c082c8973b1a7c3144b9396e6159a5abc03516ad170e34d85c28c1b18341204b878b8a01da332c523170e1992038c03d00e117fe032804b02ea2e4c0f685f50d3617fa5cdc16d06152e660258b92972f00cc01a81368b93172403b46498d1219225cac5f90cc2192a5c9c17503710006028800101b12e46035823f0c2b170c34d860e8bab1a242ea45ab8b5618525c7c03d00e9174e34c85d2971b0124012808101d62dbe028807716de16e25c5c21d06f305f40fc434586f20d122f9c6990be5177e34d85de8c8b1a643224b898bbe171e34d85c68bc7178c0ad45e581b201442e986990b71173e2f2869b0b9d2e1e34f8684970b00cc03a4b838b5617e25c0c16d08d119de34e867696ff17e403b85ab0b952df60ba81b696f708fc306c0770c1a2dbe34c85c48d0304d4099803b00e916c62d886808c4f163c27c85848b6b16d4313418196de18a20bfc17f030214e25bcc5430ac92da65b4862896ef093c5bac56904da2dce34686198d3a18622d7c68f0b5e18e417846358a7616542b745b78b6e18d25b8c6350c431a7c3104b6f8d3e185a5b6c24d04d92dae06b828c9093212421a88288bb7153c2c245b38b66176a5b4c69f0d15197634f865c8c371a4430d4b678032006c2454b65847a055417a4b638676004432086990b412d862c6856e96bf004c00d8342841f05ec10781f096bb0c741ca4b5b8a7e0ac4166827696b3164c167857c96af03fc02f410d821a10525aac0990195194634c865096a714fc0d2849c96a30c5c1ca4b4f86f22d3618a836696970e1402f4b4985a215f25a3c17d03e12d162b3849116871a34333c69d0ccd2d062a28568967f151c2b44b3d8476141a59dc25505ba0b1a59cc17d0385) (ReplayFast.packedGroup 6 0x26fe67e842f085626fa67fc9c3086a283a67ec9bd086a280267dca030856283267cc897085e221267bc3d1144d1f7621d87dc99eb10b421c89d899e710e46794a2f885a10cc51747dd885a10cc3ee4cf3885a2092444c42d11110d1e022834699e309346304889887222224ebc42d087210cc4eb4cef8a4a149c2594ced910a10f43bd4ceb88721f223e2c4390f8933a621c882899cf10e421d877899cb10e4429488d88722232671c439111d33761a88cdc99c3073c28c4cdf88661e3a66eccdd0ad118ce319868a99bb1a4c33084a2968b11b42a18b4499b709342a585228607091c1814ba397462cfa66cc59519af1554157856e99ab153c2c14cd3887a2702668c4390f81333e0c68ccd849a09aa628c32318a1332e27384b299930f1c28843a987520822663c52f08491efe3df8cc50f7210d43e74cc5886e10f44df47bf887210cc21d87be99871f6421e89c89983255421e87a6997f08dc10e4cbb848a32ea245c325091532f62ae84b29977068410e4ba3849a2e8a65cc5590a7132de314826d049a22e25b9cb730ad532d616e8c028d0b16343424cb382262ef2658c53b0b2e15f25d5cbab0ad132be2c88c44995b0ef42814cab88e6150c6304ca9864a0c5c24b4c958a86325461d4ca7974615aa652c68d0ad5328e04c83fc8f071e0c17a46d7817602e436b4be18a762f82650c59b08d1327e1a884a2993b068424e46858a9e161a160c2c1081d190e0428684861f0c3c3214c858a8a3212639c3bd18e531be0258c6e9763166c5d84beb85aa2faa5ecc2b117b1314e2c98c52854b03141524c478b1e311a2edc58d0bb5326e03180651779326635684390d5d325e15f8b6098a70b9c6294c95970615a2649c47b09b61262648c507191f30142b54c8d83fa180a645c4cd09f9322622980d2990f16442c34b27808203423dec42d0f7913065908b2709822c42642c3d107ed1ef621d84390f79320e641842d08721ce2641c74708621b6a639c37518e53206242801e8577165415d856e98cf0b5c2cd8c6682f305e40e14c7f82d20b442c9830498fb018c04985c69893150c2368c490acd08d62508234873b10941ce4c7b8b1e160a60ac1eb0c0a305263cc58f0af931de1f880da8f071e0c2b54c7584760bd2639cb2b06ee2cca638c1cf0931179e04085e688cb11942be4c6f80ca05d42d14c6d850e00022f3c0eb0bce0142635c4df187931a6349856a836f05c40db45d983ca2cea222c5d90cae11125ccc22d1731183e2f5860e98cf13842be4c658a8e318e5c98b6c8baf179c2eb4c618aca148c34544bb88f2126225bc4bb0a5a12da62fc02116dd2b4e56980eb15d931761b98b1e98430dbc20642df85be0b1a5acc46d091d2b36610856a9513003c0018a888c8f137c24b406d8c8e01b255ec4e316b10aae2aa82ab184d19b6271857c8433093410c45f98cda2fb2120c5f904812a0e0738a8295732af407580ed15712af655e80e91599316e30c826c98b30b045b04c5788f212e25b0c54f16c12dc65b882f298ab14cc29b8186846b08d40dc468587861a1432940338066017a321c3ab073e0e4419d86430c9d314e2ad85848b9701242e54c51864a14e228bc0430691145628a85730a2d313e0ab8bc1978215aa626c939087224a237dcc4b0df615041ee844d01a619cc34e83ff02860ff45f1831d09f60e5a265c4cb064a0e5a625cc4b085e10b44e34c4b94121e0621c89de8df715144fe843913a5196632c86168dbf1bec3c086df01721f423c0c0b101761d2237dc6fb0f0202cc44d4c498d1a199c24749ed88de11cc4f64c4789f231162ab85828ac3158429c4c43866a3106237848e880b03842b0840517c50a961528bf29833156c1738c1897c70f742118be307f930fe199848e974315ec2b98ba08d030afc61346318af61a02107c20f0c6130f623c849697bf126424b804517bd19a62378669098530ee2748473098530e619e833f003d30de2a88c2697bb11bc248866d97ba19b261ac19f043530ce0cf827e98632c4455681ff1629189e2ab8626985f0b6c2c24c2d859a09da615c3c10a0530a618985c6984f16642b74c2582de0c2a611c4df0af9308634686190c51307e05c8b74983b0934058826c9837186c5cf4b6b88de12422a6c54d16d530662c985868c5f198c3174c178a8e16d2311c62b0c4516d614685690b6a1a5a5eac53f17a9060e0c181850a71305603282250b9501ce03a82d700e5082e1058c1382f607c2014caad00522b0a01bc03700bd30462168a3a981f11bc5a24c0d885a28d25a1cb430acd302e21789c4981310b451c49e188722782603c505180b16c43494c0397822cfa600c42d0e992ffe1ca84d697fb01040674bfb895e070a5fcc5a30b752fde2c8858297eb08940b981fd03d9185630a824097e7096c16a827897e311a420483ca97df0aec13c4bed88da12425f5c0c504f12fa60cf827697cf155431a40d387ba1092066c0d3002603325f2c4d90af92f8e18e83668cd3123c334867897c316542be434b89be14621a0c341002e0d2a5efc31706852f7630f826a840f01840328206835306a413e4bdb856609fa5ecc2cd034a09fa5ebc59b0af90c662998499092e011418c834297ab0b342be4bd384b609ea5e8c2cd04f12f3e316861b0c512f360b6830497971674123830a979316742be4bc5978a)) (q (ReplayFast.packedGroup 6 0x99433d4e0f80ca08940fe8b7a8cdf04f40994013806a033a004c0e30026017a003c00706b20024007866e9bdf136c6f74e0d8092012c14745d58066075a06dc5d50b4a0f5c06d4e0b8892109207bc0f71c1302640714e078172316a120c083048201526b3c16905a2359a702c045035d380e4138e018866208218dc2b7063537fe151825b1bfb157c0df82969bf7069423c8df984ee15ec24c4df789060d8c25c431b89be06943e48b53093209ec18d80430182007a6fac14307f937ce172830085430b341504dd78726108a150c2a1170d197e237865f0cc6375c2484df1808a36725dbc453176d171602385c4899f0ecc1898356830b07d40f88185099d2ade07680eb156d37be23d84d09bdb13dc2894deb89ee13426f4c08300a9379e0898dde9bcb06d42524de3877205c433a4de18ac610426dfc24d1b7d377e12782c887e70f441f94b2d86e62cb26eec62b058d30166028566951703a40738a8a9bb7093c2914dd9810a02240794bf997f20152663c12d198d0a2e12a82dd0515375e6ad818903c608726eac18303f1374e07380da9b130b546c44d79859a35e2662c4df1a4d06b616a81ac9703167c5c047dd887633123e7c7dd0f9d37462718c9c833b138c0ce45d78102175a33ac4a10cea08d2029c377004e014a6e7c5911b79373624183649acb00d402f4be985a62fa2313cd650c4d372e24b87c9187123a602e83ca91b323a421c88d89b93139c2814dc785a615f26e2c0430685370e22884689b83093c6dfc0b116e936f622484689b7707e41104a83807e010c09849599506256421c89689b73127424c847d06852a0607680e715010a5614a81c5093214d42968298837706ec0c34db785a205b409c4db5820e04140ef4ba7974e04da6d9c1c303b510a621181470851268e4d184330872264a0cec47f033a12626d8c139026a026c5fe4d078086033a55cc13f02612a1e23f8da6840b07941024447888e034a541c42d1a0d29f655c8a87150629f232cc659098936be4058439101136b6433843910c936ae0fe82f09b5315d409c4da789be12626d2c873085a21da6d1c4331b0f10d44aa411f823e361a2b0c3dd0ac136860f282c69b3f011424b4d9d862e007a06dc08f01b50c8e19183948237046c099813d014d365626a817b1b29366e12d856099ef0f8c08f8397085127fe4ff8cf71415366608e84249b2f008c0294d9583e213526c9c4990a6a11f423f827d1b23030c00f4d8f84ba097c00f426384c2098c00f429b950a0fc454b429785360a5a6c6c11d02be04ca6c5c15f0271038607082949b13031413f409d813a027c29c4d8787c610926c2c3e1072d207640c842f103926ce4cc842f1365360e2378c3e9b03050c0994d7f862a0da26bec46f098535ee0ef803703b135e61588bca9aef167c5eac4e517a933ce0c68cf29aeb10b46b9c43911a1329e0c68c69994e147c6344d71906a33f6217882087a70f4c1e8897699f30cdc6b848a9889a311a44fc42d115122464488439113d327e4448cf8912f10bc44b4c0b89d2327a4eec9dd085a302a4eec9dd0872281a4f0c9e1085a33f24f0c9e114150a0e252828305e135c619a899c93ff0f4c1ea89fe9adf238c21c88d29a6b10cc21a88cc9903120c6404485890a34d2634cc69092135b61e883b4860716741814d6b8332068c00f4d698abe06fc241835f0971359e15e8bca93c7278c50649c1886627026b2c14d188d31a632f8c6899e314140fe8d5a982b089460a460d81161404115860c876b151c6784391876a0e426b1c337066a266a4f1c43913c5358612680b904d91a660208698857f0afc61b4d2d847634b26afc63718e9357621584331069356e23784c4941310cc5044d59849a2f760c68bdc9aaf09240ed4d55803a0f924e0c4351381354e66788209aa30ae45b04d4f91ca1d2406b89f69a9b07441c5436d845e0db26a5c4e50af9352609981350076033a670c4df0c8e12641c18ce09a27344c5084d478146038a6a2c5570b090f7e1ef8cb897d70adc5f54d43834a126a0d6c0c9035a09f26a0c56f0aa6103a69fc38703b934f611d85049a770cfc24d49e9887227a244cc433086a2212445c8990872222a69cca15086610d44e44a15942a10e44f54d37886a271265ec479197934d60de84b89a6711e424d4cbd86c232f2698c4df097534be26f849c9a5b055c17a4d2b80ea04da694c015003a0d0a4ebc03903b526fe4eb89be9347263421a89a29a4f069c24e4d25847616ba691c42d086623d2690c5470a86239a68fc24d0a8e0a2a504c42b1411347623984e90989346e2b488c38a8e151446147578eae0e3c39b45cf8ae616120adc0bd0b9e056a63cc53d09be31e2687cd0f072d277e21a89de97c3137c5f04d1986ca12e2421c843085e209a68bc317073533562c68cd49a2b181c3464d13886a10ac4ee4d1189ce144a3f3c43513311f8e0548b6c8f9311fc0cd84988f831f043e484350fcd1f0621e843713d51dfe3bf8435086e1f023d5c7e312b610f43d547e3886a10dc3d2477f93c610f43f147798ef2222c21e877e8ef310d421b87789a1f137c6544d0d91c210ac4714d0b885e1ee2500c8cd085e23823e7ca01085610c43e74a01940210dc3e645af8b5e159a684c9691a0f10bc4aa4d05940a10bc4e14d03940610bc4e04d019686310267ec42f1391) (ReplayFast.packedGroup 6 0x1b7673e82d705a61b743be842d0ef51b76169840105ae39f436e86e59a161f3236ec45b085a1f8436e879b14462a8c5bb41819cfa0b5c16982cf0dca15d46d2843b12d21c7c48580b10ab211342c3824f022a18a416d81808dcb1ea421687a681671b943c380b30162228a372c7510dca02ec38146338a8618ca540c2dd15012afe55f8a8b159d39f62ba8be29cf7073414f45ed844a17b273cc4cb084539860d08d2e97c7114c6448559028a161a1fccbe307f2050c0694e4189ee087a70bc5310a6e375253cc48114f115762938e608a37116c28d44838aba120a6fbc2b71c812a861538aa09157120445540218042385a6f5c55d1bed36ee26c8dea9acb0e246b2469f89b61a7a27ac4d909e9364e16a8d929b370b3c6dd460d8762183263ec04918f932ee29f8d9a8c2b138c65d417982f2077a03ec07d0c2a01aa730c52d0a6a39821a2c315068932c616e866c98bf0a9c61144b381ae12ca611c5931961301e29e8c2296df154425d81c718ad07060e081868cdb09542a6435b837e13f20dacc070acd01861b8806081bb05ac23440d581aa171a03cc53d0cd9018623684a280a30184023807918bd003603c802100a216e42e9864500c2011c1db8c7707e22dbc00680dd036a0d6a22ac4551b3129e627d8a7909ae13745a34e778ab60a5a73ac1f9043539ce20883c7082539c6181813f179539be0218b5f019d39b65c28110996332c42c34e6b85b6162a28fc2550d0d101622984048923063433386190a3e12426b1cd6313560ccc4e34e69816202e43d34cb18b260504182407f85aa32c2036c07f004201b42e6422f845e0d92733c0150032032a441c88310fe0cdc4404c818192030c6404e65856630b2731c5570b0d30a609a803b0265019e0338c288c5f079468e42c7898a18bc1634e61845e0da272fcb5109a939762258d989acb04146b24dcb856e36221cdcbc709350c96192839a9ae70b740a98c029a4f372c3e48bc71872349a69dc2d31b1e09f2647c49b093a14d42bd827c97b70b345ed4aa588f234ea511c51b137d28160a98bc08a37146c2a0859112ef11442c148f985ae04ca259c56b01de16cc34a448389060d8c25948ed85a6067c70c451b940a23e427c8aa50a3626fa3edc2e716fd146e2a285470a36289472e88fa8a37151c28d87db11da35cc47048ed889a30644ac47db8a3615142a388ed12ee0b9c5118bcd0fb528b60f28b10944715142a382a711d9146e273851b13970ef464785028a37139c511844d0a8a146c2b5868d0d2619dc2d884c30a060e844e54a238b221504643846905b6288a47cc54311f228b2511c151178123e62a1854711f215145118e5d85d62dfa553c991134310e44d047db8fb610f44e54a058a8613ec502854313b710e44ed4aa58df628c23c2caa5016602e43c24aa58fae02c44504aa3816602e43be41ff83fe2a9c55181fd1549381e1558410979b167c1688bcc83530b4c12f80c30351371e29f8dc69b0313a42814bc99b0204425d4c46f07692d061268e070d1a2d02586c4e3034212ea57fc2d1179100ae094802a95fb0b4418341ff83fe2c341008afe83ff080c0ff8afc9573051455c464d8a1609222fdc38b082917ce0fd8b4689630ab418044ab89ba088a02bc4ab096214e2002c5fb0be619342dc8359000a015a266c17b175105f60be84cc87f70fec209445d875e117272cc4e1048a094a319cb790c66396272dc075026105e60bc81e09cb311b425347659cb2396c3b480b90ec9396e05880b30fe5396637786d501761b9a72bc58f1c4117be2e885ee9cab29dc53784a114c1394e01f83498a7a0d22728c00d06ad267e4cf8439131d26c64d3842d1361393e1ba837115292f7e5ef83409c9b10ec21e89c29b6734c46d94b69967e2da459d4e4b8a6214d42594e4983ca16da614c3b31851391e0e984989c8b073425c4e438b1a335a714c557090238a26fcc52d0a6237e2132c01d00360992720c19f1b111e76720879d08661e62720c437087624c2136c26d086210b43cc426d8f3610ec497425385a6067c10e421f88a6087a057c253015e09b22d0ca470b4229ca320c37506ee190271fc41314cb05bc206467d8ae215dc28c46418cfa29ba2d0c37514dd0216042808314c9147e28f826a86770c442d080110c820f6c217833a9c7b0f6c00846658cca123a71dc34114d938e621e873486930c5c1a4467d94da011433e4e37975e015a0ebc1c303ad014e04280529c6b14f41a0467d8a7a19f23c3c7d901721e1a719c435138538c612781e5059538be27b85da995332a41cb4cbf85ba2cec17881e3197d2a862c982cf05ce2a82716c2db058d38ae1788c2f89ce30ba714c4fb0965389e27d8c529c4b158c20a4e2389c61262710c55908b2161a70fc4df0a2107660ec81db00ba0b0a455c55709f612d2128c25104d91fde3fb886b03ca22aa015c2ef045200aa70ec57b0269176e66a814d0bb5056e047815a96872d0c6214e1b8136027c2124e1985462e1a27ac4f514f12b9609880730265018e032806315c9133626681f29c2f01e402a45b796760b742db4e158b260ba42c34675877219d2602cc050a0d184e70883428bd317a430945df8bbe0462709c2d102692b2e01085e6956f2b2c1f88ac68307060c0f8431386260ecc1ac4a8184aa0b2253dcab7150229ea708c01d0036))) (q (q (ReplayFast.packedGroup 6 0x15e1af83e500ad373604e827c896f0f841cb813b084d12d625b8dcd096924f621684331279275e02289d699db158c2094ce799ce33b25d8c245176138e671c86da9d33158c2064a13942610d44e34e9791423a4e21c889298ff047c6a442a9855231fa6b4c1bf1ad20772748c13f190d334621d8cd09d1f10e439d4e85887225724f1c9c113c535a66b481bf0abe016c1318296936f2bf411b8c048fcf1f9c4db4ddd857a26b26d4cb6d1121056e073815a9b0b05bc742469d871a1a7267cc4390e552bf62cf816d15f930961588bb4935b167c612498f9d1e26b21fcc98f07f1318601285e6830713dc26c8182858f0b74163441f83ca356a1cac41f098d060e0c183948b0b13f42c24ba1877a37224c9c1e5098d1ede3db843d086e264a3dbc7b7086a1eca5b8c591079611a22c5c55709f6162a55cc45109fa1622551c1451353114464349a785a2134a464c8c9086a23124d1c2dd02ae2dc4336481f886a207a4d0cda91572161a4cec14907f926660ee803900bd19be0a1866e84cb0994117498d9cce09f23dac18917d9141e296858287f31ed421e898c87bf121c1ef4323866e1caa160c50713420fe44d083231d260b042a789978892321c0a2850d8892382c6c284268647141c48a89a106462634551850d131a2a8c4d689531d2226a44d1844918c2311c65d8c67134e231c40d825505ba2de40f2899687f3114c62383f8932f3774346450d93460b442248b8118c22df428682e917410c8e191898e8bc313dc2c785e10b0614bc4cac1450849263e21d8cf88647268c7498915134226544cb8e95087226744c7887f133215141914cbb8ab60bac6434c618a5239724cbc9950a0e26842248c47122a32ec74a8439133a263c4cb88c507a2318274ac3dd1cb93a4e4d085071d2339fc4d14e8d8a7e0b545f24e7f89ee11245fb85e11cd714bc6f3c1451c152efe0898c88956f06245b542c783ca0b1a4d5cab71575266e4cd89aa8a0f141c2c689a1134611245df898d16b22a8a5dfc58d089210ec21c87b316b30f2c5e144d38ab6134a2eec4e71cd510fe12a8a8105ba305c1798093024a04642ee843e8a0f268c6f389ad135626345ac85931342112460c88c70a8e159434985b115460b440b68b81122e0ef47438507046e2efa6f3c9a3133626845ac84491832269448a8e8f087610e44628e7f0f652d664d289151342379c4a989a3135626344d68aa308923a344408ca70ad6206c346869305ae199c2d88917134e2f145ac89a9074e13742818b7d09ce14945fb4e8d889226b416a8cbb118e0b7459f8c030d1a1a4c0a8862b0b622a0448b81131d0e03140994de79346266c4d08449134a24547478e8d087610e43d9895110fe39fc4628ca70ab6206464382d705b615ac5668bc10d1a02a40a8862b1bce04ca747c43913393a36224843b08721ecc73f88c51977156c1528bf708260f7434e84cb197539fe2a385670d2616c448b8e7f132d38562ab8e14934b26944cac43913293a2e59e8c750d9b0ef43664cad8a6a0974639c1f11b75317e2c78c7284330b7410c44d385ce317a191c24f1a020fac5ba4185837e22aa0c1c1850646060a1cac4d3072a36ea630c54308da095463049178b2232bc2738cad1785245648b89149aab00646aa49178872245a53cce2911562d7453c49af886a26ba4d0c9a1132210b44c649a1885e268267cc4390f650b061608b60933710e44cd49b9935a33e44dc4dd787c6375c00f4bf788922fda744c1991ad6121c5f94395890e0e523cdc4d90f353a1e20983f98ab20fe2622c4fb18893a1615e830098ff0b9c63f4e8389ba15f2740c48109f613442b98c449b2303246c84cc98b363322605c473181539fe2368b790d1a199c73ac51f07ce2d626f1c30d1bc539b615982cd0b3e05bc1824e4f8b3a0d2a5cdc59f05a22e6a71ec0b916ed38860898a809bdb13a469e4dc7847206d26d5c2b90821369620e8e3c9a8b0b746d58b3a836b150c27481b4975716446a240818102020c5d54c7389c2371a611c32907d92cce0f18e58965b0ba46114a9b98e62a6c5968b3298e731cc7278a969a3b050c7364d0b829633ae0a48684814b029469543bf89d60efc28144c389d2130c2814cc385d6395a64ecaad02522bca62dc2ef16292ec62708bb0987f0f544b44bf38a720f8e1f18bf2986705ac47c4bf387c2007a1e2c43d138d0ec61d88501078913162b3868d0cee06d40fe84c4978b199c33b8c41074a30ea0bac175045a07b214dc29b1539122626e848903de13425dac2d31865130e1cf84c297072de45c18d1c954710f421c87b491471da421c87668dc7228c66140bb8f0a1b8c05d8700914710ec67547a98282161a2e4c065044a17223cdc58f1bd906062718181033a30e23c3c2a317e51df62248c468e0706245cf46dd88da30fa0ddc1ef091206ea2bac2450342324c16b857b034232740ce85748a3b147462d4637827e388208ac1151cfa0b5c3e745e9886a1f0a2bacbb51ce906060c08496835710b43f040d18036005c0684181978e06ac24e4115880604520aec087047e17a40ae41158302100473e82d30aea1b74381843b022a0b6c5bf41158c6e1d1c3a88711022a377c316868f0ad518de0a980b10c6e18e62188a0a8c6f0bcc31b86390c321a3c5e247038876228c37c8559089a161c0a982db1781) (ReplayFast.packedGroup 6 0x10cc1b0c97311d61f5c50f4297946e260447e893f1d6e21120c3c1871c4a017437d85650d2e18f4346845b0daa18ac16a8e7d0eea0efc136843b086210f421f8972830f01741ff80d31412212a0afcab71b9501762ab805d04b606fc151829680bb0174034c59317a90176034855700ba0b040af818706c223641b1844917ee1eac64384e7077a05142818e0b084e19fc29b838d0c5619dc5f58d7d0edd0d8e1b183bf877e10ec216878c877f2384218878a86c3151c2b286930b620d845fb8ba10f550d862c8845b01ca0d841b1c2d5018a05ac551813286c3151c2b2868d0c561dbc136825504121ebc2b2868d08de340461f8686841309542a385650d2e18f434586210d2616c4346862b16d232d416e8a8101f63834145806505e204943b9822d047a0efc34d418780d2017474c415f80d2017467640fb8d2e18f434985b1047638ac69e406982be0adc03482cd10f901a60af840300ba057c15b85570582127c0c382d517d603146e5853704ba097c0c481a319820d8c0348bb708a636741fe83c901f62a6a034c4831b16121442180690a8e082468a856482bf017471285910c6e19cc273844d0b22272c234405d9bfe177c16a87910bbe0b541b0805d018a0adc0af8bc886c3177c16a853f06c20f746f0439584aa17640f282cb072a25a249ec8e30e0e230469688008907210c2418a2f03ca24f2241cd1303ca24bc215893086c30d8406983ff090612166918d0c8907155c24285470aca1a34349862b0cee16c44218483086628bc216893d0bb225fa241cd1319f6320c0c4848309ce33c2641c547181e344a2efc5df1aee1efa36ac53f07bb13945be40d38aae0d841ee80d28bbf177c20485570da91ebe3d7843b12e130fe1f38c03987e259a3d5c4491d22373a3cece4507151dbe3b788f08dab1e243e287a50a8e159c34686930d1618ac2d886210f3a139c69e83ff0daa36ba3cecbf70dcb1b946418d7304d9177e24f818799be1f3c3d5879d0a8e105c16e82550ace300c346868b0c56188459d8a810bbe0a2a00fc01f1ad6061a665c5330a5e0ef41bf8ccb0a051b5675b8a8105ba32d4092876b0cda1b52052c539013a029269bc0ab037108ce16882bd02d22f220dcc62101ae15341478171046606e42fa85a308ea0f5c2914c29823a1432508cd371421061e0de81f5030d2d062ab8996917710e460f873c90fb156459648059d7623aa3f6c1a504260adc13d8277018230a23f4c80503ca22ea3d6c2d50f221e7c4b946d38f5a21f2368c6d317761b423d8c43310951eb65a0897c8f3f32c449c42138a6a097412f8c391a8500f601e82128f230ac43c8479585620b3429f819f04862fa470b821c8f23155c596476f88761e443f4876f0f5a3adc3cf47758f2a1fb43ba87b10bb21e8a6dfc1a3018e2f6a5ccc15101e526f605c84390db11f562a3843b1b7e38e20d3c1a715491f1e12a82ca81a7114c6fa80d28f7b1ef4372843d086226f23e2c7c70f8a1f523e3c43b087a2712372c7bd0dc90f163e383c4859f0b3c1218ddc91e715142a388f28bbf2e6414681250126177c2fa48b9973e333445c41d983b22ce410e4b8b9716076a73cc2c302f1392e67a8d02924724cc21c89229c2711445c04a1788aa26fa478c83912651f4e70987d29073239450b88390bb225b22a1c54311e11f9600d87e48a2b0e2428a4e1d82ce35e257fc24702f1226626f853d15fd222e44c888a9c3322bc21c88b0917f230421c88be9adf072c28a4d359a6a35ba660cd1d034606646604dbd82c226fa68ec2d5175a09fc0648d8e89070b542418e4b1b2209f2660c2d51b22363c13c47a5998210ec21c87a499bf337c75c4a3f82ce36f24c6c25d13191e263c48a3d919a10f43c54789887610e43c44989834a364c6d38535035923c62a2854711e12496415895f1d6e24924c3c52d1cf1252e473843911ad1e4e473843b0f25240e2248986909f28fc481884f12963adc4c44a0f96ee15a4054868d026618ac70c4987828a321a4a2c1a51b95250e09c8d1d026524a650789428faf20f475b8938878b0f143eb49019d6e24a210ac215028a3872425ca3d130e24044258eb712893aee21c88da8f8f10ec21c87c69d73238c21b878a99bf10ec66f4ba987a22ea275bc1e516d13ad675888e49d670b345964c1f8a8e307a742ce8512d93ac621c88d4996f02e465b4c1f849a307a14cc0cb01320a62757c2fb0e9d3ab627e8bf69cf314cc2248e7917ed3aae21c842f1069357616b8078860305041804615970a04e22bac5750c29210e6ae88429d5301d470e429985d60a6262bc09d019500f601e804102710c5623c8c57062a3462149c1e10526076a10fcbb70996087a74dc5911d353a9e27e86729d4b13f42c149d78492275a718c44d08d138660898e30985315ec69349f1887227c25a4c59f1691284e0d28e1893cb30a44f249e9942610cc4f44781834e066c00f42fb885a1e0217bc2f705f53a8e0a684689a9b35346974ea185aa2f5a74fc29117213a7602e82ad03c11f9667b89be8bd317a43f24b6796ce027274dc55b05d611442c34cd399a21f4666987d09c9b10e439e4e3392de10e44af4e13887610e43e147d39c9a1f4a614c4331c65283e219893293cb279421c8a0e8fcb1f9421d8a0e8bd310dc2f4416182c20b4408e8c2900ea384a22ac3dd08a9)) (q (ReplayFast.packedGroup 6 0x1e7c0d386c105f622720d3cb3f0d16188465886930b6219842a3847306aa37b45c184e9036a129411e804b03663052031c563058601b459f86950b661a2c310868d0c320dbc27f84111ce62ec459180630e961bbc37c8473199a329c1da81890e920f546d389870e8d018e65880d715b237640a181490296179409e806316322c9457982e10d6e1172036c56300da104a0c9c47319560d442538285190901b603688be814306b46c9406d8142007c26080a10372158c00f82c300da064c0d38b0d047e2b6406b86e6847f050c704813d1cb5064e0c9871f0dea2ea439341938ac60b0c20888c30aca1a4c2d880d7047e2b640a5891680db158c208801f058629a4090849f18ce39cc2cd8b230dd631ac0d3807506f60e1c6878aad163e2a4c0368b2081430dbc46185650d2616c4330868d0cee02846f0845b0326259c4bd897d08e613a461d81b51b02128c1d584cf0116192432984390785064e1ce80a11186190471986e708e6069424682671186159434985b10cc2035c30784e9036a064c252823716022b440d880f703b60e1c64746419c66159434684730c1e19044b683d10a3e244a320c5650d26198423984e9094a012c2d88d81036a022c5c183551c1e303a307c9730872258a1cec0a10ac60b0c0518ad9073a13064b38721183e21d21cec0d70c81028e07181430296006400d80a303f20e7427e84c0847f1b4c4b9419388e613cc5c184e9036a36040b984c5011608fc30781928c831c7c37a83d1049a32ac39440a19bc22ec41e386410142137c3d2811b8a7e3a82050cde117620f1c1b786f30c8238cc37f86e701ae230c2b286930cc20d5474287a51186340460780310aca1a542d982d50e3a038c07b80a10146046a38ec45b15c20e9c4aa864307d603c237fc6e515b21b9c06b86f392ce10e44ab46e78e3e10e438e46e5829604f465046418b36230c2b2868b0ac60b0c32084730dd6137c3e486e70dca1c7c6b686f48dd7158c16186eb0dca20544bc8ca710e91bae37a8727194e1baa372c0d715b2052c7048ac3178639a437241a983520602373c815121a07dc51643a189d230ec1d085028dcb224437a87ef10c6035c0f28ad90bca2c421ccc399109913c606b84b301e205542e2435588e613c41aa84a289e711cc2798de48db7159434a85b30d16197406b84b307ee03c40aa830d07451b5642085d912751906360887b0e5219044bd42fb8d1a18643458ccd05f62db233fc75f145232c44a345d5843a088c59c85d48c832e8c17d8c648bef1dc43f583710f851796071801903e50f962d8866109d20f9469e876a8bbf054c502828701e515262398b8309d206d40f184a5046e086c0d885d480c313a40308d80891f164471843b181160ec2242c36f0c8111c6298867e81b7163c72040d5803633da024c04901a9025604a80da8747011c5fc4067809a019a036c3a300d90f962a48c0a8783360c5a18884873335144a443798dce1764379432b8bb2219217dc02d0c4209347068d3684d30cac238848e8373189c00f85630586033456186ff082215ac0dc8b0d0eca1e9417d83c4837315ac34686770cce1a2c2b182c3019a2b0c24f86df18822dac5dd837907d609a40dc43798ad61a343338c410ac60b0c0668ac307d61dec134c12b024e2bcc09d8ae8837309a401686db0f961e2c35380ab0a8a06e21b8c3c116790bee2ab825f8b2203ea104cb1b163e0dc459140579c12038c12f8bd0803f007c02b82b717d237dc29887bf0cfe1ef202ecb2f166a0dcc54e4057803e067c169853f00ae1e541588c2516b6090c2b98e17186a17dc185405780ba082402b805d0ac6104400f8be90a6223b436a859117d214d429b8cc118520d7c1cc8451064e0e0c5e1405780ba015c104c3ff01a7034c4df4057803e067c169820904fa158c208805d11da015c17d85630822155c24287ab130e0dfc25c42fb8aae14fc0618c81185214e425c835f07c9015e00f819f05a6082413e8379039630d42f2801f033e0b4c104827d0ac6104431385570bbe0174476853f01863204614853900ae1e742b586930d1616c43108ccb05f63abc47587ad13f9082613885630822007c2ab88ed05a6082436ac4850cff14dc4818e0a84132a8c10445df8aae007c0cf82d3161a14fc2ef827d0c6f19ec28b45df8aae007c2b1841111da01741c187ab15460b4c1388209090b256437287888413058c099405d803e0b4c0cf805d041233b2136c33506661cd2104c563082a1644242405d89c209145c580330445007e02e8479034a350c25d857b1426007c15b89451bf637e413f853704ba097c0638d9d0852177c59684bb0ae634c43df845b01ca09b43d2878907f208241e245df856e084c6fd401f803e01740d284bb0ae634c42b184131c4a1216226863716e1007e02e855708f2350c19e81a7034a12ec2bd853f0426373400f43e79af2050462343dd9a9e10e446a89cd01ae1cea02ec62700b90efe19a8333123501a650b841080bb0efc03482a500ba0f121dfc3bf059a1e421dfc06900ba0efc47983630aca1a34333862b109e0d8421d877505aa03146e5816b031204cc5b58113120e253c540898a877f01a402e840306c501a66ff8068852f11bc68083e70a45061e01881b880d301a402e818706c623cc2b2868d0c560d8421d842d0eea30a414b43639096) (q (ReplayFast.packedGroup 6 0x233a008c011000e016c008800719ca151421c8e3d115d00462a2801100da15ac34b863d0d2a16cc34985b10cc21a3430c800711d61c1c42a86b316ca013c0dc878b0f2602c46e0815306aa371c6f68b8304a207ac07786050b95013e003804e80cf2c340d08dd1033a018e0e18d3e809f233469a842f18522382008c56b0d1a001c008870910ae237c05c851d16ee22ca008c5630822001c008804f00b710e4382404f80da001c2b184111ce6151400883d10b3615ac34b863d0d161974346865b009e0d2c11b82f502a2328422083f307ea0d340738c231a99013e1e885450ad61a34758846f08721a1c429824f115d00465d88563058621544008ca711ca137c3e481f3162207944584007800e00443a284390e6d0046003806d167e1a4c2d8868d0cee199c008801f009e016c033806d167e1a3433386770d2616c40038011003e013c02d862b06de018c0d486d50872273c6f6882280c7099c59f86930b621984346854700c6020633b8c0f08de340421c833913a6273c6f68b8309d230ec0b984a3099e06442f8864a80b727f44fc84731bda2e0c0da883303c608dc12989bb09c6130c62089f6809f00440368007009e016c033c43b08721eea02dc077000e016c031c4391399016e2a38b3f08721a2c48e8255052d013e4968eb716d22ccc4194011800e2cfc346861900c6013c2b182c3000e01b459f868d0c3222546668b6d183a02d40c480ab0f9600444fb806713762b6421780e913ea2a4c06a838700b60e6a008c6c90d8e151c2378d0103160ed41888011137610bc1ed404f8ac6001c0368b3f0d1a18ac30c84111762013c031cd610872221a027c8330bb224b2003c06d167e1a4c2d8868d0cee199c031801f000e013c040808707a22cfc346865b0146069410982d507a209f40d680a901860fb4194839a814739341338b3f0d1a151c2398cab0a3e096412b8715167e1a4c2d8868d0cee151c6078d01177610e4197833901461c646f686e8814707ec0c886a1172902063a5874f08e637b45c181b50dde078c11b82530e6a138c2618c410e91013e0278081010f10e421d86d881032cfc34685470102021c03b875e810f0f44237851f0e2d02061e88547167e1a34239851f08721c3a027c74b1c72013c03bc4df034a084c050404f8a8e2cfc349866106aa13cc239868d0e92013c28f8710809f151c6808c0f00622cfc34b863d0d161884346862b0a420f5c38882dd150232d45b481e905e20a340438c7c800f018c00f806d167e1a2c3108cb1009e10ec00387a1000e028c036804f08762cfc34586211962069c3d14007814601b459f868b0cba035c0278c8507a2018c00f836f05aa01dc3608081034a27c4003824b04b2095c13e80a9016d0206036801f0d82020459f868b0c4219fa03bc0a3009e0f44031806d06de069c65580770496096412b81a504fa02a405b84390d8502de1e880d7167e1a542d9868d0cb6151c1f680f1004e1b6a003c54701ae2cfc345865d07ea0edc31086930b621a342a68687051e0b8423a84770cea001c11e850481030f4459f868d0a8e11bc68083390d0e0fac12c82570db501de2a380d700da2cfc345865d07a20fd464283b7009a1a4c330868d0cee13cc0d38cab06a61b4412c8257010205540ab80770cae10b4221408181ae2cfc34a85b30a8e12cc07980b70101028e2a380d700da2cfc345865d009e0f441fa8441014610ec59f868b0c4232c405fc4390f2d028e2b184111ce6166c5e1404f80da2cfc34586211962018c00f804f1272069c49a408181020e8a027c56300da018c06b80a3167e1a2c3108cb1003e1a5c31e86930cc21a342a384111ce6166c02784df19c2387c1a5846b0a5a139c11b811b017e1a1c14187d2817f0f543d5892e809f166c06b8b3f0d1619742a3836f017e0fdc1fa834d08822f0c2cd8b3f0d2a16cc2a38cd31a020ca41c58469009e2e6205fc267167e1a2c310868d0cee151c29083d91c1a045c6698c0f1a022eec0c3854701ae2cfc34586210a420a3c0d986930cc20d542a682e11c1a0f5c1ec86950b661a3433b8c0f1a022eec05f80310bbe02042e34117967e1a2c31085210a8e38341ec8cb104ce1a3433b81211266303c6808bbb030e02fe2a380d7167e1a2c3108521051e06cc349866106aa15341708e0d07ae0f6434a85b30d1a19dc6078d01177600c427885a70ba202fa051cad9082239cc37240638ac60b0c03183d1022e08fc0518411087210b45a0873881472cfc349866106f2028c56c82fb0a8e11cc2748cab050a12921bcc7610e020934655423f822e018c2b182c300da035c11f81b900ce2b6211fcb3f0d1a18646b08e93034e338a08bc0630ac60b0c0368b3f0d1a18ac2088e7317622c8c08b823f08de11cc17d8e8f1a6206245d1837885f722ec37e423f87a20ed40adc4390ded045e59f86950b661a2c32e843b01ae321456c8dd9009a0eb40718143029217940468ae91632045c58840638ac60b0c0368b3f0d2616c4346861900c606e4090841108b6189c0338ad901ae1d3c37c8ccd16da00b448b846108c62c8c579808902b5019e0a181491c1204f458c8af311f2092462d406380da2cfc34986610d1a19dc30c854700c608fc3a5874f0df211cc27984e9187606d46668b6d076a1294251823d02e200b41ec8066847f2cfc34586210a8e) (ReplayFast.packedGroup 6 0x19e008800708aa277202dc0b5126d013e4b0843912e10046003804f00b6007c050801100b6069400f804f000e34bc6d385330a5a1efc0798b4d16fe11344ce405b809e00442a380070ac60b0c2b286930d2e16c431e805b00da021c05080cd1586019c3b28d3d0476139c1788cbd05b62dfc20a40a1878a3a9c2f487cf01423252043c04f0022021c69881891746339a043c011009e158c1618007019a2b0c2b180f3082a113467387d51a1e3a1c59289bd0f9a1064590406d809e0044003811509c614f45be87be80cf02ec3c2874e80b7151c2b2868d0c32013c02d871f10e630743d3405b88761ddc36b8b6c809f001c0088087009e016c00f80670a8e159434985b10d1a18ac0c8836300da10e421980b71d6e2a045df8842816f03bc49240678ac605da02dc04f0a8e021c2b286930b62001c02d806716fe19cc16d84e71d2a2f040a8848f077a140c62540678ac6034c20a405b80ce013c2a380870aca1a343158619000e02dc753805b111502de753806d816e0d8464a8b83071a2edc24140678022001c2b182c3022a138c0338152809f151c04385650d1a0044003804f003e01b40c381918b2211341ff8b58830f19dc0c387b10866205c4c2862f1221061e409897312de18bc485406d834a01b20bbc4e303520b540a9c53d16fa1052027c5470aca1a3430c8007009e054c74a842d10ee358439141538866054c43c404f809e151c04385650d2616c43468619000e05dc339844d102625cc43984e7049a09ac262891708e625ba0bbcd8712d5013e2b182c30a8e021c2b286930cc2004429e80070342138c58680670a8e04545be804e82a7358439240878022137c4c48563000e004404384df0f9207dc1618b110b1e189c0e1815307fe19cc22681579786142c6bd415389be120c20a8453023e349a043c1a1161a01b408a808681df37b44074011802203bc66880ef0022151c0038b4301e60b02077c011000e054c0778a1682a7151c2b2868d0cce310c0ab82c0822f10cc4ad40ef9d2a33d2030cb3f0d16151c03040878586091427081d9010d018612682968023004459f868d0c5623c4003801100c22cfc34b863d0d1a19dc2a38563181e03bc08b841516fe19cc16d84e705e20bcc6ad81fd0ed2054c37740ef8a8e303c6808031167e1a3433b8bbb08de199c1f78157058209a407783be82af0ffc50b40b79076176449a406192da151c2b2868d0cee18ac409890b03ca131c05083948023004400f80b7167e1a4c3e881170582151c68085b10cc2055c03087d282af317c6b14117800e03ce1ff87be816f004400f8007022e02dc16080f30e92055c5068e951c9503ce59f86970c7a1a4c2d886610d1a18ac333819f05a6151c6808d83138601844e384e1197e0efa05bc011003e045c00380f30e9202dc0abcc4f05ba24ca079c36f167e1a4c2d8801f0a8e001c6078d01006203cc1ff89bf19fe27a420b8c95061e3602079c0f30d25055612284e10b1e344432f41178a8e25b44b7846f0aca1a3434986670cee16c462089551b06254c07984c312e503ce0cf82d3048a3964270865f1672139c28a81da81df2cfc34586210d1a18ac2a3825515022da40f4851f1c1a025c6d240118a8e001c2b2868d0c3218ac00880ef11e2151c2b2868b0c421a3433b862b0c32199c1f78c4116d603c43f985d910cd03c666780e681df25b44098ccf10e5028e19587f081430e345db40118a8e15943468619000e0284051801111362db436f84551c9500461f785470aca1a343338b6b188207ec34586210cee18ac30c801101cf00c45dd846f0a8e09345b6818b076a383418880910b52169c30285ad083610746be84c7150208c40f540a38146270405bc3ff1419028e1b785470aca1a2c310868d0cee186433383ef08de2eec6208b6b01460ffc44540a38062151c1268b6d03160ed47068091067502862a385650d1a199c4b689551b06254c1ff843512d5021e12284e10ba9001e043800711b1021e003808701ce27ea043c0070142007c2a185650d16188405180ef010e150c05b856481df10e44b040a38e9a028c4b840e78872274205bc68b0c4232c405ac439124d028e65889368143001c46c80070ad61a3430c88910ac60b0c5b686e1014227143a689fb085e035c5038ad901aa038a050c6191ac2021e21c873e8103360c466407787a2151c0c9406d89c6126429a80a080b709345b688bb07d232aa027c9e90a922792003c563000e104a024c4731bda13a440d8cdd106500461e08880800f004400387888023013c02d806d0022007c00380490a86159434985b10872236c3ff8ded11ad0126008804f00b601b400f800706de06a42a185650d2616c4330868d04ce01dc1e8843308721ac446d89ed11aa235c6e38b831b021a1c680832f06720d540bb864307d61c1434b863d0d2a16cc5b2804901e101de2a185650d2616c4330868d010223ba027c0070f12001c02d804f000e004400f805b00ee0f4416a85430aca1a34219843913da2354469842d0d0e303c1e388d1049606243d5827d1b9e1124663405b80da004400f8007147a239c23985430aca1a4c2d8868d0cee016c4758ded100206a447288cd0986340202dc54305aa15943468677119a016c4008d350b36301c4728d01074a264c458405b976210d44714011800e004446f804f8872))))) (q (q (q (ReplayFast.packedGroup 6 0x15e166805704b60222078c22f097103be0a4811081cf070c0ef40d3820a09fa05bcb2315260ddc58d40af95522b4c576812315cd028e5498b2306ea2c7a04ac09508260ad42a78eb2812b025420586e28143028421d81aa814318e43ec40958f820acc5b0408984ee09e40208b548103222444b406d901a10b4405404983ce0b7a003c0070f12001c0248c2900c335d4500405b8f1e10c447a404f831231a2024cd35000f018403680490a8e001c02785670d1a18ac3e2816b018a0b5402d8e2102650186024889100c21234027805b0a8e159c3468619199a1a5c31e862b1a8a0222030c0490f8a01b4040854700c2159c346862b0092001c0b580c505aa04cc0898a81129201842a385670d1a18ac0408007018a01b40b582d50266044c54086670092007c6e587b51299020600380e50092020403088911746151c2b386970c7a1a3431583990a8e159c346862b0d1618841268b75174600b47068ca703161aac40882dd16760a2c2d7828d044a07b42ff860108da02546ed40898a8e159c34b863d0d1a18ac5d1824d16ea00b416e8b3b0bda0bc2040c08100921f12040c0490112001c03680610a8e159c3468619010230cc31581131502249a044c0610a8e159c346800700da012430c80811866151c2b3868d0c56044c5408049087224da040c0a9018a36a2036c081009201b421c808180922842030c04f009301840248403000d01863df8a170093018405080890102151c07785670d2616c400383c50b22102402483f9087610e41f285f7016e1d9a030c0a3015e018205bc55701f5028e044808108b6151c07785670d2e18f4346862b0cce001c66987bd1a02105c20482c11b062d0c21f83be81430204030853f05a6028405140af81e6001a051c06105a6022404080610a8e001c66987bd181e11c40c4827d020e09da044c06105aa0204003816b018a04cc0a1813901122e1415b811081031efc04080b700c1020603080ef000e028c3df808102a5028e3df8089800e37dc030407781f61fca030c08919ce02240738061014601da024c3f90f7a11242c885670d2616c402487d30aae32bc07d84e71856208203bc0ef0f7a11244c3841708b614f4246800701ca1024057843b087201dc0a884b716e102be2a385670d2e18f4346862b015e10f421f891a815f02bc3cc40a39746062404480e700c2369c4c387bc80ef151c2b3868b0cba1a4c33087b30f8601dc3dd408981ce01842a380ef0ace1a4c2d880070112028c0698e970812055c21c888900ce03c20abc88511020dc43f940d380c2034c07340a38a8e159c346862b18f20b5c051408981ce001c090845b00c2123407780e50812057c06981770112055c21c842d18522092044c5470ace1a2c310824d1c1a1a5c31e86930b621a34303820718ea34f459e808909da13ac34d41578242055a0bbc36108722404417415f97460624003816b09be369c6978db90a5a2a8c54140e78f7e158c206812101ce0184246854701de159c00380e502be222c4f48ba3031205dc4f284bb0aae15cc07d81570866061e21c882682ef151c2b3868d0c322db434985b10d1611cc6f68cdb07d2055a0afc2d700c2138c0738563161a06840ec823713ca06d44f440e781ce1efa0abc0af1015039e073888a81e3151c2b3868b0cba1a4c3308885110e21fc03b888e81cf01840778ba3031234c42a385670d1a18645b68121091a1a2c00380e513ca11cc66d83e9015e24c405ec435123502be5d185470ace1a3430c8b6d005a093434586210c563adc16e8a8116d20a340498173032a17bc05e406181de001c0ab815f19ce039422d8cd30a8e159c346861916da2e8c016868b0c42093470686970c7a19dc315846f1a022eec0788d59031601841da843d015e10c409580e707ae10fc5e085a505c2180432781eb1ab60e44263415f82be05dc446889a82ef057c0ab8007081205da051cdad01463adc21c87f282ef151c2b3868d0cce34041e0888282bf001c0ab854701de159c346861916da02a4072812101e2001c2a380ef0ace1a34315815f18663884491415f8a8e03bc2b3868d0c56248c75b8ce91071055e0ab877902ae03bc00380e50efe1f74078415793c60484077800701ca222c078c547181e340401885670d1a19dc5dd846f0d1618843158619049a2db40c583b500c2383407883d707b21a420a9c9291d6e21220a8c55708e214e208ac3d3180503be07787a481e70c6c0d285351b4d03be05a8c2912b1034e29e80bb85ae028205bc945000d02d66d1896b0872256a040c5470aca1a34333815e80cf112448b40118a5e321a003c01111b200443c48081000e0644033408181020b5463c8011000e020403380b5003e02dc21c842d017619e43478b7911ad02ee3ff88d5115e23440f2869d098d02de40088e5116215ac0f2868d0cee356c2738672816b14fc63340818022001c2b182c3016a020405b856b0d2616c42268ea703ea245c3f48b10816f004405a80810ad61a5c31e80b708661c2c45b885b01722b3205bc93d11d502062b182c3000e019c2cd83ff0102137c3e488a90ce611340e18156816b001c08a8067010214f4050c4e316f902060338007002215ac34686190102239442e8cb70e1902062b5868d0cce0ffc1608c430101019e69a801180ce00443e24087942210e4036c43313cd) (ReplayFast.packedGroup 6 0x9ec06380c101e1046e29a8c72817f02fc12d80651bfa047c05f825b00ca046c5d68189024a2d1472541259a0a10b44ed411f817e156c12d806502362eb40cc87870192030c15285630a7e047c092856109162eda092c55b1d5a104208fcbad0a7e3a2208dc0bf01cf3a6c3df40bf81ce01fc03280bf018a049208cc449023e330400e80171bad031616a80c4817f01fc05f40e780ca01fc00387bf0232155c27d84810236330425e801d063a07c4073411980fe01943df8121000e12fc4df89e91a6a278c4f284170ad62d14346868b0d2e02d40c4862b0c4218f408c8d8902e5046e24084fb0aae2d1c74084d1029a173a08bc11712a9019603f82a300ca046c0ba40db8ab2036c0c14175800e163c74687be823701fc151800700ca136473f811b0f790196151807f056e0194092c1251246334c7258e9507ba3ad4742825505ba305a092c0bf02ea38642a38c4d0ad21a4c34b85b10c7a04944848439121504962c881251236202c2178b3d18ea064c49741258b2210b421c8809024a247a0c9c4490d9905d62c8800702ea256445f84491d2a311468d868d0d261a2c2d886210c1e151c379819312aa1c7c4b7866d18920b6c1d38dc90b11064e21c83d10326257a0bac007097e05d437d8c4b0ad23a543458621035210e447589fd19621d3a0d4c8db0e8232c44e94175824215ac34686930d161a5c31585b10c4218f40ba81ab00c220044668067167a06a447341ab8a8e0b7408c8d2519f905d631581210b2210b421c81191aea1ffc092c4491d1504662a3825516d20b74540828b182e3494049c09302320b8c0ba40bf8f4a0f143c4856b0d1a18ac09280bf0f3210f448d40bf887602fa092c547196a0b745408d25024a228a0c9c46d0a3d01964f489e3054634d42a385690d2e18f4345862100fe001c25f82b7016a01940b98b6905ba0a2c69285fe82e706ac21a8097887224c2032c5470ad21a5c31e868b0c421a34315807f0546001c25f846d18922d1401881931a8a2da454082550a3e0a2c0ba806502e6025c70683111749064e15b81ab086a064a0d5c809124234b438741a9874e31220d3c1e50ec5067621c883e83270cdc4984191888e27820bbca1d087227ca0b5c1290bcd05964ba843912c9057e26e825280af0b4c255403d807a015c53f41578e5a0c8c3984153878e112c65041518b2e15ba091c4671d51042e03a8ba6818b03140b589428203001c4f040f183e203ca044c08902a103be5c2810b0271034e1c98326819704140ee409f813e286c198833513dd027e1998335139101fe03f80ef0812006a03fc2b1059a39c416682b101de14fc03f8bd9176a027c2cf8d4a813f0ac403f82cd01de09fc0d1853f04f203c46c785370f7a0e4c214407f80fe067c15880ef0a7e034c03f81a301de032c04f809b059a0ac4080859f08c605341824101884a1ef2078cb9b0486034e5e6816d01a62d22077c07f033e36f43df40e7890e135a06fc42d11fd034e0a28630816f12045ff40af9822288203fc2b1059a30b42988b2c80e31d0c21c8750803701fc038801b059a0ac42018089806e017c01a827e80ff0ac43df8071059a01fc0b480c51bee185203fccc1002e017c038c089003602bc1588bcd1736167c166853f00fe01c2057c0890562006c0578169018a037c08840af8562006c20a8553184d02561998335104102263df8e1d0f7e167c15882cd0112059c18540898f7e022400d82fd0b3e0f2c718408985620b343df859f02ce0c1203fc50f089e2e0201ecabf01da03ac55d401b859a00f4158801b0112025200dc2b1007a006c2068b9b03a236242094071829a2d6201ec01b015e0ad4038807f173605b4166827f007a36da03fc01b019202bc03882b5179a2e6c0b6821500fd01c600d80af0b3201c420740af803610342cf841300e305a406280ee80af2a2c542401b859a14fc158801b00ae30b413f85310a6a00d40828c5680af006c02b80d30825015e00d82cd03a20ac44d680890819007e67c872c8037006c15881e10332006c00f82b101ce104a00dc2b1003e0b3400d82a1131a054415f84128037007c20982b1003e16646a08167003e0ac41668c270a6209e40d180cb01360afc00d8369034a0d04038805705da0fe40578a9318ba2b4a057ca93024602ba00fc2b1003e0a84732825d016e091c1f381d6816f007c5ed8157020210342cf8e6d07963a8a00fc01f059a14fc05b859d17c902de0cc82b1059a02dc4d6840d01cf0aac15f80e6816f069405b81c51b7e007c29f840d1c7e167c0778341018209cc16080f107960dac54d412386e62bdc5758123156103c619080f10a5e0f2c54d8bb3063e082c26b40b788161edc20583c905620afc05b8d7f014503ce19084d0803f0b3400f80f302a635e41588b5704fd055e15a8c270a6230b2079c0f3006e054e079801f08260ad461b82ab15fd03ce00f82cd0566054c07982b30b3a0b340e881650615054e00f8153020235e20a9c2b30b3a0b3413c853105762994077c2b3059a03bc18240ff86e62c2a079c27f01fe2f2a069c2b1059a02566138531006e09da044c2b3059a309c082853117dd007e04a85630826025400f82b3059a034c1598563059a0744079401f856602541668089185a2e1c12e801f02a3070c0ee40f3935a1032044c1a5033e02542b18d770819)) (q (ReplayFast.packedGroup 6 0x8e411e83d90a0613bc2e34157814a0b041998c490fa5054607d87f4828f13dc664412d81e6001c73f87bc81e703cc3df412584da055a08bc0a519a503ce09281170ad61a4c2d887bd09ce03cc1de85030789049609284490f7904962cf811f85d2162208bc7bd0efa091c2b1811702370ba46c241178892059c6e783c71d0d038624680e0821716446e140f38b3e28fa04ac095189103c627d8baa81c30ccc16040d385b626da064ca9b021e0822052c0c9161a019603280c90abe34c423c80a501a634cc0df84b906fa355a069c0650192157c69880a5037e34cc18a8deb13ae0d0a064c0e101e6034c64980c90fca0602064c563014a038406980c91a5e01944df849d093615cc10f841104923a72064c0a501c20324649856b0d1a1a4c33b85b113d2021c4f283a1022e37b470140c980ca156c069833f01c203cc6498da7150e14d44df853d01aa0322069c0e100ca158c4df84150ac6101420640bb8b223a92052c065192602ec07982d101e211e46998aa50abe388c0fa80d3067a14f413180a5187104160b4830a81e301941728065054e03cc1688c930606164c07840f38f7e038674d80648177324c03280bb05ce314c12384fd0abe06fc1538d331332038418a40f18ab61612069c261038102ee2b180bb00ca034c154841481df041407740d38f7e02ee05d80650ac60b9c209816f096102ee3ed8064816f03bc1194065817634d405d8061016e324c003816d00ca02ec46c84491b9e0ef42b586930b62201448b8d81129502ee05d89bf01a602dc64980d5000e03cc71140d381e226fc05dc0b70a7a02ec05b85470aca1a3430c8c93000e034c08d811f0fc605b416885471b6e2e14119812516da283c096842f021504b649780b90e250496091842f085a2082091ceab1049047e64980d313b9046e00a8c9f01a702dc649800702da01942a385650d2616c434680151b9e0ef408d80a901a6019c28184e717ee14bc705811318ca1a4c2d8868d0c5622446c0886b0fee1f1a069c62b0c322db4069411b930e36dc256849a81a71fe4448886d03ca034c089850c81e3324c05b8161000d019605b80f105a2019208cc91f021710b448d40f389c611fc5e3806f1b3503c626f853d17ad02de03280b71a5e369c54382471c9e11f46d98039070a0d0a05bc7bf192601943de80b700ad036e11482ef02b9034e5de82cb04aa217a065cd5502fd03265e38bf2818f1d741c78742818b10d470040c38a8e09542da40c18076001a05bc4491c2902261af80b680af164c1748ab8807716442288c44803314bc72e40159aa200ec00c8be9002a032c69c40199aa2030c29f801905aa2df42c880570076005406280c1034a068c27280c7011219cc22685091785022620983c713c202246e740c785aa09e469585311545030600a803b00320b54065827680af015c00a8d511a7101fe2aa815080af006401d811900ad006601d801880c7027c4dc40579aa2015a00ccb61003100ee15c80151a7200ec5bf8015057205140c8403b85460adc15c801500fe031c01d80c105aa14fc5be84dd1852018a060c2b9002a030469c40c780e2059450a8435018d030e00a8d38818300ec06080c905aa14fc5be80630112373c08e8122811311242c8812d01860222060c015057234e401d82d50182067c13e82b9002a032e23889e081830adc6d5803b05aa03040d1810a818300ec16a859104fa14c455180c10265031e4f5892b11ba268c4ea40c38a5e382a060c463011304fc2c340638572015e00a89e0808705140a3858680770ae400cc6e3002b0054169819f007609dc29b807f11da001c00c804314f100ee00a807f11da001c00c819f115629e401d81cb00ad00ee27d84890902155c29f806304e200ec5f9406385a609f429b804388ae26542c54019802a23b403f800709ba0b4c0cf80c104ee14d40218d1d176a032429f8b7d1b120974061808906ba018c00c40c3802a23b429f807f000e1374169804316fa158c0cf80c11b121042060c01518be010c00a807f11da001c0cf853f0182031c13880c901860f7c1908d91197207bc62a81cb02bd031e06082b700860054476853f00fe001c26e82d316fa067c2b1827d0a6a031c0ea845509ba2e9c1068e5f09aa2d741e685fa818f00540cf82d304fa14dc476855900fe001c26e822302be01bc59c8d3b08b2076c02f835d0cde0ff2060c01511da14fc03f800709ba0b4c5be8563056e104205fc4571b31010e3df801500fe23b400384dd05a614fc5be4015802a02fc0218a130af62d4a021c0bf0ab600540d282a317a6096c29f80430cf603043f68342818302fc12d80150ab606941518bd300862eb414c40bf802a069403f80659926001a00ac0bf0c4e00540328cc3017d019600a855b0182096c05f80650ac614fc06382a50f0e39dc31b836d0392104c739838a818f039c00a40c1802a02fc66180150ac6030474d841081830054032856301823a6c20640c184b62eb420487be803326fc1f180d2802b01fc00380bf0032005405f807f000e019429f8cad04f62eb400380db1cce001c2b180c1030614b463940c19cfe104200ac015017e01fc00380198a7e00640c1852d182636ea00cc4f70b1e1e6c10584570a0e36ea00ac0bf00fe001c03284d909ee030400a801904ba03cc13d8b470195030626c84f70236) (ReplayFast.packedGroup 6 0x282082ce9b0585031e063876280fb035c03e81019d36001a06ec4510b360384234407d807203e41748b7f082500e601c82bd0816035c1568100807300e42ad80d701f2137c01c852d0932125c5af80dd000e01f206ec02901f2038426f853d00362d245938111048e05246c2403981f2137c01c8497002a00dc1a184510a7a32ec70840398052114407080d70b3611e401c87bd01ba357403a85831772041465d8178820b041c4d0407d8816278201cccc50816011407a40379b3e1262014c0f909be14f401484991a5e14d42968039172100a601b81d10392074c0d08b851b6a038426f87c901ae07cc27f8b0700523274561402996222c545568c31005208b403e403781f21144070859b006e34bc5a5846881f311442cd80e1078e11a2070c1630b36137c233851901c2301c06b84cd0aea091c00a82d881ef071c18a40f5814a2782070c451027e321c2968da681af166c649853d17ca04d4107409381f2024a069c1871209026e019809a819f101c01640c582b61be2061c01d002e06ba05fc08317ea009432840bd8aa230f425d856f16de011430840b59962188c2ec40a78286052c6a38424810f023c1f8844518ed014e0298b89030500d604c803501ea021a04bc7570ea5024e04c8d06812300540664087802a033a02cc047075e17242de805880df04a42f18dd280cb29442be402d812e021c016806f016a02444f4823b002a222c0328d35014e0862043c02d00de02d404889e90476019469a80871c92025a048c015111601bc05a80651a6a09340168093000e021c0488d39012e07945ee862d0b2a16dc4f1861b046e137c66685130312139c6d3846b058d024e0498e2f1a71029e01681fb031204cc64989e28127005444580651a6a00b46538ba313c60624649409180de02d401680870bb2025a032c02d00de02d400a888b00ca34e466c89e904760abc0fd82491629019601681fb0ac602fc04b8ca70d1a278c30c870300c901be4df87bf005a07ec0b04049840a306c304402d805a031464b80151a72012405f868d0c32025c4458629015226fc3df845501a605ca024c067017900b604b80a7018a024c05f868d00de021c33b862b0c3226fc69c80150ab6222c5cf8189014a278c0168c89176e114c089838d1bbe17746be402d814e031404980bf0d1a01bc30c801511162e7c0c486290cce021c69c80a513c631040c580b50c56093c0248c9b0d260a0406189e5005a03840938410805b024c0538d39002a031405f868d0c32222c5cf8189014a01bc04386290c56326c4f1818b0cce31041f5846f005a1a2c35e89bb0a8a376c048831118422d8a061c667031202944f18c4107d600b465580910622030c35e89bb16c6168c1a885f5036e18ca061c7bf05ae2f140aa89e8817f15ac69c406f89ba26fc3df82d70c3218ac00a888b173e18a40c480a9020a01bc110813703c632ca037c06f07c602fa049c9bf082e02d40538d390f7e04840038d35097e151c2b3868d0d1618ac310809705ba030c59d8a8101260a2a06acc9108be1e0a05ec19313c5029e06280a7137d025e05e80971241029e05380150f7e316406a87bf05ae05fc08e8d48814f1efc16b853b0b1a3a0a007c53d02d900262998535014d001614080d706de0dac0728add027a03dc0048af7158e03b454b4003877212840028235001e000c71b835882bf136c153815e832f079432c86288327068405241918312029209ac13509be166c28884cb0c8e12645a880450322108409d8ca08323112c212819b07c504d609a84df195204e61c1869e826b137c654869f08f62f7a04dc139026a026c00940bd886602f20c3c18d030d063e1328364830f0054430418387560e7c33541818ba619141f883b71ca231da0bfc13f02821a120bdc50b0bb505d6628839682e73a6c703416f8b2e335a0b6c4db169105a6239867082cb091c17383011831057e60c82e70282052c14a8df282bb1bc40d3871a820b0984082414786822a6a099c88b031a0312082c1970375034e16b8d8c816f0cd41998954810306bc0bd868880cf00540334069829a051463f4067822e164c0338243016e020408b856300d102de16882bd0209019e2b5868d00ce124408b80d30ad61a3430c882110121ffc2a382d10c5238f405480b70dd9034e0ab80670ad61a3421c8491022e20f440080d3086a20da069c24d0a8e10e4248880b02da18ac30c82d10c5202a475581331b9e044c1de80d30591019e08b806711160206121814680cf222c0ab856b022e0204442889310a6151c43286930b621a34333888900ce223c2368e748103045c0b681570ad6164c21c87f31142215443385470d2616c4346862b0cce095404084491b9e019c1de889d0a0630145f684e703fa38b42c440c5818a061c41b4157822e055c17485631ace395c2084157822e091c0a3c2e915f9016e5d1805b086e10ac3c64117802a045a096c4d9028d013e02780f2822f03cc0c48c6919cd03ce08b87bf1d3603ca093c2ad1ad103ce3df812d01e603040798157002a1e243d28ce70fa6151c1268c6318922e8c5bc818b031e11b41f5868d0d0e1afc3dc86bd0c560c44048812716c62a041df4157802a03cc0ab8439087a0f143c4877b0f4a1f4c35386a91a420ffc1268c690316063c6248b7908da1f2c19683a70d1a1a4c60286870b62))) (q (q (ReplayFast.packedGroup 6 0x2260c4804396e62e7a01fc0db01ae00fc4da8919049e0b044c880a5031209ac30f84350d2e288c2b3403f807e010c16889e1014a062402d8ba301c603e404489a7100503e64d388b481c7134c47d4089814a06240cd8ba300b607dc168853d0b2607942be849516262e7c588861d054e182c1d488d08087010c08987e080b7136c23d805b0d3d010e01f80a50312010a02dcb511b29010e2c984ff1746016c2ad82e718a60a9c0af804303ea2c64588835b15d20b14583405b8112187c34b805b01c3146c2b34089973e2e8c45a403f807e28d404489a70fbe3a6c21b8a2a811302243ac840901a5022647b8069983e280a01fc03f00ce23fc1268847031a164c66785f90c3a185c0bb8663173a155c0448a3900d22502044c4fb115638a45a38088807f314c27389a701c2211c4a0818d049e2e7c2fc861d02ee198c713803e81c3329c3b6843b1069037620487db02e5036e00a8c9e8183030401640d7819e2a9a069ca2b086a2762068c5710af20c1c34140c79a92033205ec53b082502ee14e82750d31006e00d8ca5002a18ac05d86b919361aba05dc62b08721ab464d86b4816b0024016401b817600b400d80150802102c2cb8c99016a1aec35286c90d72326c31686251962335c359401b805a02ec00d86bf085e0024365401b880e006c64c840b016b02d421c86a2816b02e405a84390d6902ee36784390d8902d65e78c9a816300544394073819a01cc526857c815304fc3d440a785ae3a0a051c0150585024636f836f06660cd409287b90162221203fc545168501f629e8abc80d3107c6178da08023119c1e74009889200242c88e63002205142134011801211242c88c450aae0044294853702e9004600484490b22379c7314009889200243428011028a01fa008c0090022373c00cc407079500260088dcf003210241e580150022373c73f807f023a240c292800880830ab453440199d36005402082c3014600446e7801908923a1c1e3838307120ffc27e80a70d3e01a42bf8145158601cc47c807c80d3053c08e80731585006600c8091002201a422485e10b222fc2051c4490b222fdc735858880d300644cb84490a5e108c00a80d1072d006600c80691cb9025e523808794de0dcc5364069889216442c381450a5211242138bf7002201fc05d84c916fa0b542c88bf100d101fe73f850c80d300446e78449084e0f842c885871aca01a416b807d1cfe0e5a03ecbf7008200446e7864d1d360f2c2038e7880f71bc43fd80b9107d01ce05981170dbd0046224813b027e0044705404182ce11242c8811f089238546e78041000a13f409c83ca80830ba42248c190d0a0104371806f80ce334a020c44905d20064643403f883e28e201cc0d3100d00de200802c805300140164009878e166c224850d17c6051400486850825002607284490a1a0514184850916fa142c74d8005078e0d0422d846708160024003806305b207ec5948b1701b62bd2004c24702350016070800502a6001426f8319026a112c2114005807e0d3426f8009006e035c0028d170082100401c802901f21144070853d08b601cc037807d00fe00f404380a300f6025c59b40a386a21d6c217873c812f0fc456f4087810e267a03fcb5f0802038c03f85551d3d021e01e80970eaa2cdc56f834f010d01f65af8d1715922b0c2b68b91014600f403e40a38522038a03ec9ab012d01ce26f859b017900fe26f804101f2166c05e804102de137c00480370a7a03e4020840106d601bc01f800516be01cc2b680150c2501ce01484df001200dc06b80051a2e0104200803901f2038429e845b17ce2c745778a8f01c603b40118ad500f6028c232807302d62aaa037c005007203e400a8e6e807f010420084df01f20dac0048037000a14f45608343002a05bc2b68e10801300140208401007203e45af800902de038a004c009000a010429e853501f214b45c8803f08fa371423c84010aba124c01c802908a2038406b845b00dd01ee3978733071e1caa037c03d012e0a6c4d5806f15f62ad4571807b160901be03783f115622bdc581807b82523182037ca9f159e2b4409485d68013010420080f90a5a001429e8535172200fc23e8dc508f2157406b8d1700521144070845b00f633ac5648b3715f22cc4559803d15be0fc40374005808200a422880e101ae137c29e859b08b6127424b852d064a15bc00a80dd08ca0014342814905ee37445c782d902422be454c8ab315962b7a002c4df0082125c29686811cc20104685859b0082137c24e80f9092e14b42b7801500fa335c63581cf0a26139c23581890072114406b868505b6051400480a9018e001437b86ed0e7e065c38740058ade100408280b5000a065c08c400590321ffc411882b06a2001205ac85310e21fc444380b510c9031e20080c7020a0e3c08888770fea21a442c80b51149044621c8835032e24ba082c40111222364137824d0c2e18842a68a25085a27ea063c0c7071e3002063c4390e8d01f626f849d092e11f43c0404180fa005401c802901f2114407080d709be32a40888c7905a20b5c31381f5020a031c587815d15222bc409380eb1cde2b5c24e8497013201045e340c798f20b5c26f80c7024e39bc24e8497008214cc296847d178e104c1b38ca2824f29f40a18ae502622a0c5c7849c822710ec505411180fa) (ReplayFast.packedGroup 6 0x13d40f9403b806e003c01c853d0af214ec539834114da0ddc0318a47007603ca02bc037001e01841b9805714d901860218a4680af00dc71a403f94ba0804531403b81de104a01bc05b007629a40ea80370af215c42bb853f14b2291c02b803e806f075429f80390af215c42bb803714b2291c0308121019a01b6095806480c3018422d85d68077016c036803b02c600b2036c05b039614ec17f80a30a4a14ac09e813f053d018629d8410808315e42b885770a7e291c52c80ed01d601940498a54800f0104003405b881200b202bc0eb03aa291a021c1d514d100ee29e85790ae214ec2bb853f00e500e601d80050a7a15e42b8853b0aee14fc53482f905fe29ac52c8243054e00dc0e581d5057a00e45308a4700e20a1c01fc0ed14aa019404c8143018d00ee29d802d08062dfc1758060806f29740e78a68803f29cc523800f0b422d341bb8a6c801f007c160800f0aa200b42cb856f080200dc25d80f71879007e016801f001226c200fc00f192e007c00782c10b1a35741fc401f801e390c03b80150086003c16089151a1600a44cd801f10de08ec16e85b71c920bc40f188910c7637bc2d884e71a79007e0078915003e00b40608009007d007e00782c10052266c11d853b006e2d8462c801f0a9e00ec0364043806e003c29d87fd10a222f42a782c118b200a400f8d0b13362d84456803b119611cc27481970172231a01dc23b0f9211ec649869f18e2391c6ca81891be22e7c04e861914f6357a01bc057134a00ec02189510af615cc03c8439006d010e037800f0ae6158c04a8009008610bc02d4095801e335c464406f8af6015c4d2857300f201bc03bc819103e002440e406f801e015c4d2857b17c2266c26d823b122a01b672487e7001226ca02dccd71189015e24682c08077325c007c98f000b00b474d8057000a1644007856300b6029c0308403001e015c03780050b22016c053803b1aba158c03682c106d629bc53480a3068229b4064837311d2291a036c59100b6029c0078563081201860518a68800b01dc030856b0d1a186403785910012003c00280a512b2312c0c480fb173e01b203bc56b00de1644004800f000a005474b8077085a054443b4077800a005403b80b080c315ac34680150012018464f8cf5014231a2037c0051d36164402d84f712ed018600a8c9f1c9612446b8405780121ef2002c015005a002464f809500de001401685910ab615042928057014e045c0798189172622e202bc09500de015c01680090ab60184050ccf31c950256037802d0012156c052818900c32e8c030406f8a9e0382002c54f0ab2155c2ad802d00ae002402d89ff000a02540bb806f0a8202841608c0d066a199412680de814300b4004805706de00fe216803e812b016c0048015113d016e0078006800b00b400280090a9e02bc01680090a9e015c00a889f005a00242a780570ab6037c01680090a9e156402b805b085a289a02dc02d0a9e155c0bb800900ae016c2748c0880b709342a7855702ee00b4004855913fe150402d803f14720d440b4405b885a015e016854f01ba0254052855b001e001c02b802d0012016a02bc0950326153c0168591012a357402b4095805a00242a789e1005a0024681855b001e15042b4868d000e00b42c880090aae149400a81170142029c16080950922327a04ac0951075028601685910ab6003c00381170a4a029c00a80090a820dbc01f85670d1a18642178c9f1aa60182037c46d08e62902033c0cb0385015e00480a0801f0ba401689a900de019c01680050aae003c02b406f816a1ef2033c0b500de019c725406f934e039c03740b1805a00246844037806e390c067896d102625d465380b0819f03044ba81910ad61a3430c801510e62e7c48540c18b1a335c01bc0c1006e25d2060c0c112a6033c4b788c10a96159c346866712aa1b7407c896c819f00dc4ba88c10a8e159c3458621000e005443980cf05b6347c0d888aa819f03c4016403798b200dc06080f5081d030606080cf12e9030606088c101f302940c48015174621ca060c0cf12ea25b446085470ace1a2c016801500120ffc4398115049a148c23680c112dd03d6004895881c72c2407f8a8c81c300b406ec00913c1006e00d8b6281b7006c31f400b8036002a06bc01b0b8d035600d85c481a7006c306408980362e3203ec01b16f501a6230802c809f37546aa81f88093153c31a8c4709f211846b784b4807f00fc02780691476266c203804880d300fc02780290582033c4f0404f80d2013c044889900d2013c03e87ce811301f4044806701a501f600282c1078e384c0ab807c81130a9c0b2407d800a1f7c21d8a0280d3013c4cd804901ba019c51980a5127e00544538189173e187c34b80e0809f312c027802d025a0402027c2c1132200144d7404993be28c201fc03f0086064c06b803f0086012406d82c1005a01a402784091d36164400380a314d2029a034c9d90872280a024c06903260124069406981b601f455082cf00ce23dc034875880932a84033404381ae278201fc03f01ae036c0448043108e28d44a08983031a093c11d8219009217e447f8a39030a05da044c0d701b6010c0918ca71c95010e07a81890086211c4a089830476012402d8a3880870624044804310190226044805b121e08ec003855b01aa288c016825f0acd)) (q (ReplayFast.packedGroup 6 0x5ec1e540058036153c10d840108a2321c2038009027e042c00b80050795006e200840b080e00cc00d80018012153c0248cd90001006e2038401081600cc00e85970032006a00ec0090a9e05bc58680018002076a00dc00f00660d0454d80118a9e005466b80108003000403340178002013a009c00116cd0046000818e8017000423240078002085a002c4f718f5000e00289e08003000c0008a6903a600041c0838706de001c53b800114de29b452e81cd1bc62982003c00114d2074c000800714d2043c00580050a7614fc5338a5d002201ec1018b85149500460018001000e15c42bb83890a32002c534810f0a4e0e1c29283810f3a299c0e68a61044e29bc536830d005e29cc1d6808b14ba0dbc2bc821d1916006c1cf8a70801700b40028a69002e00040018389002214fc29d80350026002c2318e1b13c1002e2b8800b08d1005e0878000800729a4000810f002e001453480010af214ec29f809b0166000c0084017800a29a400085790a7614fc0848b5700be0044059813b172d00462b885770af20192005ca690002001c292852b029a39ec0684003800214fc08180cc8003000429e8341000229b429e853b001e001404f4001800600041e3802c80070004003867c80030074007805b148e007c000853b0071000600f8025000e000c5238085003a002c008853b0a7e005c0108a5f14ae293c5fe809914a60004142828901d601c45ba80c4804314f42bc85710aee14fc52c806514c203345fe80bb1b6202641088a5514c631b4075805914d6053453a401f800629cc00580070006291c042801d002215e42b885770a7e298401385b9004201545258023003e0192013c227008e050406d8a74804b001c00881de803705c4025853f0036221406280ad01ad006e00d83eb0e69006e05c80ab003500765238003003a29ca00fc12f019900762428017806200460018a73006e00440fd8b47000e299c52e81fd14c5004601b8007148e004400b8b390526001c0018085008e299c52e8a6b004a08a40698a771916007c538836f0756035200bc0030022005c1b7801e802f001c0088037148e29740018085095216e42fe800714ce29745318bf5004e12fc27e8a768023291c0038003003a002c24f85790aee29cc0158a77095e29bc2d0801714d2071c008401d8016000c523801d095e29cc53b802b8056297401bc1c714d100ae29e802706de0ddc71d4027804a14fc2808e97045614f41208de9031a170450c865508660ec200ec0070006291c04281bd0016127c29e853f14e629bc67785a1002e0eb427383291c0a2a2452e80251bd216e42dd86450bd60c4c5388e5302fa298c0ff80bf0cd2065200bc5a10716003a008c22314ba394c0128de914e22ebc2e6400b800e299a001c01106de291c0018383002e001c5338de90b721914005814d06fe29bc1c18a6d061a0dbc53a83b706ae0fc40a48a548023291c007800b0006001c008829303b6070c00e8d2906ce021a008c0370056291c0088003000e299c52e8a5903c233bc53b802704560eec0448a54806f002c5238003000e0a4c00780070a7a076c01d84af17f600741b3402b80d229d2005ca470016127c00385270a4a00dc01f836f06fe0e0c25c8a6f14da299c1868083095216e42df86450b560d641db8a75028200ac52c403f806e002c00180070a7607840ed81bf007e119c086403f800e299c53580250af215c42bb8a5901a20bbc072810700da056201bc00314b9009e29d80fd07f5002e0018571005a291c52e802514d6001c533857908ce0c1c52c82ef006e29bc0058026806f02c429e8b4f06fe29b40078331016e2572018c00703b500ae0038a6714d6323430185f314c5009e0038a670452020c537808700aa03542df83b9076616ac53b8a71191a322c531401780c229140188a428017291c012800714ce08a429e85790ae215dc52c800b076629c472983171496145c01580648017291c0038a67010601040054003800e14f429285710aee14fc5348003008a005c1a481c7004e02040fd8a6f14e2291c5338a61009a0ecc0418227006e161c535814114b20bbc03e403794d2000c0e38527008a005c29f853d004e0d242bb808109aa291c1088a4b14c2001c533822714de29c41d9813f00820142013ca690006071c2928527008a005c25c853b000a05dc27e8e5480070f2c1bf83cb06de29a42bc85710aee291c5368a6f004e0c3401b80650006295407e853b027a00e60028a5901da01c201bc00714ce020c29e853f038e041c05d80cd14c20a740fd81211bd202342dd8c6f0b86298c03582111495000e5378003038e2982001c0e9000e299c0418d970b72060453a85d3011e000c06c8a770b0229aa00bc53d0689001e0218a470a7a00dc1a0803900ae2ecc29d803f01ca103422d80070796014a003c037007e00e402b8bb3002e14ec122824706d613d403180070339014e5388a7300a629b2031c017006e003c01c853d0a7620844188829105a01fc4114057806e003c29e803b8682021a00bc037001e00e429e85270a4a14fc0fd8017018607441a381c51a320da404b401783f600ec01b803900ae0d9400b807514950186013802514b5015e02b8037001e292c256809680af07545c28a48807f00dc01c80bc807700fc0fd8057007629bc01b803906ca2ecc1b5801d0796) (q (ReplayFast.packedGroup 3 0x102c6b280050a9e11846438cd5000e101c0148c4709ee2d84009829d0001002e2a7846119aa002c0028c87000e119c2008407134200645c28b8f0001002e002854f08c2335420380150d020b6400585090795001e174864c800b001400381d316c1001e00281a1002a102c002801708ce165c003800f080e0d04006400f85ae36c2006c017000a2d840e38597080e100400880070036102c00a80cd0a9e1184643814908ce101c00780e3007a01740488a9515b62cac0068aae8037005420580cd0b2e101c2008011001e29fc5628373158d005e2cb840708020044203800f028e0684002c005080e153c2cb80a90216) (ReplayFast.packedGroup 0 0x1680010012000a000c4510a9e00042cb8e9108d1000600c800b0802))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18917 : (runProg 6 (evenMask 217) (s18917,get4 s18917 0) p18917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18917 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5212 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,(R Z5761 u106 106),Z1082,Z1082⟩,(R u108 Z2274 108),Z3521⟩,⟨⟨(R u7 Z339 7),(R Z5353 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,Z6753,Z1341,Z1341⟩,(R u121 Z2544 121),Z3829⟩,⟨⟨(R u108 Z585 108),Z5491,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1653,(R (R (R Z7529 u28 28) u52 52) u116 116),Z1653,Z1653⟩,Z2888,Z4796⟩,⟨⟨(R u65 Z853 65),Z5629,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u108 Z1853 108),(R u127 Z3257 127),Z4946⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5258 u102 102) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R Z5786 u106 106),Z1127,Z1127⟩,Z2336,Z3572⟩,⟨⟨(R u65 Z427 65),(R Z5379 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1421,Z6940,Z1421,Z1421⟩,Z2632,(R Z4005 u102 102)⟩,⟨⟨Z652,(R (R Z5535 u93 93) u102 102),Z652,Z652⟩,⟨(R u65 Z1701 65),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2947 57),Z4829⟩,⟨⟨(R u84 Z903 84),(R Z5664 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u46 Z1926 46),Z3317,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5282,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1205 u20 20),Z5858,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2401,Z3632⟩,⟨⟨Z469,(R Z5433 u106 106),Z469,Z469⟩,⟨(R u84 Z1440 84),(R Z7130 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2735,(R Z4535 u102 102)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5564 u93 93),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,(R (R Z1759 u102 102) u106 106),Z3018,(R Z4856 u102 102)⟩,⟨⟨Z958,(R (R Z5711 u102 102) u106 106),Z958,Z958⟩,Z2042,Z3359,(R Z5006 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5325,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z6442 u52 52) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 Z2485 108),Z3756⟩,⟨⟨Z529,(R Z5465 u106 106),Z529,Z529⟩,⟨Z1558,(R (R Z7285 u52 52) u116 116),Z1558,Z1558⟩,(R u126 Z2813 126),Z4747⟩,⟨⟨(R u79 Z787 79),(R Z5604 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,Z1799,(R u121 Z3060 121),Z4895⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5730 u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u121 Z2126 121),Z3446,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5224 u93 93) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5765 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u108 Z2286 108),Z3530⟩,⟨⟨(R u7 Z343 7),(R Z5365 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1361,Z6787,Z1361,Z1361⟩,(R u121 Z2551 121),Z3854⟩,⟨⟨Z589,(R (R Z5510 u93 93) u102 102),Z589,Z589⟩,⟨Z1657,(R (R Z7610 u52 52) u116 116),Z1657,Z1657⟩,Z2907,Z4804⟩,⟨⟨Z864,Z5640,Z864,Z864⟩,(R u108 Z1862 108),(R u127 (R Z3261 u125 125) 127),(R Z4955 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5262 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),Z5802,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2346 u110 110) u125 125),Z3589⟩,⟨⟨Z440,Z5395,Z440,Z440⟩,⟨Z1426,(R Z6993 u28 28),Z1426,Z1426⟩,Z2651,(R Z4083 u106 106)⟩,⟨⟨Z663,(R (R Z5539 u93 93) u102 102),Z663,Z663⟩,⟨Z1712,(R (R Z7774 u52 52) u116 116),Z1712,Z1712⟩,(R u121 Z2952 121),Z4833⟩,⟨⟨Z908,(R Z5668 u106 106),Z908,Z908⟩,(R u46 Z1942 46),Z3325,Z4983⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5292,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z6062 u28 28),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,(R u127 Z2430 127),Z3645⟩,⟨⟨Z483,Z5447,Z483,Z483⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7161 u52 52) u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2748,(R Z4555 u106 106)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5573 u93 93),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,(R (R Z1763 u102 102) u106 106),(R u57 Z3032 57),(R Z4862 u106 106)⟩,⟨⟨(R u84 Z999 84),(R (R Z5715 u102 102) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R Z2077 u102 102) u103 103),Z3385,(R Z5010 u102 102)⟩⟩,⟨⟨⟨Z247,(R Z5332 u93 93),Z247,Z247⟩,⟨Z1296,(R (R (R Z6562 u28 28) u52 52) u116 116),Z1296,Z1296⟩,(R Z2504 u110 110),Z3778⟩,⟨⟨Z548,(R Z5469 u106 106),Z548,Z548⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2826,(R Z4770 u93 93)⟩,⟨⟨Z796,(R Z5609 u106 106),Z796,Z796⟩,(R Z1815 u67 67),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4927 u106 106)⟩,⟨⟨Z1041,(R Z5735 u102 102),Z1041,Z1041⟩,(R u46 Z2143 46),Z3472,Z5043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5231 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R Z5770 u106 106),Z1108,Z1108⟩,(R u108 (R Z2291 u106 106) 108),Z3547⟩,⟨⟨(R u1 Z396 1),(R Z5369 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1370,(R Z6842 u28 28),Z1370,Z1370⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3861⟩,⟨⟨Z593,(R Z5514 u93 93),Z593,Z593⟩,⟨(R u1 Z1668 1),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2925 u116 116),(R (R Z4816 u93 93) u106 106)⟩,⟨⟨(R Z885 u20 20),(R Z5655 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1893,(R u127 (R u126 Z3293 126) 127),Z4960⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5266 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),Z5820,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 (R u46 Z2358 46) 62),Z3609⟩,⟨⟨Z452,(R (R Z5421 u93 93) u106 106),Z452,Z452⟩,⟨(R u84 Z1431 84),(R (R Z7020 u52 52) u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2659,(R Z4327 u102 102)⟩,⟨⟨(R Z700 u110 110),(R (R Z5544 u93 93) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1723,(R (R Z7821 u52 52) u116 116),Z1723,Z1723⟩,(R u121 Z2957 121),Z4843⟩,⟨⟨Z917,Z5682,Z917,Z917⟩,(R u7 Z1987 7),Z3335,Z4988⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5315,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1244 57),(R (R Z6162 u52 52) u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u127 (R u79 Z2437 79) 127),Z3689⟩,⟨⟨(R Z491 u106 106),(R Z5456 u102 102),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u126 Z1542 126),(R (R Z7213 u52 52) u116 116),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2767 u125 125),Z4683⟩,⟨⟨Z758,(R Z5587 u102 102),Z758,Z758⟩,Z1773,(R u121 Z3046 121),(R Z4866 u106 106)⟩,⟨⟨(R u84 Z1008 84),(R Z5721 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u57 Z2086 57),Z3417,(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5341 u102 102),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1317,(R (R Z6666 u52 52) u116 116),Z1317,Z1317⟩,(R u57 Z2515 57),Z3786⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5476,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7447 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2837,Z4782⟩,⟨⟨(R u1 Z814 1),(R Z5613 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1819,(R u126 Z3200 126),Z4932⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5744 u102 102),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,Z2207,Z3495,(R Z5197 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5247 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R Z5776 u106 106),Z1121,Z1121⟩,(R u46 Z2297 46),Z3564⟩,⟨⟨(R u65 Z415 65),(R Z5375 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R (R Z6872 u52 52) u116 116),Z1390,Z1390⟩,(R Z2608 u116 116),Z3866⟩,⟨⟨(R Z621 u15 15),(R Z5524 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1694 65),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2930 u116 116),(R Z4823 u93 93)⟩,⟨⟨(R u84 Z892 84),(R Z5659 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R (R Z1921 u69 69) u102 102) u103 103),(R u126 Z3303 126),(R (R Z4969 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5271 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1191,Z5833,Z1191,Z1191⟩,(R u62 (R u46 Z2365 46) 62),Z3616⟩,⟨⟨Z456,(R Z5425 u93 93),Z456,Z456⟩,⟨(R u84 Z1435 84),(R Z7043 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2663 u116 116),(R (R Z4383 u93 93) u106 106)⟩,⟨⟨(R Z704 u110 110),(R (R Z5548 u93 93) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,Z1732,(R (R u121 Z2964 121) u125 125),(R Z4851 u102 102)⟩,⟨⟨(R Z940 u20 20),Z5696,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1996 7),Z3351,(R (R Z5002 u102 102) u106 106)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5319,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u57 Z1251 57),(R (R Z6342 u52 52) u116 116),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u127 (R u79 Z2446 79) 127),Z3706⟩,⟨⟨(R Z514 u15 15),(R Z5460 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1547 u93 93),(R (R (R Z7255 u28 28) u52 52) u116 116),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u126 Z2800 126),(R Z4740 u102 102)⟩,⟨⟨(R Z779 u15 15),(R Z5600 u102 102),(R Z779 u15 15),(R Z779 u15 15)⟩,Z1788,(R u127 (R u121 Z3056 121) 127),Z4877⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5726 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u57 Z2099 57),Z3430,(R Z5019 u106 106)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5345,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1337,Z6725,Z1337,Z1337⟩,(R u121 Z2535 121),Z3805⟩,⟨⟨(R u108 Z576 108),Z5483,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1637,(R (R Z7477 u52 52) u116 116),Z1637,Z1637⟩,(R u127 Z2856 127),(R Z4789 u106 106)⟩,⟨⟨(R u65 Z840 65),Z5619,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1845,(R u126 Z3206 126),(R Z4941 u102 102)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z5756 u106 106),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,(R u108 Z2222 108),Z3505,Z5205⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5214,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,(R Z5762 u106 106),Z1088,Z1088⟩,(R u108 Z2275 108),Z3522⟩,⟨⟨(R u7 Z340 7),Z5357,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1352,(R Z6754 u28 28),Z1352,Z1352⟩,(R u121 Z2547 121),Z3830⟩,⟨⟨Z586,Z5496,Z586,Z586⟩,⟨Z1654,(R (R Z7550 u52 52) u116 116),Z1654,Z1654⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4797⟩,⟨⟨(R u65 Z854 65),Z5630,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u108 Z1855 108),(R u127 (R Z3258 u125 125) 127),Z4948⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5259 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,Z5791,Z1128,Z1128⟩,(R (R Z2342 u110 110) u125 125),Z3574⟩,⟨⟨(R u65 Z428 65),(R Z5380 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1422 84),(R (R Z6957 u52 52) u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2634 u52 52),(R Z4007 u102 102)⟩,⟨⟨Z654,(R (R Z5536 u93 93) u102 102),Z654,Z654⟩,⟨(R u65 Z1703 65),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4830⟩,⟨⟨(R u84 Z904 84),(R Z5665 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1928,Z3319,(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5285,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1219 84),Z5974,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2425 u15 15) u63 63),Z3635⟩,⟨⟨Z472,Z5434,Z472,Z472⟩,⟨Z1443,(R (R (R Z7135 u28 28) u52 52) u116 116),Z1443,Z1443⟩,(R (R Z2740 u54 54) u61 61),(R Z4543 u102 102)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5566 u93 93),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,(R (R Z1760 u102 102) u106 106),(R u57 Z3020 57),(R Z4857 u102 102)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5712 u102 102) u106 106),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2052,Z3373,(R Z5007 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5327 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z6486 u52 52) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 Z2487 108),Z3757⟩,⟨⟨(R Z543 u67 67),(R Z5466 u106 106),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1579 u15 15) u63 63),(R (R Z7290 u52 52) u116 116),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,(R u126 Z2816 126),Z4748⟩,⟨⟨(R u79 Z788 79),(R Z5605 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,Z1805,Z3071,Z4899⟩,⟨⟨Z1023,(R Z5732 u102 102),Z1023,Z1023⟩,(R u121 Z2128 121),Z3469,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5225 u93 93) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R Z5766 u106 106),Z1103,Z1103⟩,(R u108 Z2287 108),Z3531⟩,⟨⟨(R u7 Z344 7),(R Z5366 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R (R Z6791 u52 52) u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2556,Z3858⟩,⟨⟨(R u108 Z590 108),(R (R Z5511 u93 93) u106 106),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1658,(R (R Z7616 u52 52) u116 116),Z1658,Z1658⟩,Z2914,Z4806⟩,⟨⟨Z873,Z5647,Z873,Z873⟩,(R Z1867 u116 116),(R u127 (R Z3263 u125 125) 127),(R Z4956 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5263 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),Z5817,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 (R u46 Z2351 46) 62),Z3591⟩,⟨⟨Z443,Z5408,Z443,Z443⟩,⟨Z1427,(R Z6994 u28 28),Z1427,Z1427⟩,Z2655,Z4239⟩,⟨⟨(R u46 Z665 46),(R (R Z5540 u93 93) u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1715,(R (R Z7801 u52 52) u116 116),Z1715,Z1715⟩,(R u121 Z2953 121),(R Z4838 u102 102)⟩,⟨⟨Z909,(R Z5669 u106 106),Z909,Z909⟩,(R u7 Z1981 7),Z3326,Z4984⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5295,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1235,(R (R Z6094 u52 52) u116 116),Z1235,Z1235⟩,(R u79 Z2431 79),Z3649⟩,⟨⟨(R Z488 u106 106),Z5450,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7170 u52 52) u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2757,(R Z4559 u106 106)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5574 u93 93),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,(R (R Z1764 u102 102) u106 106),(R u57 Z3033 57),(R Z4863 u106 106)⟩,⟨⟨(R u84 Z1001 84),(R Z5717 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R (R Z2079 u72 72) u102 102) u103 103),Z3388,(R Z5012 u106 106)⟩⟩,⟨⟨⟨Z268,(R Z5335 u93 93),Z268,Z268⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z6594 u52 52) u116 116),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2507,Z3780⟩,⟨⟨Z551,(R Z5470 u106 106),Z551,Z551⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7381 u52 52) u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2828,Z4771⟩,⟨⟨Z797,(R Z5610 u106 106),Z797,Z797⟩,(R (R Z1816 u67 67) u103 103),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4928⟩,⟨⟨Z1044,(R Z5736 u102 102),Z1044,Z1044⟩,(R u46 Z2154 46),Z3489,Z5048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5237 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5771 u106 106),Z1114,Z1114⟩,(R u108 (R Z2292 u106 106) 108),Z3548⟩,⟨⟨(R u1 Z398 1),(R Z5370 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R (R (R Z6846 u28 28) u52 52) u116 116),Z1372,Z1372⟩,Z2596,Z3862⟩,⟨⟨Z599,(R Z5515 u93 93),Z599,Z599⟩,⟨(R u1 Z1672 1),(R (R Z7665 u52 52) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2926 u116 116),(R Z4818 u93 93)⟩,⟨⟨(R Z886 u20 20),(R Z5656 u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,Z1914,(R u127 (R u126 Z3294 126) 127),Z4961⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5268 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z5825,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 (R u46 Z2360 46) 62),Z3613⟩,⟨⟨Z453,(R Z5422 u93 93),Z453,Z453⟩,⟨Z1432,(R (R Z7025 u52 52) u116 116),Z1432,Z1432⟩,(R Z2660 u116 116),(R Z4331 u106 106)⟩,⟨⟨(R Z701 u110 110),(R (R Z5545 u93 93) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1724,(R (R Z7825 u52 52) u116 116),Z1724,Z1724⟩,(R u121 Z2961 121),Z4845⟩,⟨⟨Z932,Z5683,Z932,Z932⟩,(R u7 Z1990 7),Z3337,(R Z4991 u102 102)⟩⟩,⟨⟨⟨Z163,(R Z5316 u102 102),Z163,Z163⟩,⟨(R u57 Z1245 57),Z6214,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u127 Z2439 127),Z3691⟩,⟨⟨(R Z492 u106 106),(R Z5457 u102 102),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u126 Z1544 126),(R Z7249 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2769 u125 125),Z4711⟩,⟨⟨Z770,(R Z5588 u106 106),Z770,Z770⟩,Z1779,(R u121 Z3047 121),Z4868⟩,⟨⟨(R u84 Z1010 84),(R Z5722 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u57 Z2089 57),Z3422,(R Z5016 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5342 u106 106),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1322,(R (R Z6682 u52 52) u116 116),Z1322,Z1322⟩,(R u57 Z2518 57),Z3789⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5478,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z7451 u28 28) u52 52) u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2838,(R Z4785 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5614 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1822,(R u126 Z3201 126),Z4933⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5745 u102 102),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R Z2210 u44 44),Z3498,(R Z5198 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5248 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,(R Z5777 u106 106),Z1123,Z1123⟩,(R u46 Z2300 46),Z3566⟩,⟨⟨(R u65 Z418 65),(R Z5376 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z6876 u52 52) u116 116),Z1391,Z1391⟩,(R Z2610 u116 116),Z3868⟩,⟨⟨(R u79 Z626 79),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u65 Z1695 65),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2939 57),(R Z4824 u93 93)⟩,⟨⟨(R u84 Z894 84),(R Z5660 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R Z1922 u69 69) u102 102),(R u126 Z3304 126),(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5272 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1197,Z5835,Z1197,Z1197⟩,(R u62 (R u46 Z2367 46) 62),Z3617⟩,⟨⟨Z459,(R Z5428 u93 93),Z459,Z459⟩,⟨Z1436,(R (R Z7051 u52 52) u116 116),Z1436,Z1436⟩,(R Z2664 u116 116),(R Z4431 u106 106)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5556 u93 93),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,Z1734,(R u126 (R u121 Z2992 121) 126),(R Z4853 u102 102)⟩,⟨⟨(R u84 Z945 84),(R (R Z5708 u102 102) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u7 Z1997 7),Z3352,(R Z5003 u102 102)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5320,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1265 121),Z6370,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2454,Z3708⟩,⟨⟨(R Z515 u15 15),(R Z5461 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1553,(R (R Z7270 u52 52) u116 116),Z1553,Z1553⟩,(R u126 Z2803 126),(R Z4741 u106 106)⟩,⟨⟨(R Z780 u15 15),(R Z5601 u102 102),(R Z780 u15 15),(R Z780 u15 15)⟩,Z1791,(R u127 (R u121 Z3057 121) 127),Z4878⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5727 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2105,Z3437,Z5021⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5347,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1338,Z6737,Z1338,Z1338⟩,(R u121 Z2538 121),Z3806⟩,⟨⟨(R u108 Z581 108),Z5484,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1639,(R (R Z7486 u52 52) u116 116),Z1639,Z1639⟩,(R u127 Z2862 127),Z4793⟩,⟨⟨(R u65 Z843 65),Z5620,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u108 Z1846 108),(R u126 Z3208 126),(R Z4942 u106 106)⟩,⟨⟨Z1076,(R Z5757 u106 106),Z1076,Z1076⟩,(R u108 Z2224 108),Z3506,Z5206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5219,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5763 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u108 Z2277 108),Z3524⟩,⟨⟨(R u7 Z341 7),(R (R Z5363 u102 102) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1355,(R (R Z6762 u52 52) u116 116),Z1355,Z1355⟩,(R u121 Z2548 121),Z3833⟩,⟨⟨(R u108 Z587 108),Z5497,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1655,(R (R Z7564 u52 52) u116 116),Z1655,Z1655⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4802 u102 102)⟩,⟨⟨(R u65 Z856 65),Z5633,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1857,(R u127 (R Z3259 u125 125) 127),Z4949⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5260 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),Z5792,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2344 u110 110) u125 125),Z3575⟩,⟨⟨(R u65 Z431 65),Z5382,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1423,(R (R Z6980 u52 52) u116 116),Z1423,Z1423⟩,(R Z2635 u52 52),(R Z4011 u106 106)⟩,⟨⟨(R u46 Z656 46),(R (R Z5537 u93 93) u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1704 65),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2949 121),Z4831⟩,⟨⟨(R u84 Z905 84),(R Z5666 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u46 Z1929 46),Z3321,(R Z4980 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5289,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1221 84),Z5998,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R Z2426 u15 15) u63 63),Z3642⟩,⟨⟨Z478,(R Z5443 u102 102),Z478,Z478⟩,⟨Z1461,(R (R Z7150 u52 52) u116 116),Z1461,Z1461⟩,(R (R Z2741 u54 54) u61 61),(R Z4547 u102 102)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5569 u93 93),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,(R Z1761 u102 102),(R u57 Z3021 57),(R Z4859 u106 106)⟩,⟨⟨(R u84 Z997 84),(R (R Z5713 u102 102) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2055,Z3382,(R Z5008 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5329 u93 93) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1282 u93 93),Z6514,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u108 Z2497 108),Z3775⟩,⟨⟨Z546,(R Z5467 u106 106),Z546,Z546⟩,⟨(R u79 Z1585 79),(R (R Z7341 u52 52) u116 116),(R u79 Z1585 79),(R u79 Z1585 79)⟩,(R Z2821 u102 102),Z4749⟩,⟨⟨(R u79 Z790 79),(R Z5606 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,(R (R Z1813 u67 67) u103 103),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4921⟩,⟨⟨Z1032,(R Z5733 u102 102),Z1032,Z1032⟩,(R Z2131 u106 106),Z3470,Z5037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5227 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R Z5768 u106 106),Z1105,Z1105⟩,(R u108 (R Z2289 u106 106) 108),Z3545⟩,⟨⟨Z387,(R Z5367 u102 102),Z387,Z387⟩,⟨(R Z1364 u28 28),(R (R Z6816 u52 52) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2560,Z3859⟩,⟨⟨(R u108 Z591 108),(R Z5512 u93 93),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u1 Z1663 1),(R (R Z7641 u52 52) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2920,Z4807⟩,⟨⟨Z882,(R (R Z5653 u102 102) u106 106),Z882,Z882⟩,Z1871,(R u127 (R u126 Z3291 126) 127),Z4958⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5264 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),Z5818,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 (R u46 Z2354 46) 62),Z3593⟩,⟨⟨Z444,(R Z5419 u93 93),Z444,Z444⟩,⟨(R u84 Z1428 84),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2656,(R Z4271 u102 102)⟩,⟨⟨Z679,(R (R Z5542 u93 93) u106 106),Z679,Z679⟩,⟨Z1718,(R (R Z7810 u52 52) u116 116),Z1718,Z1718⟩,(R u121 Z2955 121),(R Z4839 u106 106)⟩,⟨⟨Z910,(R Z5670 u106 106),Z910,Z910⟩,(R u7 Z1984 7),Z3327,Z4985⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5299,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1239 57),(R Z6130 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u127 Z2433 127),Z3651⟩,⟨⟨(R Z489 u106 106),(R (R Z5454 u102 102) u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u126 Z1539 126),(R Z7192 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2761,(R Z4571 u106 106)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5577 u93 93),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,Z1765,(R u57 Z3034 57),(R Z4864 u106 106)⟩,⟨⟨(R u84 Z1004 84),(R Z5719 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R (R Z2080 u72 72) u102 102) u103 103),Z3390,(R Z5013 u106 106)⟩⟩,⟨⟨⟨Z269,(R Z5337 u93 93),Z269,Z269⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z6622 u52 52) u116 116),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u57 Z2509 57),Z3783⟩,⟨⟨Z557,Z5473,Z557,Z557⟩,⟨Z1606,(R Z7445 u28 28),Z1606,Z1606⟩,Z2829,(R Z4773 u102 102)⟩,⟨⟨Z800,(R Z5611 u106 106),Z800,Z800⟩,(R (R Z1817 u67 67) u103 103),(R u108 Z3107 108),Z4929⟩,⟨⟨Z1046,(R Z5738 u102 102),Z1046,Z1046⟩,(R (R Z2160 u44 44) u58 58),Z3491,Z5051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5238,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,(R Z5772 u106 106),Z1118,Z1118⟩,(R u108 (R Z2294 u106 106) 108),Z3550⟩,⟨⟨(R u1 Z402 1),(R Z5373 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1388,(R (R Z6861 u52 52) u116 116),Z1388,Z1388⟩,Z2605,Z3863⟩,⟨⟨Z609,(R (R Z5521 u93 93) u102 102),Z609,Z609⟩,⟨(R u65 Z1689 65),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2927 u116 116),(R Z4820 u93 93)⟩,⟨⟨(R Z887 u20 20),(R Z5657 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R (R Z1919 u69 69) u102 102) u103 103),(R u126 Z3301 126),Z4963⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5269 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),Z5826,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 (R u46 Z2362 46) 62),Z3614⟩,⟨⟨Z454,(R Z5423 u93 93),Z454,Z454⟩,⟨Z1433,(R (R Z7034 u52 52) u116 116),Z1433,Z1433⟩,(R Z2661 u116 116),(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R Z702 u110 110),(R (R Z5546 u93 93) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1726,(R (R Z7830 u52 52) u116 116),Z1726,Z1726⟩,(R u121 Z2962 121),(R (R Z4849 u102 102) u106 106)⟩,⟨⟨Z935,Z5685,Z935,Z935⟩,(R u7 Z1993 7),Z3339,(R Z4992 u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5317 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1248 57),(R (R Z6226 u52 52) u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u79 Z2440 79),Z3696⟩,⟨⟨Z497,(R Z5458 u102 102),Z497,Z497⟩,⟨(R u126 Z1545 126),(R Z7250 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2770 u125 125),Z4734⟩,⟨⟨Z775,(R (R Z5598 u102 102) u106 106),Z775,Z775⟩,Z1782,(R u121 Z3048 121),Z4871⟩,⟨⟨(R u84 Z1013 84),(R Z5723 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u57 Z2095 57),Z3425,(R Z5017 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5343,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1328,(R (R Z6702 u52 52) u116 116),Z1328,Z1328⟩,(R u57 Z2524 57),Z3801⟩,⟨⟨Z574,Z5481,Z574,Z574⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7466 u52 52) u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2852,Z4786⟩,⟨⟨(R u1 Z823 1),(R Z5615 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1825,(R u126 Z3203 126),Z4934⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z5753 u106 106),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,(R Z2212 u44 44),Z3500,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5250,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R Z5781 u106 106),Z1124,Z1124⟩,(R u46 Z2302 46),Z3568⟩,⟨⟨(R u65 Z421 65),(R Z5377 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R (R Z6881 u52 52) u116 116),Z1392,Z1392⟩,(R Z2612 u116 116),Z3875⟩,⟨⟨(R u79 Z629 79),(R (R Z5533 u93 93) u102 102),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1698 65),(R Z7748 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2941 57),(R Z4827 u102 102)⟩,⟨⟨Z897,(R Z5661 u102 102),Z897,Z897⟩,(R (R Z1923 u69 69) u103 103),(R u126 Z3305 126),(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5274 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1202,Z5847,Z1202,Z1202⟩,(R u62 (R u46 Z2368 46) 62),Z3619⟩,⟨⟨Z462,Z5431,Z462,Z462⟩,⟨(R u84 Z1437 84),(R Z7072 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2665,(R (R Z4513 u102 102) u106 106)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5559 u93 93),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,Z1741,(R u126 (R u121 Z2996 121) 126),(R Z4854 u102 102)⟩,⟨⟨(R u84 Z947 84),(R (R Z5709 u102 102) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,Z2030,Z3353,(R Z5004 u102 102)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5321,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u121 Z1270 121),(R (R Z6394 u52 52) u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2463,Z3716⟩,⟨⟨(R Z518 u15 15),(R Z5462 u102 102),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1554,(R (R Z7276 u52 52) u116 116),Z1554,Z1554⟩,(R u126 Z2807 126),Z4743⟩,⟨⟨(R Z783 u15 15),(R Z5602 u102 102),(R Z783 u15 15),(R Z783 u15 15)⟩,Z1793,(R u121 Z3058 121),Z4881⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5728 u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u121 Z2121 121),Z3441,Z5029⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5349,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1339,(R Z6738 u28 28),Z1339,Z1339⟩,(R u121 Z2541 121),Z3823⟩,⟨⟨(R u108 Z582 108),Z5485,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1640,(R (R Z7510 u52 52) u116 116),Z1640,Z1640⟩,(R (R Z2874 u87 87) u103 103),Z4794⟩,⟨⟨(R u65 Z849 65),Z5622,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1848,(R u126 (R (R Z3210 u110 110) u125 125) 126),Z4944⟩,⟨⟨Z1077,(R Z5758 u106 106),Z1077,Z1077⟩,Z2241,Z3517,Z5210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5220,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5764 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u108 Z2285 108),Z3528⟩,⟨⟨(R u7 Z342 7),(R Z5364 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R Z6783 u28 28),Z1358,Z1358⟩,(R u121 Z2550 121),Z3835⟩,⟨⟨(R u108 Z588 108),Z5503,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1656,(R (R (R Z7595 u28 28) u52 52) u116 116),Z1656,Z1656⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4803 u106 106)⟩,⟨⟨Z859,Z5635,Z859,Z859⟩,(R u108 Z1859 108),(R u127 (R Z3260 u125 125) 127),Z4950⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5261 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),Z5794,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2345 u110 110) u125 125),Z3579⟩,⟨⟨Z436,Z5394,Z436,Z436⟩,⟨(R u84 Z1425 84),(R (R Z6990 u52 52) u116 116),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R Z2637 u52 52),(R Z4081 u106 106)⟩,⟨⟨(R u46 Z659 46),(R (R Z5538 u93 93) u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1706,(R (R (R Z7768 u28 28) u52 52) u116 116),Z1706,Z1706⟩,(R u121 Z2951 121),Z4832⟩,⟨⟨(R u84 Z906 84),(R Z5667 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u46 Z1935 46),Z3323,(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5290,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1226 84),(R (R Z6022 u52 52) u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2428,Z3644⟩,⟨⟨Z480,(R Z5444 u106 106),Z480,Z480⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7156 u52 52) u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2744 u54 54) u61 61),(R Z4553 u106 106)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5572 u93 93),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,(R Z1762 u106 106),(R u57 Z3022 57),(R Z4860 u106 106)⟩,⟨⟨(R u84 Z998 84),(R (R Z5714 u102 102) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2073,Z3384,(R Z5009 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5330 u93 93) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1288,(R (R Z6526 u52 52) u116 116),Z1288,Z1288⟩,(R u108 Z2498 108),Z3776⟩,⟨⟨Z547,(R Z5468 u106 106),Z547,Z547⟩,⟨(R u127 Z1586 127),(R Z7354 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2825,Z4768⟩,⟨⟨(R u79 Z794 79),(R Z5608 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,(R (R Z1814 u67 67) u103 103),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4926 u102 102)⟩,⟨⟨Z1038,(R Z5734 u102 102),Z1038,Z1038⟩,(R u46 Z2141 46),Z3471,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5228 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1107,(R Z5769 u106 106),Z1107,Z1107⟩,(R u108 (R Z2290 u106 106) 108),Z3546⟩,⟨⟨(R u1 Z389 1),(R Z5368 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R Z6841 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3860⟩,⟨⟨(R u108 Z592 108),(R Z5513 u93 93),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u1 Z1666 1),(R Z7646 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2924,(R (R Z4815 u93 93) u102 102)⟩,⟨⟨Z884,(R Z5654 u102 102),Z884,Z884⟩,Z1879,(R u127 (R u126 Z3292 126) 127),Z4959⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5265 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),Z5819,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 (R u46 Z2356 46) 62),Z3594⟩,⟨⟨Z446,(R (R Z5420 u93 93) u102 102),Z446,Z446⟩,⟨(R u84 Z1429 84),(R (R Z7014 u52 52) u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2658,(R Z4275 u106 106)⟩,⟨⟨Z689,(R (R Z5543 u93 93) u106 106),Z689,Z689⟩,⟨Z1720,(R (R Z7815 u52 52) u116 116),Z1720,Z1720⟩,(R u121 Z2956 121),Z4841⟩,⟨⟨Z915,Z5680,Z915,Z915⟩,(R u7 Z1986 7),Z3333,Z4987⟩⟩,⟨⟨⟨Z141,Z5300,Z141,Z141⟩,⟨(R u57 Z1242 57),Z6150,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u79 Z2434 79),Z3665⟩,⟨⟨(R Z490 u106 106),(R Z5455 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u126 Z1541 126),(R (R Z7200 u52 52) u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2766 u125 125),(R Z4583 u106 106)⟩,⟨⟨(R u79 Z754 79),(R Z5581 u93 93),(R u79 Z754 79),(R u79 Z754 79)⟩,Z1771,(R u127 (R u121 Z3045 121) 127),(R Z4865 u106 106)⟩,⟨⟨(R u84 Z1007 84),(R Z5720 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z2081 u72 72) u103 103),Z3413,(R Z5014 u106 106)⟩⟩,⟨⟨⟨Z290,Z5340,Z290,Z290⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z6646 u52 52) u116 116),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u57 Z2512 57),Z3784⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5475,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1614,(R Z7446 u28 28),Z1614,Z1614⟩,Z2831,(R Z4774 u106 106)⟩,⟨⟨Z803,(R Z5612 u106 106),Z803,Z803⟩,Z1818,(R Z3119 u116 116),Z4931⟩,⟨⟨Z1056,(R Z5741 u102 102),Z1056,Z1056⟩,Z2189,Z3493,Z5195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5240,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,(R Z5775 u106 106),Z1119,Z1119⟩,Z2295,Z3563⟩,⟨⟨(R u1 Z405 1),(R Z5374 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1389,(R (R Z6867 u52 52) u116 116),Z1389,Z1389⟩,(R Z2607 u116 116),Z3864⟩,⟨⟨(R Z620 u15 15),(R (R Z5522 u93 93) u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1692 65),(R (R Z7710 u52 52) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2929 u116 116),(R Z4821 u93 93)⟩,⟨⟨(R u84 Z891 84),(R Z5658 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R (R Z1920 u69 69) u102 102) u103 103),(R u126 Z3302 126),(R (R Z4968 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5270 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,Z5832,Z1182,Z1182⟩,(R u62 (R u46 Z2364 46) 62),Z3615⟩,⟨⟨Z455,(R Z5424 u93 93),Z455,Z455⟩,⟨(R u84 Z1434 84),Z7042,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z2662 u116 116),(R (R Z4381 u93 93) u106 106)⟩,⟨⟨(R Z703 u110 110),(R (R Z5547 u93 93) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1729,(R (R Z7840 u52 52) u116 116),Z1729,Z1729⟩,(R u121 Z2963 121),(R Z4850 u102 102)⟩,⟨⟨(R Z938 u20 20),Z5689,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u7 Z1995 7),Z3341,Z4995⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5318,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u57 Z1250 57),Z6330,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u127 (R u79 Z2443 79) 127),Z3703⟩,⟨⟨Z503,(R Z5459 u102 102),Z503,Z503⟩,⟨(R u126 Z1546 126),(R Z7251 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2771 u125 125),Z4738⟩,⟨⟨Z777,(R Z5599 u102 102),Z777,Z777⟩,Z1787,(R u127 (R u121 Z3055 121) 127),Z4872⟩,⟨⟨(R u84 Z1017 84),(R Z5725 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u57 Z2097 57),Z3428,(R Z5018 u106 106)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5344,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1336,(R (R Z6710 u52 52) u116 116),Z1336,Z1336⟩,(R u57 Z2525 57),Z3803⟩,⟨⟨Z575,Z5482,Z575,Z575⟩,⟨Z1633,(R (R Z7472 u52 52) u116 116),Z1633,Z1633⟩,(R u127 Z2853 127),(R Z4788 u102 102)⟩,⟨⟨(R u1 Z828 1),Z5617,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1831,(R u126 Z3204 126),Z4939⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R Z5755 u106 106),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,(R Z2213 u44 44),Z3501,Z5203⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5251,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1125,(R Z5783 u106 106),Z1125,Z1125⟩,(R u46 Z2304 46),Z3570⟩,⟨⟨(R u65 Z422 65),(R Z5378 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R (R Z6915 u52 52) u116 116),Z1393,Z1393⟩,Z2613,Z3881⟩,⟨⟨Z632,(R (R Z5534 u93 93) u102 102),Z632,Z632⟩,⟨(R u65 Z1700 65),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2946 57),(R Z4828 u106 106)⟩,⟨⟨(R u84 Z901 84),(R Z5663 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1925,(R u126 Z3306 126),(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5275 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1203 u20 20),Z5857,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u46 Z2370 46),Z3620⟩,⟨⟨Z465,(R Z5432 u102 102),Z465,Z465⟩,⟨(R u84 Z1438 84),(R (R Z7080 u52 52) u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2719,(R (R Z4515 u102 102) u106 106)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5563 u93 93),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,Z1754,(R u126 (R u121 Z2998 121) 126),(R Z4855 u102 102)⟩,⟨⟨(R u84 Z952 84),(R (R Z5710 u102 102) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2036,Z3357,(R Z5005 u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z5324,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u121 Z1271 121),Z6430,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u46 Z2469 46),Z3742⟩,⟨⟨(R u79 Z526 79),(R Z5464 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1555,(R (R Z7281 u52 52) u116 116),Z1555,Z1555⟩,(R u126 Z2809 126),Z4745⟩,⟨⟨(R u79 Z785 79),(R Z5603 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,Z1794,(R u121 Z3059 121),Z4889⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5729 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u121 Z2123 121),Z3443,Z5030⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5352 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1340,(R (R Z6746 u52 52) u116 116),Z1340,Z1340⟩,(R u121 Z2542 121),Z3827⟩,⟨⟨Z583,Z5486,Z583,Z583⟩,⟨Z1649,(R (R Z7520 u52 52) u116 116),Z1649,Z1649⟩,Z2878,Z4795⟩,⟨⟨(R u65 Z851 65),Z5625,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u108 Z1849 108),(R u127 Z3255 127),Z4945⟩,⟨⟨Z1079,(R Z5759 u106 106),Z1079,Z1079⟩,(R u108 Z2273 108),Z3519,(R Z5211 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18917 ok18917)
