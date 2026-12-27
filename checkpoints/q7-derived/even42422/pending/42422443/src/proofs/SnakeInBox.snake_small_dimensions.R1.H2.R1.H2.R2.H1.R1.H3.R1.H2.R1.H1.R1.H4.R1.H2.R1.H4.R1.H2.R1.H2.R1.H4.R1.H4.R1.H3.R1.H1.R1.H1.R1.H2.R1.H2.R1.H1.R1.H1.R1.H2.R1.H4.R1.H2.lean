import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s23990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 639585921863368712) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 78073916162062) (lf 8523358271) (lf 8523358271)) (lf 13503584176538450182222)) (node (node (lf 92919001391241) (lf 864790093830291508) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416781) (lf 990882085961695268) (lf 59926672416781) (lf 59926672416781)) (node (lf 12175328519692063621130) (lf 107763145932836) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2039993)) (node (node (lf 5704687641) (lf 1116988374764159022) (lf 5704687641) (lf 5704687641)) (node (lf 132504104607913) (lf 8707502788712033533960) (lf 132504104607913) (lf 132504104607913)) (node (lf 16846135515) (lf 129750962896976) (lf 16846135515) (lf 16846135515)) (lf 3482023)) (node (node (lf 121506840682637) (lf 1144006672785145896) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622837) (lf 738667310071709708) (lf 16711622837) (lf 16711622837)) (lf 134706081079493) (lf 3359035))) (node (node (node (lf 1138823) (lf 136349106659448) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 9396215820) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356260913) (lf 120956614574106) (lf 35738356260913) (lf 35738356260913)) (lf 16175194289)) (node (node (lf 1206988891270258698) (lf 131954281373760) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1062952877965025444) (lf 14765416540) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14832738445) (lf 90168544067620) (lf 14832738445) (lf 14832738445)) (lf 70926889607277)) (node (node (lf 3825410057) (lf 1144019868133081152) (lf 3825410057) (lf 3825410057)) (node (lf 1466515) (lf 738665111048454152) (lf 1466515) (lf 1466515)) (lf 1135028616763703452) (lf 3211535)) (node (node (lf 88521357615255) (lf 9150449846254446313516) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026805) (lf 990868890010124300) (lf 35738222026805) (lf 35738222026805)) (lf 16711999717) (lf 3195211))) (node (node (node (lf 565253) (lf 864776899690758172) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 16577151002) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171377) (lf 990876589007536154) (lf 106115557171377) (lf 106115557171377)) (lf 2023635)) (node (node (lf 6420178585566483398790) (lf 1144050654123114616) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221903) (lf 1071960073394044988) (lf 131403519221903) (lf 131403519221903)) (node (lf 981902380739747986) (lf 130854501072956) (lf 981902380739747986) (lf 981902380739747986)) (lf 139104664395965)) (node (node (lf 102815008792731) (lf 7084324427007554584600) (lf 102815008792731) (lf 102815008792731)) (node (lf 417831) (lf 1062924286098538504) (lf 417831) (lf 417831)) (lf 1056801) (lf 3522841)) (node (node (lf 2214846493) (lf 1144009971320029230) (lf 2214846493) (lf 2214846493)) (node (lf 95509714830349899919687724) (lf 8781343811501069385742) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 7449960547) (lf 3514795))) (node (node (node (lf 10134560903) (lf 1026913083346157608) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222821) (lf 1112492472791433248) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940565910645915652) (lf 792721500716531744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16980549813)) (node (node (lf 720655664502898824) (lf 774711504548495400) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1369129474381414440) (lf 135804451029084) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1761431) (lf 15972958318) (lf 1761431) (lf 1761431)) (lf 8658083965)) (node (node (lf 2214830093) (lf 1080966175619760156) (lf 2214830093) (lf 2214830093)) (node (lf 1368215) (lf 5903651734897633214476) (lf 1368215) (lf 1368215)) (lf 59930162274341) (lf 3375401)) (node (node (lf 106113677893777) (lf 9372062987713613070400) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557073053) (lf 103363622961166) (lf 106115557073053) (lf 106115557073053)) (lf 1639378441399468076) (lf 3211631)))) (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 88253503491431971867082756) (lf 12013600776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575611) (lf 87971265249306) (lf 12953575611) (lf 12953575611)) (lf 132507192090799)) (node (node (lf 756688309476966532) (lf 1116991672963498036) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477723149) (lf 90168544387108) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679499) (lf 130852890460196) (lf 1679499) (lf 1679499)) (lf 8523833435)) (node (node (lf 10182981059645553180690) (lf 1026919680751468596) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 8855234388183685070992) (lf 84671522357256) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1126020867820241050) (lf 3490055)) (node (node (lf 990879889489084556) (lf 7084333445201925619756) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9150449853405299277976) (lf 107761535320076) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9003074083391570215076) (lf 3350935))) (node (node (node (lf 1335435) (lf 774702708119928856) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 990868890009886732) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567457) (lf 7231916395095520575514) (lf 70922862567457) (lf 70922862567457)) (lf 958563)) (node (node (lf 6346382602072256233604) (lf 16107266120) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 15972810803) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 1062939680603734052) (lf 7449747535) (lf 7449747535)) (lf 70926889361469)) (node (node (lf 10268893321) (lf 139647641436232) (lf 10268893321) (lf 10268893321)) (node (lf 93091568025198314593337380) (lf 103363220307976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1040475) (lf 3326223)) (node (node (lf 105014166282383) (lf 131952938647596) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504365) (lf 8707854071681992327180) (lf 33539064504365) (lf 33539064504365)) (lf 16711999657) (lf 3342667))) (node (node (node (lf 13221568645) (lf 1134992877333479452) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 846761396367941658) (lf 31339370061861) (lf 31339370061861)) (node (lf 7121298999747529801888) (lf 738678305187987488) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1859763)) (node (node (lf 7600842271574514024582) (lf 83572547977240) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176731410598) (lf 120954265763920) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241820741) (lf 129755526299716) (lf 6241820741) (lf 6241820741)) (lf 1139548161054572732)) (node (node (lf 8043618171440365453450) (lf 1143997876692123672) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 93696104730989123072213014) (lf 990866693402886152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8657707041) (lf 3277083)) (node (node (lf 35736342732825) (lf 1080969475765305396) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557187765) (lf 6936696425724523053070) (lf 106115557187765) (lf 106115557187765)) (lf 16846266603) (lf 3506533))) (node (node (node (lf 11208351879) (lf 810742500255236140) (lf 11208351879) (lf 11208351879)) (node (lf 12416524453) (lf 87969520574496) (lf 12416524453) (lf 12416524453)) (node (lf 125358554259588) (lf 8117414157129253093408) (lf 125358554259588) (lf 125358554259588)) (lf 991351)) (node (node (lf 792721505079361672) (lf 131952670801960) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751783081) (lf 5682227753418909384712) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711852185) (lf 1062946276331094064) (lf 16711852185) (lf 16711852185)) (lf 8658083905)) (node (node (lf 51129505521677) (lf 9371909845535072895004) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515577) (lf 8117261023746805940236) (lf 1515577) (lf 1515577)) (lf 15906676963) (lf 3506473)) (node (node (lf 864779649745649808) (lf 1144039658134208584) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 139100905971885) (lf 129751902421006) (lf 139100905971885) (lf 139100905971885)) (lf 139104396091621) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 98965711314996) (lf 286739) (lf 286739)) (node (lf 88255274414894044227608580) (lf 1112510063367127048) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325103) (lf 6936714446720102334490) (lf 12819325103) (lf 12819325103)) (lf 9372026984762366017742)) (node (node (lf 122891) (lf 131953878720570) (lf 122891) (lf 122891)) (node (lf 103915728511117) (lf 12617441340) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925339) (lf 846766895268331556) (lf 1925339) (lf 1925339)) (lf 16980598971)) (node (node (lf 5838675991) (lf 864793392700719162) (lf 5838675991) (lf 5838675991)) (node (lf 1466419) (lf 6051252706886319079432) (lf 1466419) (lf 1466419)) (lf 6241820701) (lf 3326217)) (node (node (lf 990895282853224588) (lf 1080962878158569516) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 105016045559963) (lf 130851279847436) (lf 105016045559963) (lf 105016045559963)) (lf 1612353544697692198) (lf 3178821))) (node (node (node (lf 872488965) (lf 131951597019160) (lf 872488965) (lf 872488965)) (node (lf 3154452519) (lf 806229005224329230) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241712) (lf 882790194729222170) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 111830139851395718072385586)) (node (node (lf 7527046286980775231620) (lf 1135024763170685014) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 96762392371248) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 120958090969136) (lf 7449731087) (lf 7449731087)) (lf 114852675792889672121417788)) (node (node (lf 12416393353) (lf 136355549151352) (lf 12416393353) (lf 12416393353)) (node (lf 846777897163571364) (lf 129751499767816) (lf 846777897163571364) (lf 846777897163571364)) (lf 1040415) (lf 3277077)) (node (node (lf 720663361889681550) (lf 1080980470344876076) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 35738221977645) (lf 1062926486464200716) (lf 35738221977645) (lf 35738221977645)) (lf 16712081577) (lf 3293521))) (node (node (node (lf 882795696314450053) (lf 1116979578335592478) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 10920724715757726105608) (lf 738678303241830432) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 869299194036617376) (lf 96767761055776) (lf 869299194036617376) (lf 869299194036617376)) (lf 8121131061)) (node (node (lf 88520417992841) (lf 810733704497758236) (lf 88520417992841) (lf 88520417992841)) (node (lf 1071961176664227982) (lf 135805524607056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785989) (lf 15838576720) (lf 121510330785989) (lf 121510330785989)) (lf 2089087)) (node (node (lf 18143888236557) (lf 1080950782456741916) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515671) (lf 5903597691702104670220) (lf 1515671) (lf 1515671)) (lf 15504023779) (lf 3244321)) (node (node (lf 10625612834976808796184) (lf 1144016568389795898) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399665309) (lf 8781370833098833657870) (lf 103916399665309) (lf 103916399665309)) (lf 1941613) (lf 3457383))) (node (node (node (lf 1122313) (lf 1116987274916986924) (lf 1122313) (lf 1122313)) (node (lf 12416524425) (lf 806241101328810020) (lf 12416524425) (lf 12416524425)) (node (lf 15436726406) (lf 87969520812064) (lf 15436726406) (lf 15436726406)) (lf 2089207)) (node (node (lf 14161207443) (lf 864785696119324716) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849681) (lf 8117197971152999383048) (lf 132503030849681) (lf 132503030849681)) (node (lf 16644735128) (lf 1071964470836330564) (lf 16644735128) (lf 16644735128)) (lf 8658034753)) (node (node (lf 51131384569869) (lf 774706002158518302) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543145) (lf 87970325725196) (lf 4362543145) (lf 4362543145)) (lf 130307497681061) (lf 3178801)) (node (node (lf 10699552943005363372067) (lf 1144050660901109880) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 9298023808194401697964) (lf 8117360104038119899150) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9298240007368016167116) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 125353990381668) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 806234502648332300) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 96767358402586) (lf 17114325167) (lf 17114325167)) (lf 9372026984762097385646)) (node (node (lf 1269899) (lf 954868683447631936) (lf 1269899) (lf 1269899)) (node (lf 130304812884133) (lf 1466448) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738501) (lf 8117450188125295378468) (lf 14832738501) (lf 14832738501)) (lf 16846250171)) (node (node (lf 10671546515) (lf 105562780532800) (lf 10671546515) (lf 10671546515)) (node (lf 417811) (lf 8707583853505326350344) (lf 417811) (lf 417811)) (lf 139103053766813) (lf 3260685)) (node (node (lf 2214846479) (lf 1080966176693501996) (lf 2214846479) (lf 2214846479)) (node (lf 9224227824150620029082) (lf 8781496932788888633356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040911015) (lf 3293509))) (node (node (node (lf 106501) (lf 774704907143184412) (lf 106501) (lf 106501)) (node (lf 11745435815) (lf 846754799298174990) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228420168508112928) (lf 1062934181703188506) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 2007251)) (node (node (lf 9961593105863866925062) (lf 136355549110392) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524477583) (lf 1062947930162167856) (lf 97318524477583) (lf 97318524477583)) (node (lf 184723389923400) (lf 107764756545596) (lf 184723389923400) (lf 184723389923400)) (lf 139105067180221)) (node (node (lf 85231410240267290920763402) (lf 702645109585575960) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098981675319574692) (lf 8117360100739585015816) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1056861) (lf 3408153)) (node (node (lf 855771350710796430) (lf 9372062976718496792620) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311917) (lf 6493947546356924235790) (lf 68723839311917) (lf 68723839311917)) (lf 136355549855912) (lf 3342685))) (node (node (node (lf 1543626759) (lf 810740301231980584) (lf 1543626759) (lf 1543626759)) (node (lf 92919941079177) (lf 16577200160) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 120957017227296) (lf 1613893) (lf 1613893)) (lf 16980582645)) (node (node (lf 97316510998665) (lf 783713206245113886) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416605737) (lf 8590909520) (lf 35737416605737) (lf 35737416605737)) (node (lf 134705007206597) (lf 130856648556636) (lf 134705007206597) (lf 134705007206597)) (lf 1148555360443678910)) (node (node (lf 4093878299) (lf 7084333436405832597532) (lf 4093878299) (lf 4093878299)) (node (lf 1466519) (lf 639588118269378572) (lf 1466519) (lf 1466519)) (lf 59930162520133) (lf 3522851)) (node (node (lf 88521357598865) (lf 1117024661869101120) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100906021021) (lf 738668409583337486) (lf 139100906021021) (lf 139100906021021)) (lf 1639378441399517284) (lf 3244397))) (node (node (node (lf 9740205143286557491204) (lf 131953073414190) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 90165322604580) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477224663142137864) (lf 1062937481580478496) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 13872528070710259515448)) (node (node (lf 5704458259) (lf 864786795630952494) (lf 5704458259) (lf 5704458259)) (node (lf 106114751766673) (lf 5903597689503081414664) (lf 106114751766673) (lf 106114751766673)) (node (lf 745555) (lf 1062970465587003472) (lf 745555) (lf 745555)) (lf 3252619)) (node (node (lf 103914386186381) (lf 774711499716657192) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639529) (lf 8781370831999322030092) (lf 8120639529) (lf 8120639529)) (lf 15906676901) (lf 3391797)) (node (node (lf 1351717) (lf 2023475) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 882783600880680974) (lf 1564735) (lf 1564735)) (lf 9298226494919463764140) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 720650710592782344) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341807) (lf 8781641049076476379150) (lf 4228341807) (lf 4228341807)) (lf 13503516619794991923246)) (node (node (lf 6198790635083801870468) (lf 1026919680415924276) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124849165) (lf 1062947929356861476) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695949) (lf 11006509092) (lf 1695949) (lf 1695949)) (lf 8523849851)) (node (node (lf 5704687645) (lf 837768496401563700) (lf 5704687645) (lf 5704687645)) (node (lf 132504104607889) (lf 8781289765007005958152) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853147) (lf 130850474541136) (lf 14832853147) (lf 14832853147)) (lf 3514795)) (node (node (lf 121508719763613) (lf 1144046258022760488) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526441) (lf 8117306059743079727116) (lf 12953526441) (lf 12953526441)) (lf 134706081079461) (lf 3440955))) (node (node (node (lf 1204359) (lf 138548129915004) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 16577036300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862583857) (lf 129752707727386) (lf 70922862583857) (lf 70922862583857)) (lf 16175177905)) (node (node (lf 9887652997285959254020) (lf 1116998270033264704) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062946280693858444) (lf 16577691740) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480269) (lf 8707854084876131860516) (lf 15906480269) (lf 15906480269)) (lf 68727732019261)) (node (node (lf 10330428900450345598984) (lf 126453501706312) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482805) (lf 8117306057544056471560) (lf 1482805) (lf 1482805)) (lf 1135028616763637916) (lf 3244303)) (node (node (lf 88521357615247) (lf 9298023798844391161900) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026797) (lf 1062926485121794060) (lf 35738222026797) (lf 35738222026797)) (lf 15504023721) (lf 3244363))) (node (node (node (lf 4630814725) (lf 131951865454620) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 792718200235491354) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 1062934183045595162) (lf 106115557171361) (lf 106115557171361)) (lf 2056419)) (node (node (lf 7600770206283894702214) (lf 1144052853146370172) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403384938639) (lf 107760730013747) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 12617515068) (lf 1744981) (lf 1744981)) (lf 139104127525053)) (node (node (lf 6862900449933387776138) (lf 774702703623634968) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 417815) (lf 1071931485487497224) (lf 417815) (lf 417815)) (lf 8657805393) (lf 3162395)) (node (node (lf 35736342749209) (lf 1144046258425413678) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919687708) (lf 693632416530776078) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 8255299691) (lf 3375461))) (node (node (node (lf 11208302727) (lf 131952670761000) (lf 11208302727) (lf 11208302727)) (node (lf 97318121808009) (lf 87966299349024) (lf 97318121808009) (lf 97318121808009)) (node (lf 125358554316997) (lf 8117360113933724549152) (lf 125358554316997) (lf 125358554316997)) (lf 16443547861)) (node (node (lf 792713258540826760) (lf 783718703803252776) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524526761) (lf 130853897240686) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711868629) (lf 882802289357127728) (lf 16711868629) (lf 16711868629)) (lf 70927023841345)) (node (node (lf 4093911069) (lf 864776895194464284) (lf 4093911069) (lf 4093911069)) (node (lf 2023591) (lf 84671790792716) (lf 2023591) (lf 2023591)) (lf 13134604257418382426180) (lf 3408169)) (node (node (lf 106113677861009) (lf 9372081002112122585152) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472877) (lf 107761669537806) (lf 139101174472877) (lf 139101174472877)) (lf 139104396091627) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 88255274414894044227608610) (lf 16577003528) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 6493974574551758274586) (lf 12953575599) (lf 12953575599)) (lf 140203907735783)) (node (node (lf 756688309946753158) (lf 1135006071473012788) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 103915728511141) (lf 11811577904) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794255) (lf 11006902308) (lf 1794255) (lf 1794255)) (lf 17114833147)) (node (node (lf 10182981059645553131524) (lf 1035926880006225972) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 8855301943827497320592) (lf 6936669400828223897608) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1810525) (lf 3178761)) (node (node (lf 990895282853224602) (lf 6862999537914772619308) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 34638710399003) (lf 9395896332) (lf 34638710399003) (lf 34638710399003)) (lf 1892455) (lf 3440961))) (node (node (node (lf 1335443) (lf 810731505138958360) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 990890333708189708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862534705) (lf 792718202181648410) (lf 70922862534705) (lf 70922862534705)) (lf 958515)) (node (node (lf 7526974222789667537028) (lf 139647305891912) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 15973376110) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 1071946879858491428) (lf 5436465167) (lf 5436465167)) (lf 68726792364093)) (node (node (lf 101715631349897) (lf 131955623592020) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447589) (lf 107761266884616) (lf 103916265447589) (lf 103916265447589)) (lf 745503) (lf 3178773)) (node (node (lf 87421577519247) (lf 1116987273641525292) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504349) (lf 8781641047976964751372) (lf 33539064504349) (lf 33539064504349)) (lf 16712081637) (lf 3178833))) (node (node (node (lf 11074117765) (lf 1144000076588236828) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 98416626106394) (lf 26940786647049) (lf 26940786647049)) (node (lf 869299194305118384) (lf 8117306070738196004896) (lf 869299194305118384) (lf 869299194305118384)) (lf 9224480056518695862450)) (node (node (lf 79724190736521) (lf 131951597060120) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071953480082833550) (lf 129749620490291) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7852433477) (lf 130855037943876) (lf 7852433477) (lf 7852433477)) (lf 1139548160517701820)) (node (node (lf 8043618172539877081226) (lf 1144046256949018648) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515699) (lf 1062924287440945160) (lf 1515699) (lf 1515699)) (lf 6913040483) (lf 3293467)) (node (node (lf 2214830105) (lf 1144013269854912564) (lf 2214830105) (lf 2214830105)) (node (lf 106115557187757) (lf 720654011073822734) (lf 106115557187757) (lf 106115557187757)) (lf 16040943843) (lf 3359079))) (node (node (node (lf 1171591) (lf 864785695783780396) (lf 1171591) (lf 1171591)) (node (lf 11342749833) (lf 87969521131552) (lf 11342749833) (lf 11342749833)) (node (lf 1026937276964839556) (lf 990879885126402080) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1040503)) (node (node (lf 1204243) (lf 783720902826508332) (lf 1204243) (lf 1204243)) (node (lf 97318524493969) (lf 5903588682303826657288) (lf 97318524493969) (lf 97318524493969)) (node (lf 16644751572) (lf 1071953475720052784) (lf 16644751572) (lf 16644751572)) (lf 8658067577)) (node (node (lf 4093878285) (lf 1135039057962696732) (lf 4093878285) (lf 4093878285)) (node (lf 4362543157) (lf 8781343810401557757964) (lf 4362543157) (lf 4362543157)) (lf 15369789637) (lf 3522857)) (node (node (lf 864779649745617040) (lf 139654083887176) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 139100905971869) (lf 130851414065166) (lf 139100905971869) (lf 139100905971869)) (lf 132507057823917) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 102264246198330) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 806229005090111500) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325087) (lf 738675006653104154) (lf 12819325087) (lf 12819325087)) (lf 9372026984762366017710)) (node (node (lf 221195) (lf 1116994971498381370) (lf 221195) (lf 221195)) (node (lf 130304812916909) (lf 16577429564) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794187) (lf 8117414159328276348964) (lf 1794187) (lf 1794187)) (lf 17114816747)) (node (node (lf 10268893331) (lf 1026922979286351930) (lf 10268893331) (lf 10268893331)) (node (lf 434227) (lf 87970057289736) (lf 434227) (lf 434227)) (lf 8389369885) (lf 3178765)) (node (node (lf 1302559) (lf 9297969755648862617644) (lf 1302559) (lf 1302559)) (node (lf 138001394393243) (lf 9396289548) (lf 138001394393243) (lf 138001394393243)) (lf 16040911075) (lf 3195205))) (node (node (node (lf 73733) (lf 1134990678310223896) (lf 73733) (lf 73733)) (node (lf 6912548903) (lf 1112473779885522958) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241696) (lf 8707745992987516633114) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2023669)) (node (node (lf 1171471) (lf 131956697292900) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 98418102501424) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958095) (lf 129754184122416) (lf 1958095) (lf 1958095)) (lf 114852565098911132447113276)) (node (node (lf 828750302635278472) (lf 138554572406908) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002857885867424759972) (lf 130851011411976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8523571231) (lf 3293461)) (node (node (lf 855771900802187414) (lf 1135039059036438572) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738221977629) (lf 1071933685718958092) (lf 35738221977629) (lf 35738221977629)) (lf 136355549855972) (lf 3342673))) (node (node (node (lf 1105927) (lf 1134993976845107230) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145800) (lf 10737836064) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 869298094524989600) (lf 103364830920736) (lf 869298094524989600) (lf 869298094524989600)) (lf 8389566565)) (node (node (lf 97316511015049) (lf 85771571232796) (lf 97316511015049) (lf 97316511015049)) (node (lf 1450033) (lf 130853897093200) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 15972810832) (lf 14832804037) (lf 14832804037)) (lf 8658083951)) (node (node (lf 33537319477275) (lf 9371657643955939688476) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023609) (lf 6051171644292049518604) (lf 2023609) (lf 2023609)) (lf 15504007331) (lf 3277089)) (node (node (lf 88521357631641) (lf 1144046259230720058) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021045) (lf 720654014295048206) (lf 139100906021045) (lf 139100906021045)) (lf 68726792478821) (lf 3539303))) (node (node (node (lf 22541666164743) (lf 1135001673426501676) (lf 22541666164743) (lf 22541666164743)) (node (lf 6789194545579406164104) (lf 846766893926080548) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15436791942) (lf 8707854082677108604960) (lf 15436791942) (lf 15436791942)) (lf 2023655)) (node (node (lf 14161240211) (lf 94567664255020) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766697) (lf 8707493781512778776584) (lf 106114751766697) (lf 106114751766697)) (node (lf 1794139) (lf 107760730112068) (lf 1794139) (lf 1794139)) (lf 3162371)) (node (node (lf 88521223397517) (lf 1080958479172468766) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543129) (lf 6493974566855176880140) (lf 4362543129) (lf 4362543129)) (lf 125909316706469) (lf 3211569)) (node (node (lf 11208532131) (lf 9372081032898448162936) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401632412) (lf 8781496933888400261134) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9298240007368016167084) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 126453502009446) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 1112479277309526028) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 103364428267546) (lf 17114325151) (lf 17114325151)) (lf 9372022478413690945710)) (node (node (lf 1155085) (lf 963875882702389312) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 974928) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480325) (lf 990882084149657636) (lf 15906480325) (lf 15906480325)) (lf 16846119099)) (node (node (lf 14429708439) (lf 131954281414720) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 8781370829800298774536) (lf 1482931) (lf 1482931)) (lf 139103053717661) (lf 3293453)) (node (node (lf 2080595983) (lf 9297996777246626889772) (lf 2080595983) (lf 2080595983)) (node (lf 1126003273486450842) (lf 882782498147827724) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1892519) (lf 3342661))) (node (node (node (lf 2483134469) (lf 783712101566103580) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 78073916481550) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421873) (lf 1071941381092147226) (lf 106115691421873) (lf 106115691421873)) (lf 2007219)) (node (node (lf 9961593105864873598986) (lf 138554572365948) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131403519221927) (lf 990895278289027123) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 12617121852) (lf 6107603027) (lf 6107603027)) (lf 139105067049149)) (node (node (lf 85232590831888008332066826) (lf 1080949682676662296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 466995) (lf 8117414143935113560072) (lf 466995) (lf 466995)) (lf 761889) (lf 3424537)) (node (node (lf 1318945) (lf 9372080991117006307372) (lf 1318945) (lf 1318945)) (node (lf 68723839311901) (lf 7231817309306648477710) (lf 68723839311901) (lf 68723839311901)) (lf 136355549839528) (lf 3162463))) (node (node (node (lf 2617368583) (lf 837761898996252712) (lf 2617368583) (lf 2617368583)) (node (lf 11342766245) (lf 792721498770374688) (lf 11342766245) (lf 11342766245)) (node (lf 55531042054213) (lf 129753110380576) (lf 55531042054213) (lf 55531042054213)) (lf 16712114357)) (node (node (lf 97317584773261) (lf 864777999537930270) (lf 97317584773261) (lf 97317584773261)) (node (lf 11215908654132681343016) (lf 120954869743667) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098999269653364932) (lf 14764998748) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204511772862)) (node (node (lf 6241361947) (lf 7084360458003596869660) (lf 6241361947) (lf 6241361947)) (node (lf 1564839) (lf 8117206980551277395980) (lf 1564839) (lf 1564839)) (lf 59930162520101) (lf 3195173)) (node (node (lf 106113677910161) (lf 1135039060378615872) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557138605) (lf 8117306060842591354894) (lf 106115557138605) (lf 106115557138605)) (lf 1639370194860933164) (lf 3309933))) (node (node (node (lf 9740205152082650513412) (lf 1116988374428614702) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926672416805) (lf 98417297195044) (lf 59926672416805) (lf 59926672416805)) (node (lf 876623) (lf 1071944680835235872) (lf 876623) (lf 876623)) (lf 1693419988264583224)) (node (node (lf 5704491027) (lf 1026916382216585262) (lf 5704491027) (lf 5704491027)) (node (lf 132504104607917) (lf 78074452492296) (lf 132504104607917) (lf 132504104607917)) (node (lf 1007707) (lf 1071977664975962192) (lf 1007707) (lf 1007707)) (lf 3326211)) (node (node (lf 121506572230797) (lf 1080958479843557416) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526453) (lf 720652914783420428) (lf 12953526453) (lf 12953526453)) (lf 16443547845) (lf 3359031)) (node (node (lf 24741763391523) (lf 135804450734131) (lf 24741763391523) (lf 24741763391523)) (node (lf 4362592315) (lf 990869989521752078) (lf 4362592315) (lf 4362592315)) (lf 9298240007367613317292) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 806232303356608520) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228243487) (lf 990869991937769486) (lf 4228243487) (lf 4228243487)) (lf 13503584176538449985582)) (node (node (lf 684626317392527492) (lf 1035926879670681652) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59927477723173) (lf 1071946879254511652) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794253) (lf 120957285662756) (lf 1794253) (lf 1794253)) (lf 8389615707)) (node (node (lf 10182836931263069306884) (lf 864790094165835828) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 7084346957107568115856) (lf 639585922467348488) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14698569883) (lf 1062970466929311836) (lf 14698569883) (lf 14698569883)) (lf 3547567)) (node (node (lf 121508719730829) (lf 9298275998224501112872) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526425) (lf 738667313292935180) (lf 12953526425) (lf 12953526425)) (lf 130307497435301) (lf 3277117))) (node (node (node (lf 1335431) (lf 139647641542782) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855906) (lf 98415686582284) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 130852219371546) (lf 35738221944865) (lf 35738221944865)) (lf 132507124990128)) (node (node (lf 95117487743109) (lf 1135012668542779456) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877965025420) (lf 15838576691) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695823) (lf 8781641061171104284708) (lf 1695823) (lf 1695823)) (lf 70926889492573)) (node (node (lf 88520954929289) (lf 16107307080) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094107701) (lf 738665114269679624) (lf 4094107701) (lf 4094107701)) (lf 9298154428528259072156) (lf 3260687)) (node (node (lf 105014166282395) (lf 9371810775139363586092) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026781) (lf 1071933684510752780) (lf 35738222026781) (lf 35738222026781)) (lf 16712081639) (lf 3260747))) (node (node (node (lf 9463472261) (lf 131951864864796) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 806241100657721370) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557105825) (lf 1071941382300352538) (lf 106115557105825) (lf 106115557105825)) (lf 2056403)) (node (node (lf 7600842263877932630150) (lf 702645114417414168) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458745999) (lf 120952453726259) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995625029) (lf 13153992772) (lf 51132995625029) (lf 51132995625029)) (lf 1139548161054703836)) (node (node (lf 8043492070650799079562) (lf 1080958478769815576) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516119) (lf 74775381278728) (lf 516119) (lf 516119)) (lf 6241787937) (lf 3195163)) (node (node (lf 2214846489) (lf 1080966177230372916) (lf 2214846489) (lf 2214846489)) (node (lf 95509714816837451367415836) (lf 6051252710184853962766) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16040960235) (lf 3391845))) (node (node (node (lf 1122439) (lf 1134999474403246120) (lf 1122439) (lf 1122439)) (node (lf 11879653541) (lf 98417028759584) (lf 11879653541) (lf 11879653541)) (node (lf 116561924366468) (lf 8707655924293503942688) (lf 116561924366468) (lf 116561924366468)) (lf 16443547829)) (node (node (lf 792721505079378060) (lf 837761899331797032) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 97318524526737) (lf 130850474614894) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150809) (lf 8117450194722365145136) (lf 14430150809) (lf 14430150809)) (lf 8658083961)) (node (node (lf 6241394717) (lf 1080969474154692636) (lf 6241394717) (lf 6241394717)) (node (lf 2023575) (lf 6936669403027247153164) (lf 2023575) (lf 2023575)) (lf 13134604257418382426148) (lf 3424553)) (node (node (lf 725166411895472272) (lf 1026937269984591944) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 139101174472861) (lf 9530114062) (lf 139101174472861) (lf 139101174472861)) (lf 139104127639781) (lf 3309935)))) (node (node (node (node (lf 286727) (lf 92368641548328) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 98415418146824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 8117288053041151606810) (lf 12953575583) (lf 12953575583)) (lf 132507192058031)) (node (node (lf 756688309946753156) (lf 1144013270727770164) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 97318390243469) (lf 12616958003) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925327) (lf 792723702961012772) (lf 1925327) (lf 1925327)) (lf 16980599019)) (node (node (lf 10182981059645553180676) (lf 131953476108340) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 8855301943827497287824) (lf 8117261021547782684680) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8389369947) (lf 3211529)) (node (node (lf 8117414157133615939724) (lf 7084360466799689891884) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11585104751533025091634) (lf 120955675049996) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1612353545167495266) (lf 3522881))) (node (node (node (lf 729663413244969092) (lf 837753102903230488) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8412526040113757855876) (lf 1112510063635562508) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862469153) (lf 792718205402873882) (lf 70922862469153) (lf 70922862469153)) (lf 1007667)) (node (node (lf 7527046280383705464964) (lf 131955623551060) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060967) (lf 1048627) (lf 61026184060967) (lf 61026184060967)) (node (lf 909391) (lf 103365904662576) (lf 909391) (lf 909391)) (lf 114852675792889672658419804)) (node (node (lf 10805780617) (lf 131956697333860) (lf 10805780617) (lf 10805780617)) (node (lf 134702859493557) (lf 9127460872) (lf 134702859493557) (lf 134702859493557)) (lf 1040471) (lf 3195157)) (node (node (lf 105014032031887) (lf 1135001672419442732) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 990868892426141708) (lf 68723570860085) (lf 68723570860085)) (lf 16175112361) (lf 3211601))) (node (node (node (lf 13221601413) (lf 864777999202385950) (lf 13221601413) (lf 13221601413)) (node (lf 10920724719606218145828) (lf 84670985691162) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 869299194305118368) (lf 8781388857392947822624) (lf 869299194305118368) (lf 869299194305118368)) (lf 8389599349)) (node (node (lf 88520417992845) (lf 756690508969213980) (lf 88520417992845) (lf 88520417992845)) (node (lf 1071961176731410574) (lf 129754385449040) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804051) (lf 13154385988) (lf 14832804051) (lf 14832804051)) (lf 9335178535360133824700)) (node (node (lf 1286173) (lf 6420178592157042720796) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 1071931486695702536) (lf 1564857) (lf 1564857)) (lf 6778806307) (lf 3326235)) (node (node (lf 4362346525) (lf 1144046258828066868) (lf 4362346525) (lf 4362346525)) (node (lf 139101174472891) (lf 8117288046444081840142) (lf 139101174472891) (lf 139101174472891)) (lf 16846282987) (lf 3408231))) (node (node (node (lf 1237127) (lf 1026915282369413164) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 135800424497184) (lf 12416589993) (lf 12416589993)) (node (lf 15436792014) (lf 1062937480238071840) (lf 15436792014) (lf 15436792014)) (lf 974951)) (node (node (lf 221203) (lf 810742500590780460) (lf 221203) (lf 221203)) (node (lf 106114751783057) (lf 76974940848136) (lf 106114751783057) (lf 106114751783057)) (node (lf 14363033752) (lf 8707854098070271393852) (lf 14363033752) (lf 14363033752)) (lf 70926889590849)) (node (node (lf 6241361933) (lf 1144046257217454108) (lf 6241361933) (lf 6241361933)) (node (lf 3825639449) (lf 693631317019148300) (lf 3825639449) (lf 3825639449)) (lf 15369789605) (lf 3359023)) (node (node (lf 864779649611399312) (lf 1144050653250650184) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 139100905906333) (lf 9530507278) (lf 139100905906333) (lf 139100905906333)) (lf 139104396091565) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 105562781081664) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 1112473779751305228) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 8707601877799440515098) (lf 17114325179) (lf 17114325179)) (lf 8855513644349823500462)) (node (node (lf 1155211) (lf 1135009370007896122) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 16577495108) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925259) (lf 8781496945983028166692) (lf 1925259) (lf 1925259)) (lf 17114816731)) (node (node (lf 10671562903) (lf 131953878761530) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 720650712538939400) (lf 483379) (lf 483379)) (lf 12839492372788973043740) (lf 3195149)) (node (node (lf 18144022454287) (lf 7084387488397454164012) (lf 18144022454287) (lf 18144022454287)) (node (lf 855787295844221082) (lf 792710505600253964) (lf 855787295844221082) (lf 855787295844221082)) (lf 1892579) (lf 3227973))) (node (node (node (lf 2483101701) (lf 1143997877564981272) (lf 2483101701) (lf 2483101701)) (node (lf 3154436131) (lf 738668407637180430) (lf 3154436131) (lf 3154436131)) (node (lf 96718788228421268288176160) (lf 882790197950447642) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 2056437)) (node (node (lf 9961448981879698046982) (lf 1117018061242564708) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61027123585039) (lf 135801497845808) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695887) (lf 130853695766576) (lf 1695887) (lf 1695887)) (lf 114852675792886373586534460)) (node (node (lf 32437673631771) (lf 139654084034686) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098981675520925874) (lf 9127854088) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 12913288354633530064926) (lf 3326229)) (node (node (lf 855771900802187406) (lf 1144046258291195948) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 68723839311925) (lf 6051225688587089690638) (lf 68723839311925) (lf 68723839311925)) (lf 131956832239784) (lf 3195229))) (node (node (node (lf 1006706695) (lf 1144001176099864606) (lf 1006706695) (lf 1006706695)) (node (lf 10920724719606218129416) (lf 12013797408) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 565315) (lf 107762877497376) (lf 565315) (lf 565315)) (lf 7852564565)) (node (node (lf 97317584773263) (lf 131951865495580) (lf 97317584773263) (lf 97317584773263)) (node (lf 26941189365801) (lf 8590590003) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482325) (lf 1048656) (lf 16443482325) (lf 16443482325)) (lf 140204578824383)) (node (node (lf 51129505521691) (lf 774704902646890524) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564851) (lf 78074720927756) (lf 1564851) (lf 1564851)) (lf 1053968771944571042) (lf 3326241)) (node (node (lf 88521357631633) (lf 131954280824896) (lf 88521357631633) (lf 88521357631633)) (node (lf 103916399599773) (lf 90169483231246) (lf 103916399599773) (lf 103916399599773)) (lf 59930565189677) (lf 3178861))) (node (node (node (lf 40134926082057) (lf 1144008872681259052) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 846766897885577252) (lf 1417261) (lf 1417261)) (node (lf 126458200178822) (lf 8781641058972081029152) (lf 126458200178822) (lf 126458200178822)) (lf 2023639)) (node (node (lf 945853788618670227) (lf 131952939237420) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 97318390276241) (lf 8781280757807751200776) (lf 97318390276241) (lf 97318390276241)) (node (lf 761947) (lf 990899678751719492) (lf 761947) (lf 761947)) (lf 3195139)) (node (node (lf 103914654638235) (lf 131951999123486) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120705081) (lf 720652911562194956) (lf 8120705081) (lf 8120705081)) (lf 16443613413) (lf 3244337)) (node (node (lf 15235063971) (lf 135800021213210) (lf 15235063971) (lf 15235063971)) (node (lf 9298010295745849426076) (lf 8117450176030667472910) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8855504637150434525356) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 16107307147) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 9395658764) (lf 125906229469349) (lf 125906229469349)) (node (lf 9371810785588751483038) (lf 107762474844186) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16175194349)) (node (node (lf 1206980094170578948) (lf 1026926277485690944) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130304812884109) (lf 2023504) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758931085) (lf 1062939679261327396) (lf 13758931085) (lf 13758931085)) (lf 9372081034554964132026)) (node (node (lf 1253401) (lf 1116998270368809024) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 720650715760164872) (lf 1532083) (lf 1532083)) (lf 1135028616763703500) (lf 3326221)) (node (node (lf 2080563215) (lf 864785691287486508) (lf 2080563215) (lf 2080563215)) (node (lf 1126004372998078618) (lf 8117450174931155845132) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040911015) (lf 3539273))) (node (node (node (lf 4630618117) (lf 810733704162213916) (lf 4630618117) (lf 4630618117)) (node (lf 15503515811) (lf 720660606197432346) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421857) (lf 84670985928730) (lf 106115691421857) (lf 106115691421857)) (lf 2056439)) (node (node (lf 96217938927759) (lf 139654083993726) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155279) (lf 990895284127760444) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 120958896275516) (lf 14430150867) (lf 14430150867)) (lf 139104664527069)) (node (node (lf 85232590957988797898440714) (lf 8412471985918548705304) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516153) (lf 882780299124572168) (lf 516153) (lf 516153)) (lf 1056849) (lf 3473689)) (node (node (lf 18144022470681) (lf 1080962878292787246) (lf 18144022470681) (lf 18144022470681)) (node (lf 33538661785629) (lf 693632413309550606) (lf 33538661785629) (lf 33538661785629)) (lf 1925227) (lf 3211615))) (node (node (node (lf 9666265043505212620807) (lf 864783496760524840) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 11879653543) (lf 846764694902824992) (lf 11879653543) (lf 11879653543)) (node (lf 11953868501719538221060) (lf 130852622024736) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16980549861)) (node (node (lf 97317584773257) (lf 86871082860574) (lf 97317584773257) (lf 97317584773257)) (node (lf 1369121227842879528) (lf 120958292590684) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1761367) (lf 130857722298476) (lf 1761367) (lf 1761367)) (lf 140204243271870)) (node (node (lf 33537051025421) (lf 1080962877084827676) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564823) (lf 8781289767206029213708) (lf 1564823) (lf 1564823)) (lf 64328745918533) (lf 3227941)) (node (node (lf 88521223381137) (lf 1144046259633373248) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557138589) (lf 8781388847497343172622) (lf 106115557138589) (lf 106115557138589)) (lf 1639378441399517228) (lf 3342701))) (node (node (node (lf 9740205152083657170950) (lf 1135002772938129454) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 33538393350157) (lf 90167940087844) (lf 33538393350157) (lf 33538393350157)) (node (lf 745539) (lf 96768029491236) (lf 745539) (lf 745539)) (lf 1693423836756623416)) (node (node (lf 3557007385) (lf 1035923581471342638) (lf 3557007385) (lf 3557007385)) (node (lf 132503030833297) (lf 6936615357632695353352) (lf 132503030833297) (lf 132503030833297)) (node (lf 745499) (lf 120954869743696) (lf 745499) (lf 745499)) (lf 3416479)) (node (node (lf 121508719730843) (lf 9150449844055423057960) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416622761) (lf 90169349013516) (lf 12416622761) (lf 12416622761)) (lf 16443547813) (lf 3473719)) (node (node (lf 55528088969251) (lf 1112466082901360648) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592303) (lf 1062927584633421838) (lf 4362592303) (lf 4362592303)) (lf 1957999) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 9127223304) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 1071934785230585870) (lf 8523341855) (lf 8523341855)) (lf 13503584176538181550126)) (node (node (lf 756683911430455428) (lf 131953476067380) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403915789) (lf 90168543830052) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925325) (lf 129753378816036) (lf 1925325) (lf 1925325)) (lf 8389615675)) (node (node (lf 10182981046451145162756) (lf 98965710766132) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 8855301943827497320616) (lf 6051225685288554807304) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846119067) (lf 1071977666184069212) (lf 16846119067) (lf 16846119067)) (lf 3383707)) (node (node (lf 846764701413228684) (lf 9372080988917983051816) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416524441) (lf 96766418878476) (lf 12416524441) (lf 12416524441)) (lf 134705543946405) (lf 3309885))) (node (node (node (lf 1204363) (lf 756688309610414104) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 135799081926668) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 10335813658) (lf 70922862567473) (lf 70922862567473)) (lf 1007733)) (node (node (lf 95118293082253) (lf 1144019867797536832) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763625100) (lf 15838666860) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 663631) (lf 990882086565675044) (lf 663631) (lf 663631)) (lf 70926889492541)) (node (node (lf 10805780631) (lf 138548129792072) (lf 10805780631) (lf 10805780631)) (node (lf 4094074917) (lf 96766150443016) (lf 4094074917) (lf 4094074917)) (lf 1135028616360984732) (lf 3293455)) (node (node (lf 88521357582479) (lf 1026915279751938092) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311931) (lf 76974404534284) (lf 68723839311931) (lf 68723839311931)) (lf 16175128745) (lf 3293515))) (node (node (node (lf 11074084997) (lf 1116978478823964700) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 792718204798894106) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115288670369) (lf 90170691190816) (lf 106115288670369) (lf 106115288670369)) (lf 2056371)) (node (node (lf 7600842271574581174410) (lf 783709907710230552) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 855780697969049742) (lf 120958292295760) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5704933445) (lf 120959433146436) (lf 5704933445) (lf 5704933445)) (lf 1139548161054703804)) (node (node (lf 8043618172539944263818) (lf 9297933715856727310360) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 319511) (lf 8707854069482969071624) (lf 319511) (lf 319511)) (lf 8657805345) (lf 3244315)) (node (node (lf 4362346527) (lf 864790089333997620) (lf 4362346527) (lf 4362346527)) (node (lf 95509714830349899516968988) (lf 87970459942926) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15906726115) (lf 3457381))) (node (node (node (lf 10134610055) (lf 1144006673658003496) (lf 10134610055) (lf 10134610055)) (node (lf 101716168319113) (lf 990879885126164512) (lf 101716168319113) (lf 101716168319113)) (node (lf 125358017388676) (lf 8781442900588476366880) (lf 125358017388676) (lf 125358017388676)) (lf 16443416757)) (node (node (lf 792721505079378056) (lf 92368640999464) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 132503030849709) (lf 5239505895649074839560) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711868569) (lf 990888681219424304) (lf 16711868569) (lf 16711868569)) (lf 70927023808577)) (node (node (lf 33537319477261) (lf 1144000075715379228) (lf 33537319477261) (lf 33537319477261)) (node (lf 9076653869361316282518) (lf 693631313797922828) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 13134604253569890156580) (lf 3457321)) (node (node (lf 864779649745649816) (lf 1144030862041055304) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 103915996946589) (lf 120955809267726) (lf 103915996946589) (lf 103915996946589)) (lf 139104127639725) (lf 3342703)))) (node (node (node (node (lf 548871) (lf 94567664803884) (lf 548871) (lf 548871)) (node (lf 88255274414894044026257412) (lf 990866690986631176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 90170288537626) (lf 17114341567) (lf 17114341567)) (lf 140203907735727)) (node (node (lf 106507) (lf 864793392365174842) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 12617932860) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695883) (lf 7231970443788607258660) (lf 1695883) (lf 1695883)) (lf 16980599003)) (node (node (lf 2080579607) (lf 1135006071808557108) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827363070096) (lf 8781343808202534502408) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 51133398294557) (lf 3227913)) (node (node (lf 990895282651873420) (lf 810742495758942252) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 94905178124558541550665754) (lf 129751768203276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13208400242012121219110) (lf 3547567))) (node (node (node (lf 1089541) (lf 864774700667502616) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 98415686975500) (lf 2751782947) (lf 2751782947)) (node (lf 96716463925156082222497824) (lf 8117414153830718210074) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 811059)) (node (node (lf 7527046286980976582794) (lf 131955757768790) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34637904994319) (lf 1466496) (lf 34637904994319) (lf 34637904994319)) (node (lf 647183) (lf 11811815472) (lf 647183) (lf 647183)) (lf 114852675792889672658288700)) (node (node (lf 12416458905) (lf 131956831551590) (lf 12416458905) (lf 12416458905)) (node (lf 134702859460773) (lf 120955406614536) (lf 134702859460773) (lf 134702859460773)) (lf 712735) (lf 3227925)) (node (node (lf 7010483411371519295630) (lf 1144008871808401452) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064438813) (lf 8781713105571002810380) (lf 33539064438813) (lf 33539064438813)) (lf 16711983273) (lf 3244369))) (node (node (node (lf 13221798021) (lf 131951999672350) (lf 13221798021) (lf 13221798021)) (node (lf 10920688686960707141640) (lf 84670986248218) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 869299194305052832) (lf 738678308409212960) (lf 869299194305052832) (lf 869299194305052832)) (lf 8121131109)) (node (node (lf 97316511015053) (lf 783712106733486108) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715618958) (lf 129750358917200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916741) (lf 14764703824) (lf 14295916741) (lf 14295916741)) (lf 1139544861982818492)) (node (node (lf 2214830107) (lf 7895918118056491204636) (lf 2214830107) (lf 2214830107)) (node (lf 1515687) (lf 5682236762817187397644) (lf 1515687) (lf 1515687)) (lf 7181492323) (lf 3178785)) (node (node (lf 4362346521) (lf 1080969476167958586) (lf 4362346521) (lf 4362346521)) (node (lf 103916399665325) (lf 8707583856803861233678) (lf 103916399665325) (lf 103916399665325)) (lf 1126030764565946594) (lf 3424615))) (node (node (node (lf 1368199) (lf 131952939196460) (lf 1368199) (lf 1368199)) (node (lf 11879653513) (lf 11006271524) (lf 11879653513) (lf 11879653513)) (node (lf 14362984582) (lf 1071944679627030560) (lf 14362984582) (lf 14362984582)) (lf 2040055)) (node (node (lf 10403111059) (lf 837764098355052588) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 630578719991365640) (lf 132504104607919) (lf 132504104607919)) (node (lf 16644751512) (lf 990899676335702084) (lf 16644751512) (lf 16644751512)) (lf 8658067521)) (node (node (lf 6241624093) (lf 6420241643651337650206) (lf 6241624093) (lf 6241624093)) (node (lf 8120639541) (lf 6051252709085342334988) (lf 8120639541) (lf 8120639541)) (lf 130307497681093) (lf 3440943)) (node (node (lf 2617548835) (lf 1144052852273938504) (lf 2617548835) (lf 2617548835)) (node (lf 7084401006900703232156) (lf 792711605111881742) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 139104127590573) (lf 3539315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557897359444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 806232303625043980) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 738675009874329626) (lf 12819226783) (lf 12819226783)) (lf 9372026984762365821102)) (node (node (lf 1171595) (lf 1144016569262653498) (lf 1171595) (lf 1171595)) (node (lf 103915460010125) (lf 655411) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173398220938) (lf 882795692287361060) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 17114816699)) (node (node (lf 10268893319) (lf 1135009370343440442) (lf 10268893319) (lf 10268893319)) (node (lf 417827) (lf 8117288043145546956808) (lf 417827) (lf 417827)) (lf 121510733455517) (lf 3244301)) (node (node (lf 2214846491) (lf 837764093523214380) (lf 2214846491) (lf 2214846491)) (node (lf 1126004373065261234) (lf 8117414146134136815628) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1958119) (lf 3260741))) (node (node (node (lf 4630585349) (lf 756690508633669660) (lf 4630585349) (lf 4630585349)) (node (lf 6912598055) (lf 9529876494) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268019740704) (lf 990876586591518746) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 2007267)) (node (node (lf 9961593097067773902854) (lf 1144039659006836836) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11142328850567662002214) (lf 990888681219186736) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040714383) (lf 11812208688) (lf 16040714383) (lf 16040714383)) (lf 139105067180253)) (node (node (lf 50029859676187) (lf 6641530511643681980440) (lf 50029859676187) (lf 50029859676187)) (node (lf 1098979476296319140) (lf 792708306576998408) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 761937) (lf 3375385)) (node (node (lf 855771900802154638) (lf 9298276000423524368428) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738221912093) (lf 84671925010446) (lf 35738221912093) (lf 35738221912093)) (lf 136354878750888) (lf 3277149))) (node (node (node (lf 2617319431) (lf 774711504212951080) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824421) (lf 10738393120) (lf 97318121824421) (lf 97318121824421)) (node (lf 680003) (lf 10738073632) (lf 680003) (lf 680003)) (lf 7852564533)) (node (node (lf 88520417976457) (lf 1134992877669023772) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737416622121) (lf 12013535312) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416773) (lf 129757136912476) (lf 16443416773) (lf 16443416773)) (lf 140204511772910)) (node (node (lf 1946378253) (lf 1080958479038251036) (lf 1946378253) (lf 1946378253)) (node (lf 1466535) (lf 6936615359831718608908) (lf 1466535) (lf 1466535)) (lf 1876069) (lf 3359011)) (node (node (lf 106113677910173) (lf 1144019866924679232) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021037) (lf 6936714440123032567822) (lf 139100906021037) (lf 139100906021037)) (lf 68726792429613) (lf 3195245))) (node (node (node (lf 9740061028098481635332) (lf 810743599766863918) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538393350181) (lf 882803944261713956) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 990879887542419488) (lf 44535120437257) (lf 44535120437257)) (lf 2039929)) (node (node (lf 1946361875) (lf 810743600102408238) (lf 1946361875) (lf 1946361875)) (node (lf 132503030833321) (lf 5682236760618164142088) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241869851) (lf 1071964472044535876) (lf 6241869851) (lf 6241869851)) (lf 3227907)) (node (node (lf 121506840682651) (lf 1144001175227007006) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825541145) (lf 8117288045344570212364) (lf 3825541145) (lf 3825541145)) (lf 15906676933) (lf 3309873)) (node (node (lf 1017911383462019235) (lf 135800423866400) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808193998979228) (lf 8707745986390446866446) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 9298240007368015970476) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 16107307075) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 12013633548) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 10335420442) (lf 1581121) (lf 1581121)) (lf 132507192107185)) (node (node (lf 1206988890263601156) (lf 1035933476740448320) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 846773498580074636) (lf 14764703795) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15906611405) (lf 1071946878650286116) (lf 15906611405) (lf 15906611405)) (lf 2072701)) (node (node (lf 2214797321) (lf 1135012668878323776) (lf 2214797321) (lf 2214797321)) (node (lf 1466531) (lf 90169080578056) (lf 1466531) (lf 1466531)) (lf 995415378645057692) (lf 3162383)) (node (node (lf 4228112399) (lf 1080969475228434476) (lf 4228112399) (lf 4228112399)) (node (lf 1548349) (lf 882782501369053196) (lf 1548349) (lf 1548349)) (lf 16175128805) (lf 3162443))) (node (node (node (lf 303109) (lf 837755301926486044) (lf 303109) (lf 303109)) (node (lf 15503581351) (lf 10335182874) (lf 15503581351) (lf 15503581351)) (node (lf 106115691323553) (lf 8781641055673546145818) (lf 106115691323553) (lf 106115691323553)) (lf 2023651)) (node (node (lf 113810124972175) (lf 1135043454868357240) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458762415) (lf 1112510066856788028) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 129754989428796) (lf 14295916691) (lf 14295916691)) (lf 139104664527037)) (node (node (lf 87421711769747) (lf 6862963498122637312024) (lf 87421711769747) (lf 87421711769747)) (node (lf 466967) (lf 990866690986868744) (lf 466967) (lf 466967)) (lf 663585) (lf 3490073)) (node (node (lf 35736342749213) (lf 1080969475362652206) (lf 35736342749213) (lf 35736342749213)) (node (lf 95507501207548606221221916) (lf 8707556835206096961550) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 7449976939) (lf 3318163))) (node (node (node (lf 9597689991) (lf 954855489308098600) (lf 9597689991) (lf 9597689991)) (node (lf 11342766217) (lf 846775146974248992) (lf 11342766217) (lf 11342766217)) (node (lf 11953940559313576148996) (lf 10738466848) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980549845)) (node (node (lf 6493974569610265067656) (lf 131951999713310) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1369129474381430828) (lf 120954869964892) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761491) (lf 15838740588) (lf 1761491) (lf 1761491)) (lf 70927023841401)) (node (node (lf 51129237069837) (lf 9371756723147742019612) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023615) (lf 639588121490604044) (lf 2023615) (lf 2023615)) (lf 64328745918501) (lf 3309861)) (node (node (lf 106113677893785) (lf 9298276011418640646208) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472885) (lf 738668412804562958) (lf 139101174472885) (lf 139101174472885)) (lf 13429788191944845590572) (lf 3162479))) (node (node (node (lf 9740205152083657170948) (lf 837768496066019380) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59927477755949) (lf 135800692539428) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 103365099356196) (lf 876635) (lf 876635)) (lf 2040053)) (node (node (lf 5704491033) (lf 131953073455150) (lf 5704491033) (lf 5704491033)) (node (lf 106114751733905) (lf 8117206978352254140424) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832853203) (lf 1071986461069115472) (lf 14832853203) (lf 14832853203)) (lf 3449251)) (node (node (lf 103914654638221) (lf 9371810772940340330536) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622745) (lf 6936714439023520940044) (lf 12416622745) (lf 12416622745)) (lf 15369543845) (lf 3522871)) (node (node (lf 55528357404707) (lf 639585917299965960) (lf 55528357404707) (lf 55528357404707)) (node (lf 4362592287) (lf 1071934784022380558) (lf 4362592287) (lf 4362592287)) (lf 69826438291503) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p23990 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x222c46183a9081e1b3444a4d7d875e21fa436c275040221b44438d7d1119361604c80951822055c5bf4d81914a146c0f386e50de2229c45086710d16106c3638d758c3a1b62414c49309121bac37288691afe20a40a685231aea360417c8d8385f620726c0c86f0606203a6bac8390d161b1c6ba85ef812a00a400d829f0bde08a241cc095117a324443a4829905220e26bfc31b06f60cd2434cd7f114920e604a88690a36210c41c8c918bda0a92434c0950052006c43988bb053e0a942f582289053360c28d887305f622ea09ac4930912026404a8135030e148c6488d811afe113c434882901fa360e42182fb107120a641482fb106121a643482fb110d360618d833506f635fe37286f1114e21ac450868b0bda1b1a648c0990912124c04a81870a4600a400d827519220c6c19c8335044e0dec37286f1114e22846bec68b1af717a43634c91813212242498095030e148c13a80290036088c04c897f012a061c37286f11af635f46488d729afb1a2c446883f1ac13246227809912fe02540c386c71afa08046238549192220fe1de83a9107d35f6443888d0c3e19c420786d89af7026404a81871af3209c6bc8836826b35a428d86bb0d8604d441388370de221741ef8d7981fa216209ac1351ae21bc46b983e31aef20e46bac82901fa21a26b9c881105e03f44204d7187be0fa46b6c6f110d504d66b683df07a60c6c13a802900361b9437888a7105e223c42086710396192c09a8d6f866e15b411341358132025c1a68351035e213409a8c089adb09d41cf80290036088c04a8d61105620f40e58d6b988e316c1438b709ad30e7c24984890a4622941f081b51ace0f746b24d678dd621926b2cd611ac71bac4454d6186f219a418986510402357e33d83291aa721543fa48a58dd61bc445241b58dd621ca0d8c1b106ba06d2606cc0d16c305b40ad8b608e7b19c439e48af883622ba382c7050f19303604c809516ee055c6064a778926122404c80950312061c1f5851c8e771fe439d48bf88120e52457c099012e046c0dc47d18fd21f4243cc4930912060c28f4855900e1de240dc6970db51f2e383877b06911d963fc87648e7f202c3e5473d881e206a380c0991096215443a8897026a0ebc60d460d86ee094c09187670fd21cf22ccc665066d0bb60968088859b183416982cd092a123c17687010bfa188443188b90c2a185c340867f0b42166443c873f114222bc45988bf040a354a45fc3fd06e208c412687610e0e1db415b48af8052006c145822910f70c6c19a473f85f22072381c7030e7d21e645984890036119c4548863005200844378309060e089c101840f10f220c404488be90f319bc04b809509d2078c45680e108b604a453b836685db123c010887b05da21e2380c60d0e0222e42478021115e167c23848af8b6e19cc4108303115d22fe03a8b1e915f228c69e86ef117e220e34586d68e031834166848f00420bb4380486d90da080c100888290db21b41028868909f2274101886a86670c6c199470190c61c0404a809700e2207407088a900ea20c427381d9115e14bc4274d53910e0cde18d83368e030b4c04c80950042006c38084e9115a354c04380dd1abe0624421851118b2152461b81571741357e24984890132025428e851f030e0fb41f283069aa714f4596470190c608c4010801b106202241bb82530ece1c0439e8b2d0a9220740918d53022222b427188ae9aa7025c04a80e10376048c08780ff109e0754421460d8c1a354a6aec0951ab731f46598287170d35661448cac9aaf1a1c1c6c3150719183604b80950042006c6ab85a51042038c6aa808885db169423842cd859a0bb46a9860d1aaf008424784709aab025c04a8d5501c5354e04b80950042006c6a98089010e355609680e49aa7025c04a8d5181c62072176c2cd057e188445c866f103a0bb445086e90dde22f445d881b8d161b6a40cc2030499203637488a0859b025c16582cd0ce608fc168840b10320bc42d28820859b025c16582cd101a22e4337881d05da206645086ef0dd222ec45e84190d161b62406c2f10b562082166c2d30b6a0bc417382ef10362034119866d103220544078371040609343b0854b0e0e1f2c2c842cb85960d6c1664d4d9a9a041a6a7c1f3048135363cb87318fc61cc26a5c50302890cc618d83308d9f1b3c31a86ca92ff0c74348839a8d9b0c741ca44538cbe1b32227c453069a113a4bec97f0dca25f26a4c181009a02aa6a3c4ad094e2ffa6a2c0950536128c02580ac9a871f643cac7f10f2935061ad844a9a2701346894d3f812a013424e80ac9a7b230437488a29a770a340564d39812e031269bc03b04f2027c69ac2dd0e2a200c3b9423b812e030c0628087010a046c20b838704751be604f87170df21e5422f47b78fc61eda699c4550ac2010c22f4d318f321d7e3df875e9a5f105c1b34d2d856202e268ac03b1a2a027e047809e8173024405c4d2b84de021a694c80b0ef5349e13180869a4b0094691c59708e1348613580869a3f1c4c68ec8010e3d049609283669a3720043a14d198e8a200c3904d178fb61efc38d4d15841a1d7638b83458fe21d7219fc33f068a10ca11dc67304760d9a689c49d08cd34461ff81c7086d343e2a5856486d70dac189820707620ca2686c26d04ba0d9a685c36b074210c2684c54b0b1d) (q (ReplayFast.packedGroup 6 0x1b1c26682a51126222442383ab117217a42f688b5026a21c2152c6710b6216a42d785550bea192c1aa83570db2185417182c68313040c15281891a790a960818241031313a42d88189106109061c188c111720c04225840d0a6221420c6c65f031a040c12086c90d9e1a2c08842418206197c0c6809912fe090434586b70706025437288bd0602112c152840d0e01090632f818d02061b1c12081118b1e0444372888c822302644bf802900361b9445e8897060217a42f683ab107208ac08888b68483040c1c18495091e1224338840f0db2112c174861f05e618542d185f4831b06343788880831b19dc34586c7013225fc014801b0de221a4450884104ea20fc2f4889d026b08ac088c2071b09040e04c82cd0222063412086f1026a21742f7897f111e182c44086fd1082040c1d5865f1ac221a237ec099012a061a081c8991102040c420460b8636198419ac37f066917be0c682cd026a19dc34586710de22174450811109261224014801b0bde220418d866106fe0fac6b883e90c16147c2668d6f0c9517be1cf83790cd2025418986511ac219ec43587f50bda1bf43bc832903f20a8c17e8814826b0b34120818d02221cf438386e510ce04d4446839f07c61db209ac09912fe1b94014801b070a113c226840f10ce22f444688970bde04d41d48201044631fa3b7c24d069234a43b046ff8cc20cda120c2cd04821bc440a82cd0de20904088818d0cee228437f84e50d16124c24480950052006c0ee851f0c1621ac17e85ed054a0a8c3628d710afa08a237fc89b102a0764297884c8cef1b9433b42418222078c0c682cd0e7a1b9441241b582b205ac0b78b68831b044416688a50dfe1dbc3fc818d036a103c33883850ece049c36d86dd0c8e09041b341b58dd621220c6c7f9059a22940888d67013202540ef818d073e0f741f08d631ac206d23fcc2cd114a1dbc2078111070a124c244852303be35a422647f78ce2220a3bdc16118111d9e04c8095181a026404a87668edb358443a476782c2053c0b28b688e0f0c6c1ef837b0c53198419a44038d161f3a17dc7e90ecd0ade1a4877b0e0e1fcc33d4135812a0bec09a82a48313221c07e8842826b0254014801b05f617ac114829e82230adc09a82cd0dd61b943148189022217bc3b7887507c620e20c4c86510ae218c1f185ed0d9d0446314840f059a1bac15b81350cd202641bc87f710e61bfc41982fb0eda21f411881110ff2203c0c487370e0e1dec1a48403112a0c741e583948313026404a81230376072c0c48848901f02641888313062a358c44a83db07291fe604b809500e2038c41141118222043c45888af10a51fde39e86288f9f19c436d46cb8c3a1b3a314c2cd0de21b9415b8135114a21ac45088a70bda1a2c36583ed1ae235ca15bc2cd056e1b9431486778de2229a314c2b7026a182a307c7f90fed182e16688a504ea026437888a110ba182c4408d61073e0ea44bf888e8c170de434586710cd2198436285d10bd2213c44e864f0cf61fd437e87c50aca152c44f860b0dad0ade09a82cd0cee0adc3b786eb0c520f7430788488edf1bac37288c28c1f1bfc6b38099012a1bac41981cb0eda21f4307844516c231623b6c09705de20f2307c099012a0b546588c1902be2e1a120c0290042182c30782408dff1bac45d46299ace19dc1cf8d64856f0b3409a8677073e0f941ef83cd101e18a415b8d6110fd18a62c786e5106a03f4446458f8dca212a15bc671081e1a2c36c8d610bfa0de433488870c16183c442887704660b5420182b70eda1dbc38386ff0fe61f3c33d86290b1d203e16681350cee0f941ef8d788cef09d404c80950052006c45f86eb0dca19dc407886510b6219c367868b0bd21b240c7822710c2198441b8859075e081c408480f84ea1bac3728677117e203c44a8897081e209a407c2750dd61b9433b80290036203c40b840f104e21241d7882908960dec1118d6304022042414c3031045204604c80951021209e33886cf0d1635d240bc27501320254014801b1096230c1d786cf0bd2089c45b82031023324c608815f16fd203e04a8099031d19de24a8489117a22ec367868b0bea197436445ef8dca22f417d8874826b0b3409a84890926147428f8099012a19dc4088187102e078440780951b060a9435e8d7f0bdd205e04a802900361bc4434886b0cc2197435e8229054d20461f283ed1ad919de16681350912124c28e851f01320254408818714ee0f94378867690231b9424484930a3a21e4408851e9027048c38187fc90231bc440986350d1620d44538d7f03c22042409c2750052006c40986bd102e22842f482270cee0ce618d8338902f02644bf8d7f03c2209c6bf8811902e04044084813813225fc36386610cee07844098827904e20ac414882c9027204c42c810110bd204e408881310530ea46b04677913220bc0808880826b0b3426684d5026a20a40c18d690d8621b40f386e5059a19dc37888a7115e13ba436c39f0052006c1ef83e3088a088c6bb82cd0dca357404b8d7905aa3584443888d10ee20f630782ca905300a400d882904ea36046bf82230dd61b94436886510b2218c433851b107a1a2c41b86c71b0a17a4103886090db09d4014801b0446222c436883d18fd222e4458d64917f026418e88be907b026428d897f107e35f441e488b8132) (ReplayFast.packedGroup 6 0x24405d432986260ca205ac091016902de04880b68f830fec685409d811e0272050c08f0141028e04780a28f1f0c7441547898966348a37ac78f0de91dae3c7876a8e831e3c3a046fb8f121bea3a6c7890e991cd63c487348e531e24394475990061d6200bc803002d1d6e401875a80bb1f0402e47bf8fd21f1a3ddc8070fd51e9e40388048f4b201c3e241f1901607c23c3c7bf0f0d1bde3f886f68e13200438446f390021bca3d1c8010fbd1e8640087ba8c631fbc318479f8fda18c2240c7a509011df63d184808eb31e8424047578f4e1202384c79f09010d263be834883e31d5c0f846f58eb207c202ec70900b9005e37a80168df71bec00b46f78dee005a379c6f3002d224e0b980ab090a05123b6c0950ed9224604c8d4a828f02640a341438132050a0a4c0990291052e04c814a8183025c06040c9812e032236bc6710dad0e7618e839c87370c741cd46d98ce21b620a2c099028902be04a80ae8163025405840a9812a02a236ec6710db903d619080f486d7195c1b541f7863e07da447c4b31a49031e04b80c68187025c06140ad812a02b2055c0950155031625b80c4892b023c0ab80ed092a028a446c5af0e1921f622a887c91171654325487d90fa1172444c4b3092d217e280885e9053126441448878906122c28f48858d3e1482441c2b906cd1f963df87e4910315ac2bd864a90ff1b4c302487d81fe01e243cc0dd011921de01e82870ac21be243ac0910e1a1c8403c80b7023a064c0f2487180c221c2439c43f057e0c32433c0d710cd21c603183669037025406d84a1103521be2df860490db203c03c83770edd21ae24c809501b63522434cd430bb5219e04a84a10302011405547118f121c42432c28718fd0236096826f0117022c00c808c8cbb197436348638932134c161c04f08c908b61348366844b08b400f8224818b025c03482c3018921860d5836690bf13fc325485d84e20d9a3bfc3490f1e1dfa3a2c8030e89216e24c80490b1d2166386871590061c5242bcabd157e0d9a429c04f08cd21461c181ec909f1a543e7484d930a1b944c34399863a104c1cc484b92421b9448e4849863a0e62423c75303a1210e0b5816f17411fae3f5863090830094113483f89861492396c499107d01fe401872c80fb01fc000807c907f147426c84d1106920f6085872f8fe21cba3a1c74310021e421cbc31d072d1d3e0e8874310021d3a41cc05f019634e241bc05f008a032c04347558f121d5241ac497106717342e5864a9063130c075810a905f0124233482d81da0412415c691072d1f8e1c1844a8f0b1f8c3c2471d8f121c72414c4d30a3d1d4e3f187528f6b200c3da4827812e033440e80190185209604a805f0196030a411c49d009a15fc2334821812e017c06880c2903b128404b80cd1037060405548178062027a40ac47b101120460c181ec901f00c403d47498fc61d22406c06508e120263ed809e8ff30c8418f802c8fb7345c2ee47d784860b823d4c69f0bb91dde3df8776891f00f42474027804e007425180b08f27023c01c816101391e360d381a906cd1e0601c80a31a2e176a3bcc7bf0fb51db624e80b088d3013c23447678ce2105440d433586360cd21cac31d07291cf603c871f8e3e2004385470f86a20d340dc47018f52120237ec5af0f591b6e38e87890f650e5620983948d9732bc2a18cb08d171fc4387467d8e4219de40187d6871f0c541c7462986a20d340d7460b89fa066c09d45ef83c2113a2f4c489013d16be40187928b1f134c23244958276124e68d8712891f027422e84898e3a1e243cd43018f1a1e3c40442f790161e020c6c6690cf906261ae8132820715a43254029831200a40c6848f0206062401483010b52125404b87f70c2a106411c82c705d62072014c02907be0f940c48103103a210c44382ff1aaa03f441842f3825a021209ac3130ca204d2166c12d03cd0a96266864a8313040c24780210b4e11c209ac66906de357a014c10300520c6c1be8628822319143644029813225fc0818495091e122400d8135005216c42d78465054a06244438891115a22a4459818d08b6044443783a9040e323a152c66f0b5216c434586db0fee08ae20c8614822302541798189053d00a6081811106020e0c014801b11720a94207844b05e60b3417b822a860322e437888a0859b044404c897f059a0bde0818495091e22e437882a5114219c43458383081e1b6422582e90b461852166c887112222cc2f4886e822302644bf810302221a2c166830105ee124c2c786f1003600a4115888f1102227443585e9840e0ea463f458f803600a411588931112228c45a88710742081c63f44938cba35ea180c103026a044416683010052006c2f4835b0bde0d3413985ad04550c06180858f092517be04a8c908927124c244851f0bdd17a6088868b0ce204d424984890db217a428f86ca8bdf1d9c42086f1108d17a60888103059a04d42c785ef09e207742f445ef812e025406f85e990421bc440a458f813202540c38301825a13c2166c383081e0c042254111826a040c1668301089e0444120c1df09e1044616684930912147c12081110d9d0b3633b8d3c826b026404a81350a36063a152c6e51179063640688bc8313025c04a826b04ca354209ac65f013225fc0818495091e122404b8029003606340c4868b0d92))) (q (ReplayFast.packedGroup 6 0x392623b8d089c8f00c402a880b016e203c03c8405021e0b5411887e8910b00f404f87150f5a1c5c3ca848508ba12e426188851029391601c816d0139390e37e845c9c83057c71fc03d013938f622a803d099205b404e87130e2e1c6438487950f6e174c2304e3b8032008c281817b02922244058852308260f5c3c74e39896e34e26e5c4a31b9517ee04484e708dd17ce2f984870bf538de08781c5024534be323863d047e34ba347c68d0d1e125a71ac1d9017a06da162c2c50352031a719c499092d38c625081810a3d38be22a84770df138b6328867a9c5701ac25a8d3888031b8c20084329c530ffc2194e2787d60cd21ccc1410731389623d8e238f5e12e2710c4ab097237cc05c4e1f8b8a17da451c091033613f445180b69c3b036c0574e1b90be1adc28e4e1980760a1c04f4e178c3e12dc30a4e15851a02c2709c69f0a3938460bd80ae9c1f1c243ea85dc8f8f012c3e34e0d849a381670285649abb18846ae4e0b892217d2704c1771c0f140c28f4e058f4a1d8a701c4910a3d21f601b87ad0f5e1c542d7868b10fa02726cbc0331b2d38060c08d8e9bff140c0a44127825e049c1b34dfd8d3e148a385c8bd0e1535ee2fd85f50d1a35ea6fdc265051e0c3a6fcc6f70e2d37de2668d7c9beb17242e384d909a2192a6f9c7290f6537c638887b29a7700c469d4def806237b62ed8deb9a2e027a36dc6db013d37a627b8758957b03b455e482b81aa20ac160878d088e09841824de78072027a3b8cd1d0ee13796011808891471ca4380421f8cca087a3abc8a30ead378e006807a9bc3155c34f85f890931a444244ddd84f616fc6ee8dc49a6334c41064ddf84860c226eec7790ead376e021856108c13766270846e9baf090c045421f843e0cca412c825082e20e241ac4b31069375615880ba9b3705246cd8144847712d40328471047611ba6e9c0650f1134b62588d2c9ba312840bd80aa9b9f0dbc33c4db99b7222426e6c0ed1b5d34260208d089b97036414a80ac9b9315bc2c0864a89031edc2404dc7832a22522a9c04d093a163a11ec23d0aa607da6e2c5611b8716fc2ed485d84be21726e0c13102520d9a6dfc7150f25220e25687088f73030c4418d388e6b1cd43dc4dbd88220e5a6ddc02b01d608a419181049107105c4414d27808e017c0698d269b7306b46dbc49702921a641cb4db58e1a1c5444f4db388ca119c2b58a769b630d9c34085ba842b085401644698afe11a26d7c1971b5b13f409d4d3b82c234ec6cb4861835a21826d5c65b0d020cca6d4c0250451369e30b859f0c35369602380850112098c0724da380de0d9a6d0c4af033202da6cfc67f0b6d367605b8d1f0139366e209878e9b33015403c4d7f9afe02726cbc11f00f136562cb85b49b27128c14d804b016136462e288889b1f128c06d8295015d363624488a49b1702746c4c7310e311d1e39787469b0f09e404f449583361252685c49b1a15020e02380829b0b12bc0cd80ba9b07034425b80c50f1a20826c0c4dd0b1611d244ec4b7113935fe244845e9afb17246bdc5c70c9535e607681570c1535de38e87009aeb217c32585c9092d35ce24d84969ae3090c03d4d658936359244cc5c50966187444c4d6f915a1c7c03b4d25895e34926b4cd690c9535b60fa8d698b2a15526b3c02b044d35962c288529ac709e4125881710b2203a6b0c1a30191357e282864a9abb035441582c1018a06a40d3878d1a1a111c1864d55893e17c46a8c6bd10be125a6a5c49f0aea15a442f85230a3e1adc1524d4988221e3a69ec157117534ee42c809c9a5305b4264848e9a4b066c05b4d2388ba232408089069163064c45848c180922302179c0d100be0bca685c577105d3426264845c992715dc6894c9181b60a5469f46d98e26028a235c04f0b0a11aa34bcd3903aa032220ac4150d2e1b62081c57502051efe2b287bf0f3d323e241848d0be90d263e883489833030c0338366981b171430f85f4915b12c44564b618e92120255fc5c50c3a17d255ec4fd0e021d3409d48c3918617242e38a77899e135c325412b89ee04f2092c12b0249261e389809c930b080c22f49218c4615e42fa491d8cbe1b22083c4c3020d230e24d86230aee17d23a1c743117d020e135808281eb12fc07a48c180ca021245fc0ed02b604ea45ecd1d016d22ee076813a91731e3c29146638cc616222e9c5d30a291d0e3a188a4916f165c23648b581ea00b2446c88d08bd22ce096808a91630aac06048af893a013405548ad80aa34b2454c2a7061d164e0fa8592914f12d403582ab019102860b680a08ae715cc2c3864a914b132423048a38fca180a450c4f701da04f244fc0310139227606a82c11a71226e25988998b2e185244bc4fd0929225602a80b690ef0a0440b486d896611ba2c9c56d0b261552415c0d5058212dc063480b80aa02e2180c3010d5d201e25a806b0191201604f80010171200e135808890031a5c20a83968fe3066c305800b016d1fbe2df82b10c091fb603587888fd712d403580c28fd300c4436423b80be08ea247c08f091d1e0604787808df300f437c4495807212523efc45510ed182e049860a8f8f025469d47c58cda34222c8c66d0b211636336858c88bb115422e446188aa118222fc45508bd19e633486788cf719a433d4139812604e209ec093027904ee049813a8177) (q (ReplayFast.packedGroup 6 0x41408e8da50a7e1acc52e8a5101ca0a0c169860d0411149e79485270a7e299a293c52702fa14fc51e45278d86127c39c8161107a130c29347398d86127c51e85030a4518b643c80710c5a28fc0ba86ad093e3cf2356cf29153d18b60dd85d11e5200f41a1833b063218b4315831506261ce44848abb0d5a2ada484c49f1212242e28181770a451ce601e834306760c64316862b062a0c4c5218a490d5b3a240b5827d0e361c5c3c3872f077e0f14082842702461ab43d38738921300f418a83130d3e24245218a491d1205ac13e8ee49213127c28181770a3e130c41e873782d62a32359c071007a0d0c19d8319068218bc1898e3f107a1c5c3978795020a0474091808501161cdc39c80470e7e1e9c3598d2308b6164448485a312151ace316862b062a0df419886ff073e1acc46b83d1122d3cf628186c30a4520f601e8319062620f471f4f3b885a0b7a79cc40b059d3cde3618f1a9b0f361c13c8f358e361d7c7954f338de63cc602a8a069e5f09ac0454f1f8b7e180a720c09106320c5c37b87231a59057e13e8f1e8257057c720849306320c540954df986320c5c01e8df91c7d08ae1158610887f069421f81e89e5300f418c83131c8a13247944d8d807a36347224f2d8d3e1782795c317062600ec1074f2982da20f641e87169e4f11542474f25895611540488319062e015423b803709721bec3d947518e5e1d42791c49d0f8d1db6026876c9e430c64189811f020936266c481049e3f0c541898167084a0efa6c5c319062600e46c54dc584f6371278ec49f0d8606cc78dc50302fa14920a1c175072206940a14f19853a02b2244c2b11a6d028624480a09e2f37040444f1583522172695c0491a553c4e1588d849e230a8469f4f0f828a122c0614f0d8556202a3abc4ad0ead21d602a88749e171014118810f0fd13c26686830e9e0f01546d04db9803a36e26e6c14f1b9938e60678e38841b01dc006820c9bbf0aac6ef4f058a0605dc4144f038aee3aba780c49b0aee118a235c49b08d53bfe02484648b1f12642c74e078942381a698cd3108bd3bce25780b6910713d44414d4980be034c71c461987ae3522309c619091a184a6a9cef31aa6373a77ec4a301613bee06d8d449df31b743b3840f07e51abe34386ae8cf3193c1bc86788c1f1e2c307818c9def0dd40c64ef588220b1a779c65106513bc61bd8eef8cc20cca1c7c2f7071d3bb61438c828833106436e4eeb88220e7272fce5f113d1c9e25887268ebb1d741074dbf9b7e1eb26dac03100aa36d403d421d86fa199410e83369dd3155c6bf444d881a1132773c38110f53b961e287858f0a1c62771c6c30bed362e6c581048efb1e543be4893834605cc44980ab0046120c06143e187c2113a3b8c0bb0ee20b7a770c2dd06e20b7a768c1851da13b7e0bd80b09dbb00ec6c34d4f8b36353a76dc6c10c953b66125827905c1088e195826904453b5e13b8eb29dab22b41588ed29d1712bc7454ed38ee20b72768c04b052e02c2767c36104e53b361bf83308e4f1c9c05c4ecb8582033c715470b8e1601e271cc2c11c71210600c88408e4f1c9c3f286049be3064c08e81ea902312ac02a84b91be201ea0d0c445102102a60bf8291015103be07781a102893b261be83309d8f05fc0544ec584c6037418745838b0615c43254e0b890a382a761c6ab0b7e1f6a760c2331d7f152c2c84ebd87c61b3a75dc5bf0b861efa75cc5c5093e213c24b4eb7844e08940fa832f0c953ad6251829d015d3ace21282e09ca7059c0514839806e11dc22e4825907220947294eb1807a1172757c4d31d0d3ab602a8e470406203a755c49f0922178c2924ea98502027a753c5790be53a96249809c9d4734341b38441060d368e0368da29d4312742324e9f8836052a703c17b1c0d3a7604083870265388e02a84ab00f21a2c711487d8956015443e84b89d37015469d4e9988ee32ea3f1c2ff0fc53a5e0ae87f09d2309941124e7f92c63a444aa4937864e24da15bc247056d1c7e02a84ab112a1c7c73f4e9580d612d423748b7896622da6d4c0191b513a4e25484b883130e140c4844c9d230be42274e8f805608a2746c3a312093a2e0cd88949d1305ac04e4e878932118a742c4a1030202ba741c4a1030a02c2740c90d12360e8448a4995851226523a4c0ed00721d2409e499b80d611c24c5c18307e5045e08b898b171e26561418c869317045c142828916f9045e08b89a313260e844cd4117822e26541d6898c822f0e9c1da898a8227045c089802c9cff11dc01b80789cfb00f404f4e7b895602e273cc4ab0e7b015439e80b88fe3346c68e84af0fe135fe01e8d7e9cef014401647498e921c640514e758cce0cda05ac0550169029605282a9008e038a739c4ab097139c637e84b89cdf12e40208e4296ff0a0413d827f16fd373e3288dce9cdb00f42f4845c8ce319cc33886109cd700d4734c05500f5399e03684709ccb1dcc38a8de68df3115437c4e6381da05646c2cd851a32182a438c871011139862df84a90e11397e02a88bd0e25397614085dc9cb7011406b80849cb31eb42d78d089caf138c23745218a4212142934e55882e0b221ccc6910731394e0428087047237026e5c0451b9539460c28291015d1f6e3ed80a29c9f05dc4484e4d809208ea450c8a102160eb428a4e4b8d56145245fc4f7117d) (ReplayFast.packedGroup 6 0xc6438986f300ba130c3c386ad093e0c54129869f078a053428f425380ce09d401e809f08aa023c18b83190e261bcc293834306760d04315862f0626174402e84c3093e147202ec03d013e1c5c3ca871b0ebe20e4230805d0ed21f2412982090ac90f0635686c300ce127c13a8315077e28fc27e8748877f140c0be852282bf294c546803d0875019e2938067146d05460bb81a31122008c06141398a0e357a033c1390aae05440338a8a82a3361c2bc8a6e82732a5c033813902a2057c545849f062a00f41df8a8d04fa027c38d87150f0e1eb41e085f90b8a1724554839b1d2623bc23b80d1140d0f0613e831506261a7c1e283c102ba109c52643bf82a2140c0af8177093e12fc04b85230bc612d424b415f8272019c01e815f156232ec21d8a6282bf019c39c8315062600f441e827d013e1c6c3c3815f02d60efc2138a68907b29743c2c54919851ce629f8a5a82a304e403381511e5200f455d827d013e1c6c3c38315062605ac1df842715b504e609c86ad093e1b0c0c185f90ccb124429141519e522ada09cc6ad0cca294c51f8151027207146c546658d86127c78d84c3107a0584529460d890a12442fc44bf957e17cc34f8067062a0c4c01e84bf013e1c6c3c38a8b151a369455644bf951609f4546443b84fa057c3c2809e80cf019c77843f18cc221ea09cc319062a00f40a88ea50271019e311806687bf0cac11243c3890612342fc43118cca0cca12ec78d183106ae2668524825719d408d836681e30fc40a083f680cf019c1e182d306760d04315862f062a1744078806707860c6418a8317007a11540478a8d1a46027c47787130de6014c095830b1a72102451c412b857a1e3c53785f30aae1ce2078c1f90af209942f98309057a1e3c47788e51226381440c406787860f7c25f806703263cd4095406787860f7c25f831101e20c2418580c104ba10ec222806713ee3a8a078c3c307be12fc1888a3508b2026c15c82bd14a627e4222830f07be025c68680670186120c24685f70bea1afc35c85690c9607dc0788e7682570c443068309061610ec22289f714ce343409581ab1479183618882bd14a611140d381a3061e34344fa812b13f50f7e2bc8dfb04ca17cc1ef8224897f0f0c04b8a350622116404d808f1e32127c3618ee30be6123424885c90b8e155c2ba883f00a634e406182b9032607dc79989f90a4a192c25f8e76878703545298df901aa3b942bc82651c1617cc1128f19093e24842468f310786210406443c38d3e0c54189803d057a1e3c306809d0e361e1c5468aad08520f0a306c14d0c1a059c0a38a489e63035405e830706f61132772cdf9151a059c7728a6e9bf303545298f311e7a115404781611bf2014c25a80c89e7b064c78c8f35893e1b0c77184910a463cce18c8315007a05340be809d0e26346c09c8a3e9c2f17142cb8e169e63035451a82c114a62aa401e8f190d8617cc2ab8a970952281c790c4770df93c6654b85450a922b6a77cc7a30f5521fe256887e9c8311041874a39862a0c4c241848d0bee24843c78e41138928d631185271df21ab451a85271df23c6451c816b1dc93be63118f190d5a034c24f831504de3be418485c9057a0e5c48a4f198c461ab4361849f0a4e023c2fb85f30922155c41f80531e3228da51ac90914693c66361849f0bee172424689f901a634e4061841706220c54137830f08821ee40d5839d12293be62fb80d3062a0c4c137892106120c3c15e8e410f1e240a778c527146d3b9601e809d0e361e1c18a831305061ce41e285570d3e17ca698c0431a613b0e1448ec2914712bc451474380821d0a768c7f71df1201625588049c77128471d45fb80ca17ea24ac4fd09291d260ab874892130a3c4844d5380663c821b7c36f1aa53a260208e889ca700c47294d5985023562432c28910c937ee3118dfa9c2f0b0470b4e35882e38d2490c28f124134a622a8d288deb0c5c37a41f1862e07c2452c04111493a862518f189127033444940a981b602a2728c4a11ca138b61b78e2c858b12dc162486990d2117a73ac4a11da139061ef8ef09c4f01347504a5186fe39d2359c6611c4d164e2e585928c5b12342fb4527807a11540488319062e149c528862d0a4e1acc04886231c82155c356849f0d8617dc2488f31107d390631186b3157f3ca42f986c3153d149e359803d0a4e1ab455f8275013e1c6c38987771a3a374c55484b115160ac405d8193155a0b7c20f842d14a6060c1664abf8a4e18b631686b30d5a1b0c24f803d08aa2afc2fc8aa9091a16f424884b11c82014c238858b15160ac430187e10e2a38fc0a685229c833904545462d8aae15e45378d871515149e3598623052609bc7728a530c5a149a41fc03d08aa0c6418b86f31bf21e440a6883f08c1361e01e8d868dfb1bf425c4ee3893e3b8a772c0dd088a0c3a316c319062a05443164da5884e0f02444c5031111348e1418a6e8dfb1bf422f4a5184ea2942359c6b3152e3c945034a51813e3ccc38946b38d66149a484c49f04de188c02389210af2089c24680250bf616ea39cc03d05063cd404f46b38d66057454646b39c7e1fc4389462d832a38fc24981388c1b05440ae8a5c8a4f2a5c31685270c1a05840b58a5c8c1b02cc7948a970c5a149c03280710ba200f404d834306320d0418b83131c7e1c6c38b875f0e5e)))) (q (q (ReplayFast.packedGroup 6 0x11545b5809314c51e360d18177110e0322320c4b508e118fe2cd84f10d020d9a319c5c11d750db60d18e4e86772bb41b6873f067618fc319878c8c7f14dc515463388b218cc31f8641145a286c26d8589099215844f2478d867608ec096873f01a21e341548b7f011626a41388d830c491e3611d812d01a2022c138825f1b061e340f5843d0c4a1b744ba853113d50db611d812d0e7e034419d89fb05522dfc3d4808b1352250c1b6827104be16c42d684ef1356269c33a864f0cf615843fe8a190e061e3471b897093f708ec09680d1030607940f68443034e06a409680d10116258c29e8a2e92c7097c42e812b127b19bc27747a98116263c13883308e7f14f45d8433b8476020e068805f025a020a11dc93d04761cfc19d87a8905b054c08f832710590cee19d8cae8bbf117c6a185de86770cec62b4939884e31c23a7c69f0a410cee5968cd1181600dc3a78cbb084a0cec08f89fb02c6065c609817b12721c342d7845d0986381a49cc11f1b2e014c25a846f12c624e4270838502650cee19d8a369473150467e433b99a2012c65d842504fe047c0b18197067605ec73f8dd086771fb419d8c3a8e9f302c6418e751471065e0cb874f1b99302e01b8d330ac209ec125879b1a621c446f1440f881e1b723d4cb8b0e7f08ec49e873f094e35d46ee87a918fa12e23d4cd751bba1fb4593853f18ce16fc3d48df918c51ea602584b908aa1eb43d586770b5e0c8441c8c0b098612840bd850301621ea42924df99cb212e263ec7ad0b5e34cc63e439b8d320e6a6eeccb31aeb35d46b8853f16e6311a6bacd751b4b129c25c4d758a7e1eb46ba85af1b1535d629f8d710fda1eb433b8e7518ba314c2df8d749b17342462c4d7584fe17743538c5e9ae314fc62d44bb8efe12ec31847a984ea1ea2687c1f50aa928160298788933709fc35586f38b7e177207cc0f90de51cfe3f68b8f127a1cfc1558b91104b12a42df8e930f621f9430187c58b161f0e25a899a847f12d4533823f08e11cfe11d80e91c5515963e18564863f343c3e2873f0f8508ee4908a05195e281449e823b1aea20946b88cd30b7e0c7c6414d878b7e334a412c4b7104935d65028b8a9007011c401423b940a2e8c56680cb008a08ea55ec093157935c613588369acf0ed41b74a5d8ac2297218fc0430ac209ec434422986360c7c1144d5f842e0df41f383309a4718944924825808a017c04b87f910490966133825906cd31ee31285ba98d318942da4c19822a0d9a502c05f012e281406580450ff208ea502ca05171d2dce69980430ac209ec3ca8e2510d129762df8868940b374c52e893d140a34cc5be4a5d896a292452e4b6f823606ca559c2df0326229a531cb9116c613f4730493d927a248625a8920942f371466948bb829e22ea502ca050a7e2dca502c7990ef214fc5bc8dc516dd24f622c809714c60d641a583570c7619245028acd144a2acc5328a17141a01ac3fc804b14f6162413981330496158408f893c942f025c02f80450ff1281623b8a170a7e281250bc05f012e1fe4022853f142d2d862df8e0e841b1a2c1064b1d89423b7a545cc9f18262a2c6244b1788aa377256dce610f5508b612d822c957705ec2818524951716fc56d4a6394c62a2c5588abb19a12b6e04984fd16c2373255dccaf157e1fb425a806b08e2166c55d8c57067712b42df8455183e024c27e87010e9a0cea55dcc5715b603241648411157628da56dc58b035a12b42df8adb190637143ea87a30c021b4c66a4adb946e39d466a86250dba113c21686d313b92afe3f68cd2957705ec55bc503028d2ac625a806b08e2166c3f680e914cd2a2e5318a8a8643024c1904a8b896a20945c54a6394c62a2a546c56104f6176a545c47714df14fc5894a678fd639547154a63896a29764128a5294b705f42904a538a7e2dc2224c40d0891209602f80cb008a2092444c4a11111147e526851f0d82217a526c5230a42135442f4a49812e017c02387f88443373461e40c7857a031c206830a842b088410a4a3f844a1c1c1874a3d803a359a51ccc57146f14ec6674a3580a635c44204a078506320a4fdc53b193527e60b388b893ef11141fb4485890a12442fb406980d21ee24fac0d500d61fac0d387b8924319cc33a806b08e9244e0d1814691cb127c2f98eab0bf122e60b6816b18d120fe0d1850302ee22440a38023107a22e23e4c7c9191120f606a82bd035203023e4c28319811da632387ce8e730a4c39bc6c30be502860508d088db700f4356c6db097118be58e8543162d18b624f86c30c57199421d45278a7a31ea25fc67308e910ee1498ee287bf127c6ba43c5893e17c4248851c8783296452a8dc08687120c31643418a7a317a19dcdcd183d0c8627e87088633047c6cb800b02090c5e3118ea6862709841ef425386360c741fa415f86420c740a4413d8f1e052202ec3c100ba019c13a803d013e1c6c3c3813d151a1a7c18a831302d60f1209ec06704ea00f404f83190e26346c356849f062a057c39b890b147e13f409e405d807a019c13a809f0e361e1c1e0831506262a34129869f078a057454b86ad00ba140c51f425387822a2c5468a9700ce0a3c13a803d013e1c6c3af86ad093e29bc02e8f2b0922155c31185f080bb019c13a803d013e1c6c2e88313062e18bc315834106760d0c2938455011e) (q (ReplayFast.packedGroup 6 0x37ae4b18bf29bc7258c603447b88f61b6a0dcc4170371318e6418287163e2b0601e8c631581377614487e916512b062558289050e09d401e8c5105560c241828621088a39cc79287ad0f621eac3d785af0fca3474345845f1c8e175455c8ac09baf099414487e917c129f65908a5d168529e601e88170fbe29e453e8079193d361e3ef8ca098d305ac0514859902e21646cc4ad9902e1c6c3bc8d870bb92b565a28ad515b2340c03c88168fd3111463440798962015438987171a3a1a2c05b80b90fd201e26dfc03d1bd50c3601e881700aa1c4c38b8d1d0d1601e403d811d04860c326ddc0a119f5360e3ef8b1e9aeb192c26684df09d535c609c814a9a6b130c698ce430971348601e8c7d89561ab2634c28b061d05c60b88ec298cf0a1c5ea4c6584ea00f462882ab060e318e1218810917b064c45e4c5180aa388231fce93095218fa61cc5bb0b7215442c4430d83d60c340c982ab01692c9e0c981e68fd3043c20282b30fd12b4e28e82a589aa0a9255fc06b08dd2ae6335866d0c012a960ab809c94e316fc6f64a4b88be286e2548e7092c712a435648218fbe2c8236cc157142a1b6211dc24306460892041c821195e08ec01e8a1b1d521c6c3f287790e260a04041806b1042115453885bf1b8a370c2ab8963055619042c584ad0c05258e490806b100e064c0d481a7034619042cd8963142a17f45258367045a1a0463d4a83942a307a538c821157d29260bb8ab6942f132427a8e4a810708ec0418aa4942710241e6878e92c7225c609491382ee140c48947db8d020e222e1c16d0d4a1f6a2b2c18314262a9a110c3e303cd03e607c807883e307c42b24083904208ec02f822101a204b425a846f0fd6020c04584e1032606a40d18a1705021fb44b185c315a6292c2b085bf02ae1e0250bcc3913ca225a4b1c271025a258a110c8210442315a42ecdc30fba1c747544221904208ec01e87ed14363aa438d822110b9229e4308806844312d402f823b1042286c50b8131007a3aa438d87e50ef20a0423887ed0b16292453885bf095a370c3018221114d29c601e8ea90e26346c38d87770502166c4908dcd1876218440382ab1e76340a50bc03d1d521c6c02f87ed100621766418779142d088611d816100be08ec01e8ea90a821c5c39787131a36208404b8221035a155c023826b045209ac023811d0aae31a46dd86731b8207cc01645c394f629fc42e44fb8b8613ec3844a1b99a2208650d8477150620845934a458b7e023c04f871b0e261f945384821950608ec02f84b5124211bc2708c510106034409688210116064c0d481a3148a2ae442e4c5184762a0c3f6845518ca314438d87e50e26129c25a805f08e2162c047853f18c6319a628c79318a1319629f8c64950708ec50d8477007a023c63e8a8300d612d4238858b1a423aa438d87130fca1fb42538d350a7a1e8425a806b08e2162c23784dd08aa34c269ac2ab191a2cca698c8070326068c69885291cc22d32698c53508fe13f43008b0e9a432a0c65ac47716612a0e01e805f01060344096808b048612d4490846f0fd638ac27081a9055634dc5418281196734d47544a839506217263ec23b143611dc01e809b1ae23aa438d87e518fa03a403584b508e238ac3f6858b0556323458dc53f163532362548f1e98fb12d402f84710b1608ec01e8d711d521c6c3f28713011e115429f87ed094e3174631c5bf14e339842948600943729c43f68a1b095232d250dc23b14e2286c65987ed170e1f7c01e84b90f5a1ec42d787e51d62117c2618c630a7a3232631c557124212d40358275196a19042c5859b08de3c7c27082ab100e38ac0d481d909e21a042d4836706360892558c4a90db529c611d8a71007a302a553c1830a412a9604d8ab094e308ec53889e5170d29c6538823b0fda2cc401e8b8718fa02746d287ad0b5e3ac401e845f0caa1ec43f2806b03f233745528aa718c612a432082d50b16180c263863298fb1fb438a87ad1d263372631ccdd18c63a4a5c3c03d170d318e3d687af0b5e1a2c75880ff00f92e1e5c3809e94e308ec02f8a1b01a204b46318c7d096a248423787eb0106022c27081930352068c522c85d14e20a1c44b8a4498fb32cc631ca1b025a034402f823b007a318c1408ea90e361c543bb87ad0972129469c82ab1bae0b72631c23b1436034404d808313ca0a8c4794a1b943614fc6284a1b847600f450d8c0b9d522e1e38a8a638f5a369250dc23b1b4a1eb438a8a1a945b12a46df84b89457155c37c4a1b8f26316a50cc0471a41279613c8c868eaf15843a1c4f70e850cee04984fd0ead08ee3f6823b13560cea4b8c04b12e1224e4f28892942b12b41904a138e0e079a4fdc6810b710cee5c5823b06761fb44d549e58032007406681a302e63c3a4d5c0cd047f01ac11f8e2a92e30a5c763433b847625c419d49a780be034425a84710fd6166c0d481a712eb2174092808a92e311dc3f68aed096a01ac238859b01a2299a4a1c0d1025a022c6e9825f14cd18fe77c886e86772e1c253833b09721eb42d78d0917190cee19d823b171e01ac31f47a9906608aa31fc4a709721ec43f287ed0c7e0aac5c885bf0f1b180c2c586408c7f12e43d685af1072130c3d584550f1a1ea42df83211426285425a8e2b100e11c40ec81a9034e18fa3d4c7ad0b5e20e4261878d0f56) (ReplayFast.packedGroup 6 0x376c310878900a619241218b2d0422040403b4649916e19d425987890b2e36542dc86810cfe162432485cb104308ac6d14815844639f2407c0791905143e31085570ac229fc53d8597096622dc6ca8e670b66137c686867f0f51107603c8cd3083a01e440a441d8b7e088c6f785bf00f2143c11184550aae203c02a88170e361de466a86f30d4e1a9465d8ccf05161072407c079044600f4410880f1975208603c8c010a1e09942df8223007a1154222828b147a089429c86d30db22fec5de81830a06052476883d3134a1bbc4dd480f8b7e37e460045d58a7a2d3203cc07908ee203a287c50f0baa334a40ac87916591756111850f0b7e320c2b08dbf0bb5143e03c84770a1e21e4599450f844600f4287887900f211dc58f450f8ac229c2111c289050e09d403c850f04463a6440a42239042111431085d504ca3b141838a0b1412088a2eac5d51043111423b8621190609941838a9d1532088e15f8789111e088a287c2890a1e32ec287807908ee0a2440ac8791651143e2878879165a203e43c870b8a7a2cd2360c06508e5143e287827500f2115423b8be519aa334c02a85bf083a18fe29c8cce883b2a646698a9d19aa099422281831da2228c3698c1f0e4e140c07782ab0c7e1b041c881a508391b061118d4f024e0d9c19587da8c7f140c0c180ef005607d40f981430aca0d9c19589f6844700641118da28a1f0a1c28785d590f22c7a287c50f00f1159635d86c110be192c26684df110e1304011846e8a1f0a1c23b8c82861b130c34f8aa682e3015438540b5850e0a245eb40798fbe01e405a8bd4826f2b6c74940b582e204dc1328079016a09d45318d2917ce060c01e87150b5e027422f845d02ae155c2618bb7147a089455385030fd105c603c863f016904de5f28079816a04dc3ef80dd007a01e46c1817109560c34255828914ea29cc73987ab0f5e34743458e4680f302d409b807910fa12ac132828904ea037401e808f08aa39cc3d687150b5e027422f845d029a155c2ea84c3147a08943ac84f30a1e2ca40ab8b2f101e2c2203cc265026e02d4144827501ba0b4c65d8445165a15941838621095e34a41448cbb04ea1f7c01e808f08aa334c54b8a9b199e16fc03c82ff030602742d7875902ae117c22e84f3183e155c2618a3d044a203e55387e987a605222b2cb2d08f70aac257803d15110c362228c650c4239cc79287ad0f621eac3d785af0fca3474345845f1c8e175455c8a8485ff1c343908e4682e31f7c64140b5826e1f7c01e86f90aae02d40b88bd917be258c5ee86ad0c42365440a86ef05fe27520b8c0b5026e39b426186f90aae037401e8265061a05c46f186211bd905c64b182650d5a20542a186ef0d3e1a9c0b8844505162a9c4cf8621180505c60b88bf2861b2f9405ac137007a027c38b868b0df2155c3ef80dd05a602d463e8b2100aa203c53c824302e318846ca40b5826e00f437c855701ba09940b8828b044a0c3423d8c7d0fbe0b4c01e8ad50c4202d2186c2650df2155c14582251cda130c01e809f0fbe0b4c63e830d016a188456c869f0d4a2a9c6dd8ac9158a01e205ac03d10b20474222809f0e26347473684c30df2155c18382ab016a202c0c984b10aca36546dd4171807a04dc06e87df013e05c438b868b0e263474169830d00aa216440787e914562b542558963101602dc5548ae51e151fa601e813701ba1f7c0b8830d18fa32ec3538a2b15b10c3601e830c88f731f45a2430d98fa2cb20b8c2d30c4231f456a8dd7197504de0b8828708f604dc43c8c62826f05c423d88790fd204dc1868ac116690c366948cfc826f11ec0b888790fd20c34310826504ea00f404784551042111418282ab150e12ac5608e7311521eb40c987150b5e027422f845d029a155c2ea8a3d0eb213cc09b850f028a2c32543c2ab007a2a1c2588b2d15131cf440587210e2a16bc04e80ff08b92a1e6948cfa90430a2465d8ac10a862cea3f4c30d0c42099413a803d0fd211140c181a1060a07a415581931152208253ec31b063a0fba454c4ab1ce637cc05d48218556047466984b10e7a2cb23f4c28919762b04594430d84ca0a243f48cbb158237720b8c17108f60c34169803d10f2361c04f84ab0e261c5c3ef8d1d0d162c945448a8700aa216403d880b1e1602da186c17108f60b4c01e8c7d061a29e443c8a7c861b11ec0b888790c4200f463e88a9197611141868820915300f463e85d101360e7c353816b1bf6028c20f871711521e541218d331b6a2c826fdc03d02d6028c38d87170f0e1e541e3845d1a66040442c8b209bd71a9c499417184ca07e423d82d3007a37ec3108c7d10f22b546f58171088a0a2c18282ab007a31f46dd85bf1c0a015456c88f10dc61c9a702c0a1167d37ae43c803d18fa18846f58cbb0342047442c8b2c9baf1a9c6eb4171807a31f465d86a715b22cfc0b88b429bf728ac43c81f908f60b4c01e8dfb18fa2b526fdca2b10f209943f4847b007a31f465d8deb8d4e00f463e8dd795b22cb2515c2651456365209ec01d027921a62df8df88c7f0a245f0447b8c7e319c5f2863f007a2494310847b10d215844b18bdc8c7f37ac6eb862117ca0a2413a826517da2f84222830505562fac369863e9bd724943108be5007a378c23d8df91bd60a2c4794df98d4e20226f6c03d160a378c71785571b29))) (q (ReplayFast.packedGroup 6 0x1b0c24f85f887af00f422f879b0e221e4468e82751afe053462b8623007a12ac316862f078339a46ef880a871f32745a082031b690dc63118c8e8627015c5f442639a3a202a0f9cb2315020bfa0dec6230e6d052636188e480af015c0de8d2700ae374c0a481f304aa32ec144803d01461c6c3bc8cd3051207d63208cd483e7015c6e981f5007a31f40f981f5007a1b420f9c1f303eb052403c828917c21e2c62941f380f200f44b18c7d17a106f601e81f3037a07d41318d3283eb015c0a481f306e207d46a4831286e306f402b81f51a9207cc01e87df12c6152465541f583ea374c02b41f58fbe05240f981f5062700f404f871b0ef2327c15dccbb0c82328212ac16b197507d60f98057007a07d43ef89630a92374c655422785760e3a0fac1f503e721940a4c057044e349c12a81f3007a052422f82638f361c740b080a282931584189826304aa015c137822700be034c6a481f300f200f422a8a7b14fe02840b08c9b01461c5c3ca845d0986022c0438131025200743dc84a50906122c545817d02920f5c78d43138ac201e402b81f3044e0954131826f00be034c6a4845514f629fc05081611936022c4aa8131025205f43dc84a51515098e12a8057044e07cc01e87df12c615246938d491955095602b82271a4e015c1138d4903e601e401e87df189a258c6244227844e0a2c02b826303f207cc1cf8071007a0b4c1e0809f0df21c5c2ab872f108208941918161100625e44aa811d07ba0fac1e88105133a26b44cb80ed06e21a1c1fd831304a90f061e081f300f200f463e8c56878301e4113828b179607cc03c803d12c62f4431089a8860b19cc33785b8844f1f7c64187df044e1524645422783e607d603c803d0fbe2f1463e8c4883e707d402b8d2703e507d6143805703e635246448079188e28b464141f3860a0f0402b8263008e09d401e880f0f162a7454c81611a521e4c6bf8ccf0e2e155c3978841044e089451e880303e607d4191832f023a3c5c42f810501da307c0be83910291203e02b826304ea2f940b087931afe1c542ab87ad10823a4c30bc78917d50f06182805704ea01e401e861718ae34a43b28c59029a055c60483c10f1b1e543d78e728783140c131804708be155c4208227147a031440181f30292104c1e0438f857e0d9a182c30500ae0e3c1438c830f1705843b2438f850e2f643c987150f5a3a4c1c74765807a1d8e04e83ff8e2a1eb4739438f9ba62f72192c0f30c950c4e1c78760860b01e41438c46847734346d84167807a058408f87931afe1c5c2ab868b0e5e01f411d8318818b0a2c0be8a3d1121015e1828b2d018a0c4c1ff8167060a1be42ab832519761fb401e809f0e2e1cbc34587130df215642ae87df05a6115402b432584ca00f4192405799a62a5c54d85bf00ad0f1e66985bf15050c9614583c682cf1f7c1828c8280af059c04784ad0e1213ec27c87bb0ec6047c69d831900fa015c192824c87ff0c141ff82651dd90ffe182827506263bb401e83c70aae0cea1e3c2250646058408f8d3b0f26002c6c44313878e0c1618280c506261fb45168b3286270c1403c8b12860b14fc0628305007a258c03c8764860b14fc062806b12420c14132828904ea01e41ff8d4f100e0c4c3b2c7ed18b90c4e1328079007a3a4c3d687150b5e227c22f855718a6089418d831310c2055c60443ff80d601e415582c118ba16fc2548e930f621f943c64305818a1fb40de8a2d0fbe32220dec7df00f2311a062c3ff018a026c03c80e1007a06f43b28c7d0fbe00f413a8b1f04ca0c1473987ad0b5e117c2ab85d7044a1c1c493476595f606f601e842f18fa10bc25587df00f200f47398f250f561ebc0de8d1d0d16295c72341bd89561eb43d587af0e2a3474345889f112a06f46cc46d18a92378a23dc53f178910be29e8bec87ff2cb45f28e9b078f01e462b424f88520f1a062c0c5165a031423d8be4818b0aac04d807901c200f406287df07fe10bc13288e718fa0aac1698289049e2492217cb11033222a21ffc53d1609093e1778e731c4222a448c87ad00b60ffc1b88715049e02743b281bf0f1610ba062c09b00f2038406288f305ce2492062c925018a099413a82ab18a201e431082ef12321b4440787ad1d261524603480f807a1c542d7889f08be06fc0e4855711ba2324112837f0f9f045409946d198a2185e03c8bc6867705846bf40c585560312162c6d10dd2212a062cc5118cd01e643c807906762cd423b8cd480f301e440784b70c42031406a82c1058a0cec30b85cd0f9e184c3398d5d170e2b5a407c81506763382062c0d5058a0314160827505120c2c222844715262a3c12e46418d4e1bca19dc0790676203c19d882110f201e423b87ed16650cee03c84550a7a16fc06a87eb1c5601ac32081a30556162c19d487d85160c4a410c079102a14f4407481580f2035422a85bf096a1fac715806b08e2068c155858b102a0cee19d8c1e902b32343f287b11d25203e4078cd28ed30a1c644461781aa0b0416286710ed2185a407ca9d153235723b4c7691ab91bfe2df8d768c9315842ed43ef87e61bfc1f7441d895e1c22111c6a50de501e61118265083a188403c8a9d1532143e2cb8789096622dc6ca85b909be15f434088331041088e22c803d0ba2088c20e807910f2143c40788150e361d7c38b868b0f2a) (q (ReplayFast.packedGroup 6 0x45c69582618a7e3152107c327041d07c61498e40826305ac193875d0145045e08b826f106d045e13781168253286c699411781a6022c0988129022e07c415c82bd049d095e0218a5c849f288c50f8366846b3b34045422f82ae30ba088c6390221019e01e87150b5e027422f845d029a019a103c3111dde17ca0fec1f7116907ee36183be83e3034c71541698d763b6a08bc11701a609bc04588791a4e116402f81310252248425a87eb1c562afc23887b9082e139c2728d2f036605a43118f1d0b76155c6c68aa082d318ec18d8c3905ce0bbc0788a7d02fa1b1209ac2050269045e069805f04de022c693809b08b205a449084b50fd638ac55f84710572045420b82a704de04c427381f11b820cc4697863b18720bbc363811683e30c741cb863d1b81072e43281ca822f045c0c8c687197505a6069826f011621e404b8623096a1fac7158abf082e045415c813109ce13940d985bb02d2127c28184970bca14720b4c09b0322235445c89f902d2215a0e5c995197d070626684c0837b089451e87e88243098412b836681f706941c88a488143117c22e80678aae130c472401780ce048400b8d29014228e463540a181420ffc3c940a19a52316200bc12100ce005c0e0890904de188c01e80fb013e1c5c3ca845f0aae1ce46908cbb18ae16ec6d58c83064e028448382f919aa10a44e340fb921203ec0de8a07197506f613a81bd0aae35fc0b08c5681f72424137862303960c1407d85571afe05340b0816b14be352a07dc275093e30343e48a2d18a60a0c62340a192f208144c740678142005c0e080670aae03ec09082d11afd048643c801681f700f4033855708be1e6c38e8207013d019e4848623007a1ce4033887905a2028c38d87170f0e1e5422e84c30c461ce41688067078a03ec34f812102cf14fc2a4412197b230045e58327049d03ee65d8785179102866948be680cf2f841418bd4802f019c59680fb007a005c04f87170f2a117c736805708aa0b4c05040fb97ca019e00b8d21002e019c00b81c101f62ac45f581c10b8a00f404f87170f2a117c2ab86230da101ce104800b00e6041207dc49f007a027c38b879505fe117a050c655013e1c5c3458713011e07f2033c0a10469005e0e0816700ae0b4c00b8067197605ac07d8b2c80cf005c0e0816704ea188c04d8067045e1ce4070855706760f5a033cd29199d005e0e08167002e34a40338b2f1a52015c16980fb02d632f207dc03d08aa0482033c275038200f424f806701f602746bf87150aae1eb46068e93166503ee0b58b2880cf015c01e845505a604840e084ab00ba00f40b580670aae117c54881fa80cf070424f82750c4617cc60686bd00ce09941128707040621ea033c275093e303401e862f14961f2200bcd290382059c311809b0396005c0708b2f04ea0c4c00b8623039634a40338c58802f188c0e58d29088a2cbc69482750c4600f422a808f00aa07c40a684a508be117407f80fb1b3239e438682ab002e0c1c0ff826519090c4e31182650af228fc18b416782ce2f92103c275040d0b460b0816b1791059e0b38d2917ce2bec24f827505a2227c6bf82ff8e2a155c3d68c0d07810b460b58be082cf34a413a816715fe081e11782fe82cf34a413a803d05a20bfc5e681610f26059c6bf871717b61a2c397820706310bfe31187390aae35fc0b08bc685a334a413a822f17cd08d629e8c04845f1114311849f0d861ce40c183171c3e15d44fb821d066e080e18381f3869e0b420e5c73903e6072a0f8c4ab1b6a227c1218713060e347478641c180ae334418981c1007a1d8c02b816118b5070643c805703e2080c0e08b18840707c4101805700aa34ec62d420380ae2f3c29f8bfc83e307c41018057007a115404782d3013e39b438987170d161e5422f86551a422d040fec85900aa39a41bb80f903fa08ba101c1f100ae2e1c5fe41f18626015c101823503e234a467c41f180ae00f422a82d30242015c0f884451a5205ac67642359a522d1a0f8c14d095600f422a808f00aa129422f845d0caa03fc07d8d990e7a1c3400b854d03fe08d40f84203871e080a090cd7f0242123a101c057007a115416982ff1afe123c5988121813a1c5c34587130caa023c02a8db51b3203e4101812085ff015c0b58cbe83f7015401e8455011e1e6c2d7871105fe366473481fb01ee1bea1c7c057007a115404782d30df235fc247809d0caa1c4c38b868b0eca2d041c780551b6a366407c81f90243048411746f980ae334437c8057166212ac0c1844504ea015c01e8455011e0154252845f08ba03fc07d8d990e7a1c341558017060e07fc1328c86894b01543c8879b1a3a1c4425246f980ae00f431086f91afe027438987170e2a347434587ad1ce62b3c5658b4119fe12c475646f980ae334402b803d1ce61eb43d785af0d16117407f8d9916610b461a682d08da33654171889a8d7f14dc29e8b488d0f14f4661462d852617cc35f8d7a8a9314f45e9422f845e153470643c19d262faa0f9c14d1dd1072e311862c83832d040b8c5491695019e13a80670c4612ac01e85450782117c0b88557013a36d40de8715040607ca0b8c1c1039605c21e0c7910f36347438883c08c5f155c13a8067095600f424f8c0d0f923a4c40887ab0f5e080c68e868b14ea391a252cd99095602dc08e8b2687bb) (ReplayFast.packedGroup 6 0x167e2cf87c292a7033c69f484d909a25f23c2c2b109621e12299c477102107de0a6838e817712a43ea87a31a3a0ac43f78d2d017614cc0fb45678a961f343d28566929f16fc555494d82fe22ba492c57515312136377884c923f092c2558784922f11dc5c3490f921e0e8448b474f8e3617a43bc84c30e9e17823b0c78900321732358c477006e015425584b91c42388c40887ab04620ddc68e86b1016e1d84202810f0f95246623b8e228bd300f42f484608ef7055c3bd45898c461622484cd1d0e551fe65d48b9d0ac22e0a3efcd5b04f62df2205ccb104f63212072c0e90a9a039202fc40d0816017a36dc7df175209ec5c1452f8ff2356a1b1c0451df908de11b852e80d30d8c03440c188ee1b6a02fc05f018108be5d6853d174106d60b78cba827f06d409f816d045d04fe0da813e920f34342dd478b8af216ea2ffc289199114be2ff831e8a5b14b4298852f12d114b64a7852d12a50bfe11c80bd0f1502061c38e9d01023b3a065c0cb05fd124e27e8492918304b40328e5a8d2708ac2014627842e189a167c6930dad084611c82ce8417121c7014077806a01da002c211000a082a1adc35b069a09ca40cc40d08951e1e6bc8d191d15088e2b082228e1b165408c46c1811e13d42578e3c8b9b121c2e645058a0e141444046b5840a1c32358c23105aa2062313c37d1ddd10e611c8786886b1ac431386b4867b10e419e84348b47019402488c1010e13942d186c0920b15bc1ef48e79a8a364c0c080e68ec70194044437389461d8a0e1c373038504f6368813c9113026444446f992421be23f7c4b10fdd03ce28280f285ff0bfc7264317851e0c5a46ec1151c6923661e08a64919315d456642b78cd20ada461c0991b6d08a61148eb691731c8438a8edc916b03b40ad8d848347068c06a87ea91530374695487b8aae090c6ca486581ae04b47974569806a092c03d42bb8ad20aea430c24b1cd517362e68db290b300dc3458795130a39a242bc7890032151a427c22b058d212e308822b109d211e2168cc2906f16fc72e4821891a17c23ebc41f0fad089e3c48597113601b417589fb044d205614385bf0b85203e2588dd48e4b211c39247f9850227923f4c5bf11451f8e27a84af01222c5a3efc2790502328a3e4c40b082e07aa3c5c417059d1e1e20b812a87df0d3421e841107dd1e1676980b88f0310243f14765888607b2249c0391a7a124c552476382f60a5402680b081f305bc50b4033806603e23aec55108e11d4e04180e28e7b0a7474147379bea38ca388c03101451c363768d668387070c714413f972e056c5b241198b8e155207ac119027e03d237dcd39082e030a37cc4b513e91b4606d8e50887f012c70a413d82f6140c250881b01b6148c21f813c8d8f015477946c58986042a09dc74502751a760bf8d928c7712ac405462f851e09942bc82248c5b1b0c55345e58b2e16e22d0c17f1d6915f623b8e931be622b22bac53d155d057e0bb815e8a9b034c0414547893615dc2334073801a01ca252c5771e02138c2dd42ff812e0bfa247c49b0aee17c2220c47716e50fae4a680a711b10d664828911075a247a1aac7131a3a3682107c03f041d062e148818a849f0d541a5835906ae093a1e3c477002d0f0629f8a5485ff017c17f433b853a3bf20afc50302bd094e0c286c3053a094a149c29304ca15e418b83eb04490c4e24f8d7b0d7a17ca15dc57507bd088e1438e1903fb345c6e141f78012003c730405788ee015a099c7eb05e2201a028c53f00a103ae0b4851c80a3014406980eb15de04cc59f8547168904ce069816110c60cec59040eb878212b403584b500a211c42c58abf0f261c643a9871b0fca058408f85bf0c02180c15588070326046c0e886e900d612d42388595157e2484069809709be045c24c8eaf09a615ec2d080ea822f14ec67e40eb89e204cc1a5885f0c960316347851c80a314fc06980c50b7e01445778b3d164205840fb40519716034c0628051006203ac0b0809d0e361de408b8c9719de0a1c1118cf2822f00c40b0809d0e26115404785bf022e07de2b082870f01045e4418c9a81d703ac08b410789861482075c06b096a11c42ca8097157e137c27087930e2e1cbc2cd81fd124201ac25a84710b2a025c3fc8abf09be05a40b0811f0b3600c40be81f7005a14840758106822f00c404b806b096a32ec12a809d0e2e1cbc15d8c97023e045c075802d047a11c215dccbb051200c412a809d0e361de438b872f057600c408f82890ac2045c0088130818b0c4c06283c083eb0cac2208388818b07d42fe8cc5146e00c422a87930e261c5c3ca83c700d612d4238859b12420994281817d02be03142ab84610986248403584b508e2166c132817d0a06057c062857d0b2a0a2c0798ed102d2192c78d8393090e1a720fac0d3165a32ec0fa8289171503ce26f80f283eb32ec5c58e530e3607d465d43ff8b920e720fac77903e907062618e2681e703cc0e040c590fa218406243d790be384a0fdc49f03f50f164618f00878315045d3438f8b7e1e0219dc03b050e028c38d87791b86155c757431d893615dc3118f01099e18b218cc4a1012e3744281817b1b710c4e0698b2c8623198419c42f380920bca17fc0490ff10b4664082871711045e01f8163064e0412069c87901a6017c69582d1022e3312168c05f01a6))))) (q (q (q (ReplayFast.packedGroup 6 0xdd4169842103c62704494861913a20c541d28967014e0aa40fc80bd031a048a05ec347021e09444bb8071017a075406f4135822a26044eb8949039e27b404089cb02261ffc38286f106ea10cc19e83fb05b227444d783cf198504564eb8949039e27b404089cb02261ffc382831b0de20dd41be8115042e26bc09a843303860ff44bb89c1087213ba09ac39f07720fc44f741158102272c1be89d71292073c4f681130ffe1c143fe87030de20dd408a839f0666199c278411588660cf419f83fd05a6048c4e08071065d044e4eb86f11ded02064f689d70de2373c4f689d706d6252408986f106ea1ffc382808112ce07340df843312ee0ff44e088dd125102063ff870513da0dac4a481130de20dd404082051a220cf421887c1138225dc0dd83f913a204540d7408193da0dd432881130fea215419481f90ffe1c141b5894906461bc416981d3037624a40408981026a08044f589e9135e17ac05382a283a738a4219897707f20ff41fd81d3022a27044e881af828206bc05e892886d7044c32886f106ea373c0e787f50ffa1ffc42a87030e0a0ca419e8e2908660cfc07e897707f6048c4b389d10496084c4c089af06d627ac2d689e882271bc41ba88ab073e0ec41d983b5074226bc4b389ef13a218643488399138225dc6e787ff0e0a344416982d7125226044f585ed0226252408089e70a36114a1bcc3b913de0e8c1db89d112ce050420983d8856f0fa4313421387aa084a0f1c37905a60b5416b89af1252275c1ed837b043e27a43278629089e0fe4204840d0376078c4e8897712920c5408782b70cf508161fe8430826b272c4f6820513da04d44e542058d6a27bc102837907420ec44e889af0c322704118876b0ffe1bc433c48138462274430c89c08fbf1fd4716467b902619ea314c37b07b6112a224c6290891161624d85850be91bb601d8283013d18462e2861d0c2114be376852f171d1bb629787de8dbf1b7c376436f8cea24f20d0c23906dd055e0ab81a111422c224d0c4d3154d22860ab8c1f114205840ab887918112286450816102ae30240b589a1134a268c01c89b71d521c5c3ca871b0ef20a04096853d19860c340328803182d0c362b08ddb061a17824dcc4ab1a8d26de29e8c42934722840ab89a2934b055c29e8c2c8ec709ac3b141a7834e3c524d0c14d02d6055c4d088a09347216c60e49a1983615d424f86c30a46122c45e81188ecb34742df8709001e34b228fc25d024e1d920d0c1a102ae307a266ca4d0a3e13340b448bd8cea19cc23648a182da055c61048859d52347c69641a182ae06840b68c20834305ac0d0868688c7220475741a1910a0682012c49909fe1404440846309b20092442c14d1052122c2698e870ad612642328019029a11bc33a89250a3d06860ab88a103410096245849110be165401285548233127c3618d4b149a148c2ca848b023200960128470834305840ab8c0900720684442853d186922163618aa7098621ce2538d3083430684038809b02ae00e40b08c09117a038c0a68873110a291c5218c29177212ac43a85af0d62117a442c03902ae0a046198bbf072220e407f8e2290e701c404d88bd01c6027c38a87ad10e628c45dc8bbb14662efc7498e6d08822f042618885176a164c28f48bd810630a46058c32834305840ab8c090072053449288a1088a068400b8bbb095601547118e73023a1eac45e81e6834303540d08e2b057a0ae45208126930f34d455348a188ee30723ccc351069a06da36fc79913461b7c4d047998dce1b8c4db46ed9376269437689b88f2f1e5c3db87990ef205bc355851508fe17623e5c0cd0b4105260c281488e6303b427b84c91a121e443cb8d1b0e621edc450466982f20a443b6460f894202c2268c4d11d0d093620681b6846308c416b824c831b19a430787cb0fe60632307c2470c1e10da439c4ab10e90216310826f01ba21cc04247dd8502370c3ea87dd1a3a1c7469680011d51212614689528ef709ec31cc24b1da901de6f8807688a31d8444d4391895611dc738438387060cbe11c827282773a2c0cd84fd01da04ec39042678502316c13382790af2311a133c27d04f209d41338c590a6e315a133c84905a6115401e8c4718a60f742de85c518ba099c589832f18120e440a6898687230524261877b1e4e11dc62b432f8d860f7452c8a55093e05f478d8391065e37da1c8c3f7044a0fd41c1839084cf314c36183dd0b92296462382d3008e271c0be89d50c720cbc11483f707ea099c1c8c39108a12756361849f1e36296452a8df6938f30243bd8c5307ba171462e85bd007a11544c3ca15130d212652a8c4718a629644248c5490b311dc02a88590e4639ea4d6c4af05621b4c30349978df606ca446c037111a39a22cec06f0b3a11c2286c50d106d086e10d85b292eb17042c8485d8aae2172424c46b1bea0f720c5c18b115d196e1438816883b024420e4401809602aa0dfc1bf1c510c060e68513060210021b7c4171831020604081f906dd086632d8ee6842705041ca411383ba020474e82130432044a1ecc3d9109117de16787f70bed097e06787c6824b061475a4087803a0512042c08500c601844ba4085810a021c12f8124932b12ac2548b5c8e0316fc2588700931f347c363498583c2276a4bec58f12f300643c4496981b634fa4aac2e71c55) (q (ReplayFast.packedGroup 6 0x840398c828173106c20140738fda187425985c50b2e08ac44c80bd00e60084512861e80e71fb405c80730c3a12cc2e285970456226405ec227058d01ce492861d096617142cb822b0ce21e247338da31a1a01cc0f840b9804232ec30e84b30b8a165c115867111320aac6e987ed017a038c37687131a3a02e411c8243049628341034239850608e205ccb3717de015425780b884730a7c2ce823911c102f60108cbb0506187425985c50b2e08ac30886711132374c4928801017a081e3c485b90d02368a05ec26d05d60b8c05e82070d2723b447783a111e119ee3f88be48cf301ac7158d6101d1070e035889c8043070c25985c50c3a165c3c486110456008475c41c39ba6070c58f81c30a6e1fb45ed889910ae0aac64c863b08ee34743d58e7288e311dc1e3c3911a11070e6e9867b0a6e070c50884b30aea171444c861d0b2e0aac11584a7044e1fb42388e6706ce2bfc029868101721794390826d0e2a3b7459c41c38cf614dc2ba83c70386187c44c88570556339445c863a8c3f12cc45e861f0cf1070e44c82ab03850f1e29b86930cf614dc23b83c70fda2fc45028d628d271fb442b8bf4878f385c1e341c38c7621640e146798cf2226233dcdd30a6e2bc401a87ed16b6015444c861d10ae0aac5ce8e7b08ee1c8439185af0d16117c43d8e688cd31e2403686688cf3165c3c482bf1cce19a66d18d0d0d021792328c4771a51193e4cb80c28653058c4ad4045808a0ca2008c32702d60042006c2791dba3454389800d1a3a309c6928bec8c9b066c45f462982ee140c292895c8c370aac30d46278906122c6cd85f085330a64192461989920c9c008c01102150c9624f81770a060c942f846158cbe29dc3488d708a4b127c19c86670d7a14922ffc29d1dc508c60cc8230864b1af435b83251b3517be01c8c688bd714e45d345c38676039c750422187da08822cec84f0c29158e3a388be87a332ec1e8893918c10cae13b8c82822707a408981ec828709ac096832b07a6050a289c4cf08c90cae1358047025a200c438806308860cac0e7450f84fa33021eec49f1e6d0a6614c83dc82eb1b5430d414782ea0e4c0a3450d803a3a3a27dc5c71a1d0c160768159021509be0c184cc810b1884492826f00920c1404244ef89922eb2275c4ff0a39136e24f86c30306352c2f844618a86337a229ca771e0110e614086ac886f05cc06d88ae886b033474244338a7a3332218c823190910860668d448317033c0c58952881b03344b840df82fe037a19dc17f06750ff606b8d3f129a0a82086c0cd021a3c421fdc53d19b50cce4d4833313390fe613d8277197d0fa6124877e87cf024c5db43d187a232dc2148cac87b71b8c49a40a18d860a7439e8185005e02821ecc66902f2039c45743d5825233621e9c01d1bc90f462128846879f18cc0498de88623235c18888d087933cb428e43bb8a6e31da1dcc2991d4d08d6764823486130c241558e20876f0ce46d58ecd09aa13c21d2c4c908aa1ed42d787590a2a22942de8de0874709ec19f43998d2618421c3c5610df90e0e1488e8286ff056409d437d899234c21bcc49d009a36cc68986951b4d0dd617f829e8427199c109436b8132141c41a410d819a2532084c03708c1000e086800302110d5648a88d5075624321a9c1d91e710d1e047850d1cc10cfe2df80bb0bb5063633a818c86030eec180433d806e246219ac35306be112a199c3030bdd0cbe35c829e865305e419d431b9bb6350c5464315995e0ac45f24131807e04c20a4c29d02910b4601c82d085ff15b46b642fb8afe214a17bc2eb05fd089e259859c80e718841134001800201ca174c3050a1d0b9601c86d8835713fc0d54131850604c216cc0390b8501460dd805085a30a244344297895a13ea0cbc0351059053e0a7819684a3020c07342318336302210ec40906f60f24225421386fa0cda104c2d1199108165c485ff1971080632f84da83c719442a585630f4a1f7a0ecc34f1a810046008820883a700340808208839f049c3ed41cd825a396a0e1cd1f102d06fe0ac80410e6106be032846e8343006400e84df0982122c237418d8cde13aa09accc304fa32da091c2810f0a0ac40008cb2822b0d543c94113870e068206fc2970ed902f61748382810327b44eb83750102272c08987fb05f602f406f89af022a0e7c09189ef07760e9c4b389d1066a357c7668635130207e41188dbd1381048e1bf839f06ea1acc15b8eef12ce26040fc83a51025045606f89af0102272c4f689d70de204541f48cc2822b037c4d789ed0102272c08987f50f4e275c37889ef0c9a330c1e783e713a2259c28986ae81bf02f44f680811396044c3ff87050fea1e9c3f982f713ae1bc41ba80df022a27bc661812312ce0f444e883fb1aad048e0e68513067a10d416c85d7130208744f4411581be0dfc18d86b312ce07340df8433067a25dc1fe83fb05b227044e88981125206841e981d914c1037e1dc83b713de1acc4b340bd93da044c3ff870513ae1bc41ba8115130204d405e89af05b20de46888976817b04d408a898113ae25240e789ed0102272c08987ff0e0a1ff438187fb05f61bc41ba80df0842078c4e089eb0246043c4bb818d13a20e9c4f785ed0179063630c821313de0eec4b3412386ea048c556818c81bf10dc65b83fd13820b9449440bd873e) (ReplayFast.packedGroup 6 0x106447f41ab824a061414e836301cd069e04a849f0bfe1b0c0c2829d091a06ac15d85f282bb00845c840a38b6a16ec2ca867f07be192c35b86e28053028c35a8335034e0b4c29e86d3005200840bb8913082a25b40fd8cbb084e277410e8409089627341c280fd1295028e35a8335034e14f43698029014607ac65d842700422e2c60f818102b225b420789648147085c22a86b5066a069c29e84ad0da600f414c8021093e32ec13e8269084e023c60f84fd02ba028c38987090b7a09c436e8415081e1fdc1a6825b043e17c2138ccbb183e057413842998052008415b86b5066a060c369815712d909c64b689dd03c224d20d3c3750052008419a86d30a7a1ad414c8925093e20fc06a806b0df238ac41e84470832069a0f5c7cb1715069e4ee8cbb0d9a274c0ef83a10702273202fc0d1116604b413881a700be07aa15bc6dd083206a440342698bee26d202fc05f0895084601b847706f900a629e82b7004200a419a86d3073208441348cbb084e0b2c18a839a84231b4c18a8021042232ec213839b08320d4c4ee439b9386103c4df421180421a742d0829d02fe035c768853913862cfc64d83ef049608444c140298a7a2f9429e83350732085c0148b8b033b0ac425686d300ba09e476e84890e361c4c12482450eee1f9468e82df135a181440784230cda153c2c8819d069100a66418a9900510e6615b83758a7a32ba19ac53d0042334a134c18109461b0c14e8268860f060c361849f0cca136a15bc2b71c021ad215bc2b70a7a2e2a15bc6b5124a00a429e8217190621e45f28299124a00a418386d3056d0c964c78816856f32ec1418021064e05ac24a82b70dba105420d8a49183d0ade60f81770a060ada183ccbb050600f424f80211686205c38987171a3a1cbc193816b0f0e1b1c61d81931c1220c472742b78a4a257a14cc49f0d86060c3154269890a148a081c103046f35f46b442178a7a3312100c53715e1044629b8b8c8053085c0148095094635146c9829b0d3a06040ee8111046e08042bc8c8f0d1e1b2432c84f0846f11ac2c2868d1239089629b8c04843308644ab89910756266210cc219077a0ebc4e2421992c20ea44ae41df83be1bc437489f083bf277437289d8805300a40dcc04704d60bb2014c579042e0c1c35e86c30d6e06e401080e30052187c1128707066a23d42f3837504321af435b864b10be15e40ef82a509be1432112c6c3198632dc2bc82cb0dce09a41f8839b0bce0dd474086c312fe1e3c1af8324843316cc3398d7483bf1af435b866f0b5213ec42f864b054a137c260802308e500a62bc8217060e1b0c0dc822504320cd42f386bd0d861adc01483750c960a946aa84df03be221a10cc2250af2085c18386c30372008416580e30fee07e42e88693043208dc01082170fee06e407186930cde179c2bc83070d8632b41ba829912fe3a02112c579042e0c1c36186b7093e06e407180210fee323c2fa85c7056e1c1c19a83130db208942d481f2856f1a4c3378219054a38240c8897f0cf508de373892d126a23fc15b85a9121a24bc32b8236860f06e40108d650596038c37680e3059614f43808398851f12fc35641df83be13b20f9c4df08d906e610b828f04ca18bc0108707060e07cc1f88217051e15e4317870704ca0c1c42083711c160a4c0de878b08de0ec427081b8876b00c401e8b3c876311bc27381e6873723d41d8891a873314e467d4217862e0ed465b83b9198615e41cc849f0be2171c2e484911d4e0084165829b0dc617ec07183db0dce085c1ac890b07350ed601085790732127c2f882cf0b8e17242488ea7062e0a6c37183b90bf60ed41edc33515a50ed607183da873335941da83988e030c5447f43b59d4e008418b82cb053615e437185fb01c60ed4376ccb719aa1bb447f82b117d90ed6071840f12661b8449a4399804215e418b8ea705360b2c37183b90bf6038c1da83b9062e3a9c1cc86cb042e1b9a1daccc3196e1b9c10b83b48ddb2ecc6838cf70ca22d32373c8e912360b5c47f45fb808e09ac2fd878a840f081c3668099092d0ed61da89328dc7120c410439987321b2a1dac91b076a243236cc9310dca24d235cc921114d15c6245884a86031bbc18045278a7e149a1abc477111901a61ab806889f715c427d4683894e291231bc49f1aa11876048876486031a0c18045c581221c02034c36100d1143628684c0882318dc32186c8875b1d9c208861287330644213825b13b61d9c37089dc84b7109c1d640218042187425985c50b2e0e62010c61d0b8a00842bc83170966165c3f6859d04b6365235ac53d0c7d0bb603282ec8d67045c29e86b2822f0bac08b8c708d67150429c8c6a8d5f14e467746ad9b4637641b343db92360f6c49946938d26246a1d8c3b112191a6e4218cba8d2724c437389348cf717ac34943ad939e27241d689da8ce325944b083a112b90eee0d283ba83cb079440c81ec8c3f04d45c944bf8cea12fa308c53d196d17ae2f583a91d1917ae48183b112210d661ac890f074e0ed448145b98bd62e822ccc13902890eee0958da310d9085610a83f10be50bae29f83ba85c702f41ce82c7817a0d34204859907ed02f61fa83f306f61662010c0bd004108e633d8c1e840f1a6c1cb41f19d16303a05ec0950946364425985c50c3a165c42540739a7e1db40b980e68043))) (q (ReplayFast.packedGroup 6 0x2f0c27e80ed0e92225c172810b020a0e2c08785c108b6132c2638131000a18c40f783e880b3347404782b11a5a203c74b8ee100b601640c9819f0a5614c416687090c0e293c2e083490b210c066618c0719561254193816b0c523112005c039001a127c65b80211a062b5c650830704f2330c02f816b0bde0c9c60087130e2e125468e872f187a34b4704800b0d89092665b800d172601940968803004233542ba80cb1242269a065c0cb048b01741808455048a14dc65342458952023c76e82250e361c4c12482450a6e1f9468e8adf180a34b440782b100b2067c29585310efe1c2430387d312e90c0629b8d06844b1224112424d81da0564789400d801a32da113c67308e5088e23b887484371d3c73e41a9896e01ac2cb880708ea184c20d8b6e82571ddc3f28d1d046503ae1408de6801b0034095404789fa066c18e400d801a337a00dc0370a650036006808317d9003611180470352335404180eb03020034025860f00362cd42be8ce0803712cc10d801b073222da006c0470352335411180eb0302020c006824d0966006c11385cb0cc6082a126c24d164a15f4655424d88820df45a640eb8106094407583008447011c66a81a910ce14fc62f41a999aa088c12681a9094e0a040608a6e849b3354041822317260a0401e809f0e361c4c29f85490eee1f9468e8a6914d608cc6e985268447093466a84a70106088c582838116bd088e126808303722f7c5af82231ba6301a126ccd5094e09345c9828101822cd2126c1b904990b360bb8e4f03ce1f5c1e94273825a05dc7278a49059a1e041e9424d99aa020c023824d0ea60d4c19a424d84e60d4c1ad8183025a0a8c4ab894506a609321adc2a919862dfc47a835b12e61c3c0ea81db0662255c4cf83b313210d6e04884a7033614ac60b8b171ba63112139c27306a709ec1408b8484e704b40bb82a312ae2514126cc8b0ac22e4c07f85e881d7020c1288dd1009612846e8817b003a02bc6ff88910f3203ac1b0827305420f2c77a86e681d706dc126835b01d50cfe2df831a81d7105c3734047808e03ac6688047808e04ae0068ccc808f33540958047024714fc62c40478256048c0418cd5008e21946028b2f006e11dc2be881119b2090c55082e8824733540958123190a11045a441238256020c66a80471182048c167c53f1895048e2b0836881cb115416788ac808f0e84023800d06a6020c09180e507461fe45ad86db067e374c5d543a38a6e011a072c3a101ca0d4a091c35301060e84023853701ca374c68382230245039603281b901ca28621d0c04706a60444253828101821afa1a9c047001a032e29b8cf4808f032c0068047198a020c6e9835317022d645d087e317490d4e0418455073639f438d87130e321de43db83531936371467d435389ea0e8412c841c808f032c032800d008e09ac50c8cc505da039212cc16d1b1a13242e9411784b20bb2065c00d0196038c5c58cc5011e0ed47548713199e0ebc59684f51a3a115460084af1016107415585bd1136340a065c00d010633ca006c00d009a163c08b400d822e216c0658cd5001a14fc63c401b8b2e0d4a006c0cb1762045c06588c910c612642c784d31d5e3c1400d81a1031a155c44080250a3a2d2c654868f049612d400643758a7e31ca08bccd5019603ae29b8d04819703ac026858f01d6127408b882f0aae0dd406b80cb19aa208c1b4cdd30a6e14fc6258c7507462f321a5c24b1d65045e075804d0b1e045a180c2310362237a08bc117060203ac66a8e271a2615ec2ab849d012a0d2c29b8be708160cfc66c411781d60c0408681168603208c075412b8a6e3352075c0eb0092163c66a82eb19aa03ac0958b9282472f6c0918ca485e73494610412b85e6216c29b8dd31a0e048c60240eb99aa04ac07581a98a7e2dea075ccd5025603a414088f5078214fc3598a6d0932163c43184d31d5e00942b581a101d60aa2095cb93077a335459a828110ee1c6c3bc812b0932163c2698eaf003206342ab87891b861784571869f004a1472095c0310a6e21dc38987a10e361ddc3bc8ca715c22b741258d371db20aac0958c0502461144683412b894e14dc56e82810f861fb425a806b1d2a19e4403858b0b36341c34b84dd1882064c0d4812b106e370c34184fd0a6a0da42af830110890ef666a804f0b1e14dc66d414f823e053a1dcc32719350dd624e83748763058c49b43af8b7e207c44143ab8d3e242a1d0c08f17b22ffc1d08edc87530a8c4d443a1895a1bfa1cdc27b05022e021abc5970bca16cc121855706ad089e2598597044e22dc2d9859d0733138c1054381850203021a5c4cf05f6165c25988b7044e22f427185e504e60d2c41a87610ae1086e2cb821b0bc9048e091824305620a043ee85570b6a162c64687e10fce1c54394880486fb09ec2b0833e86eb20bc2d18efe84670a042df82b109621f740918d2d0fde203c770860304663b0402c840706910d8e08587350a290d4e113859c866b0a8c47a431d901e0b3e39485c4858f087415bcf030d690a662e385c908a509c64928577063a09a6339866f0b65096e0128f01096a1cda05ec2950d8610ec39c8e75030a02f416383fe843f00dc79041ad82f6140c24f8363015e009c0738891035a02fc461421d8a8200a429e8c56842f0b3c36b8695092d07ae36982b1126a) (q (ReplayFast.packedGroup 6 0x6426981a1003a218c75780310932129c0ed81010462055c6ce41db83b6205c3898d1d1e0e31720eec12b0b1e00640a58eaf0aae218c26984990236076c40b871b0ef200941e441db850e0a2464a412b9d5e155c43185d10b7e37bc1438289025614fc6b5412b8b1e00644318eaf09a61264782811b0f0e304200ac92507f6129c0958b5d002a14fc5a840158b7e218c5a98eaf0aae163c00c84d309323c1408d8b4f16ae0a146e187d50fb20c841a28015041d04ae0958a5283ab14fc5bc412b8b1e006475784d309323c1408d812b17320dfc5b5412b9d5e1264269858f00323c140a585570b7e009428e869f0bb21f5468e853d0255072e269858f1d5e0684103414b8cea089a08dc183023504fe64788bd062504b62bb8371117a0f12070c0e1025a335c24c84d30b1e3abc0d0818d03b5046e0c684cd110e1d72080c50302fa3c6c0a28dff082606dc1b2811b02d2154423940e1827e32fc66b8499171e0bec15381cb09a6163c757818d003a0684440857b004a0ce4414851d0d2203840c3814b03ba13c42d589b1132204044a2414b91ea19ec2d5824081c33c140a580e10f32113433d413f9e0606fc0ea8d65031e04fc3118f010442235426b897f06721a1c33882f90431075624d80991aca188c2a38f010aee007426b833904421a1c36484110c7a172434786910c2a189c0eb81d51d0108862bb848f0dc622f414c42078ade1604269849b031a386c6e441ef8d6e08da0f2c5771e02123c37188bd1be9076e44080250d7614720e6c2310d8d071629f853d189d06fe29e82ea837314f45bd41af8ae608a20d2caf300a22baa0cec5730b0e0daa0adc3970d32081a0aac28d12d1050e06d894c825b188c138402d8f8601ac04b849d009a21240678e27015608f401687ea82573a2c5b64117924a03f625988bd0c42165c3b0822b0cd103d65e7802117a103be06b8c5c81d73a5425a806b09c2193a06bc4b3117a18842cb84b30f1219a401182bf075a08ac30984911d3d03460ad813a8197099431082e88173371433e880e814b03b40208155114a1d0c0e28d4c809326244ac80a711f100b607a802c80170164024800b05da169c2d6880d090620ba02fc61119c5016602f80590c21017e6578059837201642198cc500b3017c05c805910ce2e2c433808b8a7a2e4a02cc0a500b2017629e8c8a80b3029421780a50116374c02f827901963b7438d877705620b7c20f87131a3a203c0c9805d093e01640c186c30c5a148c0f3848b09ca06ba02cc2791dba1c6c3bb82b105be12ac3f2871308aa0644213812d00b1032e29e8ce0814b029405cc0d10106008411f40a59ba6029466a8c8319a606745f2406380c61c8202fc8c1128602e466380b91712374c02f808b00ca04b44018543019502e606b805f017214f45d640b98372017c045853d0171035e29b805e81730084122805e8117022c005409f850200a404f40a58c4a002a045cdd30c49017e31f8cd480531c6c09587128017002c685805e8017017c014800a80c3109c13e8e6505bd017e005853d19a2017c030812d00921d8a030c05f07fa017c42d800b0d96022c1cd83a900be216c667839b066a017c22c807108f21e743a0800b0736017c42d86a500c204b403881ef014a0a8c4ab816d171502961f683e503aa25144b9899f085638da030c2a900c1003e2b0800e811714f400540638cee16bc186405f801614f402f40618d9e26ca02fccaf00be022c05280d702fe2b44464812d039a018c030805b03d9029602f8867011633e40058cbb0d9e1aa465d80d710ca327411a83f9064e0a844c9408b80be035c045817f12e204b445988cb11aa03f407f890d042624aa045c05f01ae002c4338cbb0d9e37aa02fc05f198a15345f2405f99a2002c0458b8b025a01c4052850b030603ac05c805f052d03ae0a18cc4814b0abc140803910121abc23f80eb0e321edc12c408b8016019404880b31976109c13f86a7037e28945138b9b08aa12bc2dc808b16ce13f45b087891749022e0968177014a0794428808a814b140c0bb80ef04e606940ed899f014a045c15441bf801632ec3538427037e08e4353827f084e05ac1248220855f1a94667425984b2333a0dfc6cf0d3606fc499429781d6055c38988d51a36060c6bc8c36844305ac48d88f5126623540bb8ebc80bf1a84353828101d6055c38d893b12ae1ddc377896505be0b840ed83cb055e0ddc4a8896100be0e3205cc28102ae25ac4ab83e30442259405c86e912d908e605980eb02ae08e4389414382ee057c0968281043615841b78143190509260bb824912d61bbc370896512da076c3b38ab6849305dc1248cbb01f6100c4b686e912ca076c1e68ab6849305dc213896503b6284c55b41ef854626ca0dfc98512d5067e1588cd882632f040df8bf280bf1e0c39d8e3680b7110c21e8366801f13243cb88a4801723040068d0b025a00340108065196e200c124836f00162ecc5178b85060e330c02f832716be0ac40078e6316d9003e096836f060e0194401809901e6140c0bb85251a9624344de80a305ee09ca005c12d06de003465b80210072002c2ba8307198604d402f809f0e361c4c38b87770ebe1f9468e872f060212a44b1805b15862fe4696800f00b1016e096805d08aa330c047829700b22f7c661816b1476017422a83270c52) (ReplayFast.packedGroup 6 0x3fe70084ab08ee03fc73880a081ff30241bf8c5281df00540938017005a00540778275051a04ec62d84a1006e11dc492810f01fe046c281817b0ac2148c34f85df0b7a222462e413b851a0a4401b847701b6060409f813d08ba130c290869f027632fc0ce837f1829067665f832706220564611413b851a0a446998c7f06fe303a077c02d002e128407e80ef009610fc58e814d02763022077c015005a005c07e80ef0a7a31e2077c0fd08ee2494087811b01de067208dc11b1899067669987911a3a07320c7c4a10a0605ec58e8129803a366c29140ff895600dc23b8c0904621c7c44a87210b5e117407f813a81fb12840c08e1c802f005423b801716aa005407e801502520054492811b0a7a2eca094c73f021f16fc25484771d261ec43f28ab90f563474094805500360cf47928e21112a043c1bb82b505661dba0c1ccd7025b008466c40cb8df6063c3f5402d81962494016812d0a6e060a0c7c1b306a20a3a0c1c6b3019e1be4223835100d620f44908cd7052a188c784412d805a032c7658015005a032c29b812c82eb151462e412d894e11dc0968cd904be120c1468037019e11dc749821f0f5e155c3458a351a7205c61558824825b33640948c84819714dc065411b8b2e12cc3108357117a07cc33f87a90cd1032e08d802d002a2f9c065812d004214f4682412d81b6015423b812d190a0a3431082650611032e0b882cf124a032a0b8c4ab006e11dc010838706e904fe25580370b5e088a08dc11b002a04fc0628bea827f0054238811a825b12ac01b8477070d046e5f38015005a048c08d8055006e11dc22a8cd709460a546c786230f1a05cc22f85570bea16f44518c208237036c01b84770ba2046c642828d12e21e34479845f0bae1b3c4934127823e0cf208dc47707a900b600a8477005a04443f68016805b00b400a811b0ca2335c22c8623043a336a08dc02d002a2e3c07ec62308b208745c940c589520842016c015005a031402b8b90818b015c01b847708aa12a42df80511d2634c43d584c916ee068c50a8b68805b005402b8b91002a015c4ca803708ee34c426485bf08ee3a4c3d887e515721eac68e87ad0cee00dc37e85590aba34c422a8a2916b6024402a801b067a1ac444a8e7b026e0ddc2ee8405021e0acc34284ba802b0054308402589661e2445b87610b2e15fc2c9846900da138c2728a770b6e08b43e48174802b009400a8b2a804b005429b8025009a163c5974025924a03f44928537002a2cbc01281cb005a03140708b33023605c458c411b80a22c4a070c53f15f103162c780190932134c757811b01c22c0c5808afd05a22c12016c9fd15ce025c25a802d018a2bca016caf50ba203840d24025924a005429b8b2f004a2cc42bb8f010a8e188c26884d90032007c0f2814b03dd009649280150a6e2cbc0168aed1636218c2698eaf031a155c0e28025050e07dc414402d924a2bb4431802d0ed212547828b0e805b218c24c85bf14162c7c01c8025050e386401688090e2e055c584869f0e5e03b428e85230986060c0858327165100b601d82870756202200ac015005a14dc08b8cc704c225e440d40b5809a127425985131a2622f40ce402d816a00544928537005a331c080c0cf1ca212d418c80eb019e12d471582b900d61bec49086f90302111c09381ec816b005429b80b5198e2f8c13080b78da204f460e837f197102d605a804d0b1e324c66b40b5809a02d42c78be6816b02d429f804d0b1e316205acd130aae01342c7843712d2036c13a88af029a02d409d8c3e816b01546e187d51a3a0bca00ac0150fda02d400a8925016e00840808bf701ae1e1c619410189660084310859703e622f4334822b0b7a20cc33f85e50b6609942ab82091bdd02de08b8014816b005408b853d173d00c627f8462802b14dc49280150062332c25a806b198e248404b80b50147188c74a84df09c20aec09f80a304da076a05acb89198e02d4664805118a902d666580b501aa38ac15586f9069e01ac41e84b5124202dc0c1851e816f081440b8101199100c600a8261124a14dc00a8ccb006202d6311821d199900c65f18cc7171202dc664803103061114640826505162a543c38c1d0a0603cc09680b5037904b61df898b090e0e4c17f81830aca0a945534031997216fc018828910121a9c66640b7999207e402a84a9006216fc32d82871bde1c6c389871d1012155c2ad855f0fca347434f8ab90c7602dc15981930a6218042c58ebf0fa204b40c88183088a2a9c0f381e914a213a44fb82fd0b6504b635386a315861e7c29584570b8902d62b68168802b005429b80b4818b163c75784d30342160448240b5816a126449084b5012e24940128e9509a6137c062846281c31f0c2ca859b096a025c49080251c66218c24c806b0df220f4223826d0b9e1a3c4d083b7039d02d649280b5124212d40358e9519ae063c07084e1025a076e17a87b8831f09b4070c623094902d64928cd900a231645c680e1016a1be2070c6b301aa38ac15580e102031c6c3f287c51919038670c8c84816b111c06a81a30afe3a54234887d09ca063c0f640158a6e2494070892507f600547578863020202d40ed853f17a1076e2ab812b050e11ea095c1fd102d02d675785570b1e006443184d309323c1408d8157016a0e3c29e8c06820304ac0ee80550b1e)))) (q (q (ReplayFast.packedGroup 6 0x22e03e82d3010615f429f8bce80fb11dc01b84a91a62130c16980830afa00f40878e3109e6140c22a83e7026d00f6169808317d100a60458aed0012015c1698083011601f4254803d011e0a042df8ea90e361c4c3bb87e51a3a2ae407082b10052203c16f81c71405023e0048b31011701f42fe800908ee005c16980e91a4501f62fe800900ae0b4c0418753011601f4050808f15ce0ac416580f58c4a23fa047c03d01ea00f4047817700120b4c04184a908aa2c044ff8a01050216fc75488090e361c4c3f28e6104361a142ae855909f21a0c29487bb10de1f3415685908143002402b82d30ea601f4041845501422bcc574804715cd028601e80a101eb0314754871b0e261f94077cd1d0fde14c440740c580122cc2050c03d00120b4c041845516022bdc2df8ea9142a1c4a045c00900ae0b4c3a9807d0402002402b82d30ea601f404184a908aa00f405080c50562022a062c53715fd022e04580091969028600484391a6213245a3408b9d521c6c38987790eee1f9468e834701de283c119407d88ee0b4c2fe8d2280cf113c194405d95f62ca41268b0880131c2c23b80c5025201f4094805d0012005c16984770042129c03380e71a8a12e43d887af0eee1a2c644813510c203d2033c02100ba129c0948009018a005c01b84770302364c25c8d310f5a1ebc3ad868b191204d407f405d818a11dc02e806700fb02843ca87af1b49019e02e8009018a019c01081d5094e1b0c01b8477130d0176004802102520174210852680bb04a400480c5002e008466082d30042149c25a8893019a060421a882714ce0e541a781d906620d642f68354801303140338017006e11dc254857d043e34c42ab84c3001201740a48b5480bb0024062801705a601744738009002e15f403e8bd504ee2f8203ec4771d261ebc34587ad0eb600dc2548d310afa03fc5ea405d8012005c2be8130801311dc01b84a91a62130c10f8557018a019c00481490115002600b80c50252002402e8d93029a07e42e884a9043e11dc74987af0d161ec43f287ad00fe00dc698865508aa131c080811f1b2e354c09d400980ba364c0a681f90ba212a410f84771d261ecc3aa87af0d161ec43f287770f5a01fc01b8d310caa11542638101023e365c6a98009023601f416b80fc82372acc0e8410188420d0202ec2d308ee3a4c02e8275086a06b43d7868b0f5a1d1423b8101188e37346074101849609dc03e811f18a5017625484771d261ebc34587ad0eb600dc69880ff00b90316033801705a60314080811b024e170c025812d0042048c125801b17d5049e23b8021024e2eaa08dc0c5023504c60338b5482030314080811b025a008400b813500ce0b4c23b815d024635146c980e702e60f1c0984135849609dc00d8bf2824711dc1e38bdc818b031409680c50246008409a87cb02e904d601080c500ce2e42062c1230202005c01b84770ba212a4749821f1a621eb43d887af0fca1a2c06281290f9604fc642824b00fa047c62c412980ce022a091c5d10246060c0918101002e00840948135084205d209ac0211982008413b8c888253019c0ae41238202005c01b8477004217442548e93043e34c43d687b10f5e1f9434580c5024604a409a813f83f2195422a8a9f18b2365c08f84c70277002403e82d501f904d600b8101018a32f413b8c848253128c13a82d30842224c06687eb015e299c1ca81d7069e0cc42f58cbc824703140338b8c82030404091812d004211dc26489b91cdd03d601085d117e603d41a58bdc824f0f1c5ae41238202046e00b810f8afa03145f34101820214dc096410180ce12a4080810f018a048a087c477006e34c43e584c9171904062548477006e34c408084c91979040623b80171d261ec43bb84a9006e34c40338101021e046c2648c8518b235146c9829b084a0cca08dc4771d261ec43bb87ad0b5e092c76b8d8a821f0b4c0748e2b05560b7c2128b70820311dc00b8e930f5e1a2c3d887770f5a1d6c25480371a6212d403382d301fe043c080867905560b7c21384ee821f0b4c01089aa820311dc74987ad0952087c01b8d310caa11545c684c5143a28841e78b6281ff092c2b481d300f9030625581010181019e07f801700ce245c253810f0a7e099a087c03708ee008469884c30c5a143a033c0ff002e0b4c01b84771d26258c3d6827500ce1b0c29e8134820311dc2558e7300361eac16a826281ff03fc2e88651030503fe1fd84771d261eb438a889f095200dc2888d3081fb03bc31987590c0a180c344854b0f7d03be335866d0c0d028e250817b087e140c14a8027028a366c6ff8413072e056c31a8643078616241a14057802e1c2a016c2850c91005e3088925005a005c080805681031284281817b0252374202bc017005a249402b84b500d6248404b80a280af249400a802d002e14fc02b8c5b096a01ac23b80d502a2070c37c883d0fd6111c36e8193171e1a0404082c50926310a02bc05708ee03bc0d181b881df01ac077845509523a4c2df87ab01fa0c8460440fd81aa05c471540ef97220b0444e86210351005e0168015002e03bc07e853f1c021164311821d17a503f600a802d002e03bc29f80fd04ea0a345e38be908ee206c00c813d0c2e11542df8e9304ae1eac50a8bb481fb03f45e340ef802e00b400a80ef024e0a5407f81fb031d) (q (ReplayFast.packedGroup 6 0x304a06ec009186d03660048c3c818b002461540c180122cb205dc009195d02e60048cce814b002466240a180123352047c00918ad02360048be481170024669408780122cfa03ec009162901ee0048c9680ef0024650406580122c8202ec009189101660048c8280af002464f405380122e52023c009144d00f60048b8a806f0fac4b740098a7e00241a04033864e0c1200fc4a10a06007a014c1d10ea20412012c4c90149007e0bd8522802f036400ac4a10f8d0026004801500b203740048015011a016200ac00910b606fc00480651152002a004c029001225f401240098012005401980170502007c012858f1d5e00bc42e401f803e1752019c01f15da01342c780258d7e007e014802512fa00cc00f8110806700a42a98d130af6208c24e804d00f602540048015002e00cc2cb84b30f1207cc45e8053124a20d42e68379055614dc29e8c05194e09ec48f4033904601ec0048015002e00cc29b8c8504f6092c76a8be6806714dc66c40258012005401b8016803f026c00b8009002a21dc38d8777050200a4169807b01c6007c01288630afe0bec2348483090e22f417f80330f12165c45b806d09c616dc4928243045a29dc16e86d50c3500ce43b87131a3a01f402e863a804b21dc38b868b0e26347438d8777007a1e2400c858f008e06fc0128032807b21dc38b868b0e26347438d87770ef20a0403b803d09323abc26985570ad615ec0c685db0bc2253c1eb403d9db2129c03e8895004a071c29b8c74803f002400a82d300f600a400b88770e361f943bc82810ba217f425485bf025620dc329808703f2015c156803d003d021e0048015002e0a04095855710ee1c6c3bc88370e26347445687771d5e021c29b8bda810f092c76c86ef044900961258ed9083e009203ac075118901ee00b8009002a1fb401bc5d105a6189401b40778a7a32aa02bc281025621dc38d8779106e194c3f28777191a0b74123803d8ace3afa00fc6010dc2007a012c4ab00aa01dc44a401f8c4a003200bc0170aea2cc400f81cb0d7d007e0048b2a802f00a400b804d0b1e007c29b8cd6802f007c00b80290012005416980e3004a218c169852f054625f402b8be8804b002400a82d3002e038c00f802900f62fa42ba82fb090622f401e80250d6500f616982cb007a03d203dc01f00120054169801701c614bc1518be900ae17f4230818280af0b4c16588eb007b0ac466e401f803e3c0c014401f8052324c0148d6500120054169801701c6008416585750aee3c0400f803d00f6015a03ec537180501ee010804700bb14dc0cf405791f6238c10985a70b6223dc47e81e3120100f612580338a6e321200fcf0109ae15dc2a3801f0e1a00640a584cf0c96359424d8221065e35ea00bc029006601342c780290066208c00b8009002a00a401982d3021a1aca019c06b0f121f0c00b8009002a0b4c01e8009002a0b4c014803308d212d40358e570afe005c63d40338f86005c004801505a600cc01ec5a7006f14f400640338012005400b82d30a5e0a8c643824b0c4a25ea00bc029192600a424d82fb0052126c01084b51242025c00480150aea0b4c2bb8f0104b608fc3e18e9501d2166c2ca84e30532138400b85f10bf2085c2d3829f00b614dc642824b109a336a014c0090865006e306851c802f197c24d84b51d2a35cc34784bd02721422004c70b001211dc00b82d3007a12ac00d8251005200cc25c87ab1a3a22540c981cd02f6140c0438dd08067030452940298d66006e00b803d005201740198181095611dc25c87ab1a3a22540c9833d023a006c1258243006e0e4422f85571072130c0f38e070a42015c0f887071b521e2202bc4ab08ee12e43d58d1d1d163092019c017007a002416980290ea612ac23b84b90f56006c02a87af0d16091c1258391107200dc22f809105a6115403d855900fa00cc37a87d30b1a015a03ec4771a4501ee23b801b048e092c0608391107200dc22f8655175e0c7c02b405d802e00f401484ab08ee12e43d58d1d112a064c00d824b0486030401b839108be155c02e807b08e22a845518c851d16165c3c48593184216dc01181730cfe166203dce4919b101767248b8c80af165c491403d8012005c169803d0106059a01ec057007a00a400b800905a6020c5f5805d0302130c1058e31110e165c3c4888f117a014c49284a7006e11dc25c86fd0f5e155c345855500f6217c1218d9e807b11dc01b8017001200f41698083181614f45af405d806e11dc4394057802e00241698083008f14dc5f3403d801200f400b4029801217f4254802900fa015c169808301160174128808f05620284250804702f6374420080af003a09d444881930f320b2c05c87710f9e233c58881c9118d017604580570052023c05084a10302011c485869f00ba012c307827501761bca02ec057011616fc05080470052381c261831b00fa14f459240478142015c047808b00fa00a422a805d018a39d40238b0a818b031402b808b00fa11540238b0680bb015c00482d3010601f41cf805c818b015c1be808a814301f435f408f80ae0b4c004808300fa2bea045c0c500fb00a4254800908ee00dc00b8e9305a61eb40418d310cee130c03e82510116043c250808f02f62aec057869f04ea1bca047c029002e0b4c0048083011616fc23b8e930f5615f422a8a15176d) (ReplayFast.packedGroup 6 0x12c14d8b1d01fa012c14d8e750012005c0c8808b017606f42bc826b023a2104044401b854a13ac1528583003501061a8835d00da0a3a017c6d3009d004e2df887e800f00ac003802f0082036c2d080791b1e05cc0c880130086132419380fd0336158c1824079805e01040038c910149001e003814a802700bc020800700b23bec0a540078026001c29c8076800f13d4003807d099205c2003c041005e001c21b80a4800f001c03e84f50b8a1d3432680fc802700bc0208155014a010401780db12e2064403e84b101220112003c02f0082001c22a80a4800f050c0aa81a500b20644355847d0026001c039c32703820d8a022c4f508aa16fc022402f805e010629d808e805f01cc0a5800b005e0154060402f80fa02ec15888b501fa02ec03e8d2d0e42002c017819102e6364c0dc80590eb601fc060824b192601040524073805e064405d807d133601be07787d4808b120407c402f805e02ec03e82b1116a03f2017c07900de02ec05980450296002c05984a3053a1a7419d8073005e13d4005807d010a1c84098408580fa12c404885af010a016406080a50496015445681bf08aa229439180f70dee07fc76a4085874a0292022c045027d01e603780b3037601e40a5804582f201140738eb480f306ec03e80bb0462203c3908745037608c427a88bb01f901be05d806f09ea09ec03e84b101222c5c0e587d51b86155c68980a480df016405d806f0016037c27a80a500fa0394060406f811e01bc05d816500fa0ac400480b3059613d40cc831d01fa05e441d406f817601f415888b480b7073c073402b805600f2027c05505621c9a01dc175017500ae01c802b011d00e62a080a0805700ac01c80a1056e052a01cc07d00720b44050403980fa00ac042871b0ef20644050803900760a1c379869f134202e201cc07d014200ac03c84b1010a1c4c68e88950326064402d87170e5e16fc01c8055110a0164027886305b202e2027c275124a00e405d8101033e11a4027857f04ca3a4426184cf035e0c8c0a3810b01da03f202dc16d00dd00ae015807d001201e402a80710072026c059805b013a038c312800d013e221416881910f0e1b4c062893501f61b7204fc0090c4a00340f5813a813b00ac0e3405b805602940e3807d00f200e404f8e450e26347445686c1027500ae02d80a5017201e43c3807d0056055c71f87131a3a22b40628623058e0362015c49f00fa12c4004807902be05dc0fd80f31216064435e86b70fee05ac72f81931c9e14b40158675020502167228039013a01be037815680fb00240454079818221e400540638016049a023c19102960a2401e403182b6060c028818e8047033c728400980f200c40048023010a03f43c380c0806300c4011855300c500c6004807d00f2008c0a8800b02ba3a2c39087450336093c02380ed06fe22fc3058191045e05344d086bb006220a203ec117004501e602d8023001201be78280b88013023c29d80091ba60664257802302c2397c4be8086801301bc011807900fa002408280ab01a23022055c095093a01342898e2709ae12cc45e88d9106a141468940098012073439087450a76078a004c02300e202cc1ec81910a76008c71384c3025a047c0b180b51e0e00240b7407d82b614ec117407980de374c03e853b010d01be01185530079008e01080a50296008c031c0b900b714e4050402383ba018c02d806f05021e1c192819301fa393c011878880df07740318055022a023a02dc925013601c405580790ea604d43c384b30b2e1e240628e67004601bc0bb8e4f0776064c097832503da016c6ac40ab80aa1e1c08a8c0901ae0442031c1dd03ca00f416980ab030212840568789003202c413a81b103f203f415080631d1506c607e837f03a502b671d878881570b4c059807101ce25e425080b3015637440568185046206c41f081b511b5079649281dd017600f406b878901fa00641bf83830321078e6e680dc83bb374c06041db82d2296a0ecc2d300160302042c0850015075e43380c081330264281849683ab0a0401e407b832239d403d41d380b2074673a8190806f109401b40ef8f4603ba0e7c2650c4615e431783170526210451e82150e0e080a0b7c909000501060b7804080230a0c008403b80762052051c3730145069e12981a680d30d3c034404180821862008c0390021072e258861c83931fdc36b86950a3905d6140814a828f141c0a3417188aa12c404885bf039104c645680c0813f05c40ba8137013e04c20e4c77d1bb5071e0a58079014907160bd8191032a0ec20dfc03500aa092c6b7419589420ce433086671575054e4a38941074e24fa01bc39f037606540a98037089201220dec425032a054c392880e805306540768028801300241dc41b980120caa0dac00907a106a60048314834b00240da41a1801209520cfc0091dd906760048ad0831f00245d2418380122e8a0bac009159105c60048ac482cf0024637415d80122bba0adc00916e905460048b668297002466841498012340209fc00918d904ee0048ce88273002467541378012339a09ac009156904c60048cf8825b0024563412b801233ba094c00919e1049e0048b428247002467d411b8012340a088c00918c1043e0048c70820b0024635410180122a7207fc009186103f60048c1e81eb002461d40e18012))) (q (q (ReplayFast.packedGroup 6 0x12d407987c30b36016c02080131c56033c001803f0c460aec0214003800e000c49287c30b3601ac25a805b051e1a0400b86dd006200cc0ef4031800e004c71580cf124a1f0c00b81010b2a1acc07986230b3e00c475780a5008a1a7c0b480471cfa1c6c3bc854102ce1bcc09f4045800e005c0098e2b019e188c17e8063100e24943e1859b00d612d402d828f0d021b7435981010dbe011c02280f08027001c00189250f8604042ca86b301e6076c0094045865a01940294013800e24943e1859b00d612d402d828f0d02000c0098033870a13c2009c03b000e005c49286b301e61f0c2cd806b096a016c1478681020201040258033007e1b7400981de8067001c0678318802700ec00389250d6603cc3e1859b00d612d402d828f0d02005c080804100960aac2cf82e705e23abc02280a5006200fc019871b0fca15040b38013027d00fe003810f00a2046a001c03b000e24943e1859b00d612d402d828f0d02005c08080411a1a1b7474a85950d6603cc06980c10986134c15284e509aa01541ef803100be04cc031800305ce0bc403281910342011c01f851b02821b7c0a9811f021d000e01d80070d66005c25a80f30f86166c02d8925008201ac14784c309a63a5427284d500aa04042ca83df00be018c1528e2b05fa000c032c17d07261aec1f940038076001c49287c30b3601ac25a805b051e1a0400b81010082343474a84e50d6603cc26184d309aa01542ca83df00be018c1c48323014a00c406980c103220684019871b0e2e1de439780470006047c08781670c8204fa031c00705de0c0c715405f800e029401886810202249468680d30182010c61c855702121e6c38e81f50065016e0038925069a0af435c405180a2052202ac007019e008c0404053800e03cc44587c28057001c06787c7051a120c063802a808709a411d403f91a601d4466403b812e001a019ce89032100ae090830e805300ec014401f80a6001c01584210016007c251825f011e03f405d8425029d00ae021808f00b2007c6498053064e00fc05280fd02b203b401980b909ee132401583628067014c00f80fd1926001c066881d03023a144338e010032030405d824b014209d40768159007e0c9c10e84270bda041c18280330e561dcc68d82db116236b2021c053003e058c07e803901da002c0cb872b1a3636ba00fc01f000e224c359401f80a60e7c0518053073e05ec6c985030a4a001c4498c93035a09d400f8d9b0bda007410e81b5089e3744087804300ed014e02a80530c8618d432386450c7a02541ef8057896a001a029c0070946025402a8191053a3a0c0928e75030a1b0c00e8057091612341e1805305c5015e02a8191053a3a0c00c8007030a39d40fd81910d86015c472805b07ea0fcc333837b066d016e775839d0826032202bc1910d860b8a02ac191000e1f2c3594053892e02fc0a2404f90460292005c00b0181012e15d82c90c46241a022c4a11c2100e62a080768017001c069800b001100be21680a080571aa4050402980a607540c140178fda001e003808c801b12b40224007800e002601c808e800f00ac003802903ae0024006886b016d00362a9805e801300ac003802903ae015400680170012115401781390fd20312017c02b00520034368819101fa005c22a84af0012066c0ac8abd0b7e022a003c00d0056005c004800705a6002c0178123010e037427e80e500cd00be00b800d005612840c0802f0aa607643bd804f01c203fc73a80e5032213cc6fe804a809f005c3bd802b09fa0dfc072807a805f005c00482d3001a00ac03180f51d161c841bf86770b5e064473a805704f60c342a98128801b00ac00b80090ba2016c036800b0c4a02ec006802f0942382448584c30d3e022c005802f002e16fc369833f009e012c0e88064805f005c0048007005d01b6015813d0051016e00b80090ba2001c02d8625001a01b402f8f05026d01b6003805b0016005c004806d005f048c04385bf005d01b678280a480cf005c003808702561dec218405b827a10dc095404b802e002413f808b002e01bc379404982b2115455e404382c60c9c4ad80a7131900de24885c70b92178c5694027949a1adc2f38637054a221a00bc02b002e009c0a54029800e02e2013c007017200a425181f9004e0644361829d03f6148c28082e30c19009e004808b004e02ec01b886704ee18e4060403380fe03f401f8032806f023c0148027001207e405981bb0356064401b81ad032a09d40218139084a0c9c0334043816606ec0d5819100120b2c0d4844f036a058c02440378166009c0dd81ab006e0642014c029030a06440bd8027006f02cc00482cb011606a405d80fd04ee00da014c181011d009e700808f1c02372c059802700b600240938035023e046c02181f903220c9c0b18429005203d40ca81c50312256a021c009029a06140bd819101ea0c9c2148028804f12c46e5806d004e05ec03c40278962372c01380a300f1009e2518295015e009c05981f9096238046e586c300860c0c1fb804b00f303046e380fc80db1c8403f806d1b96028c0c880c1032e03f2036c0b300b7188c021404b87ba224426a8799066d010e1c1801d030a38040d380bd06ca0d7c0db8890802f01640a5802b000e02e46c98d450536025400480b30302005c038805a802f364c0c0808f0182) (ReplayFast.packedGroup 5 0x9c00d40019e06007c01e80250016004428180130322055c13e87110e26346c279848b014a000407080391a7a005c006805c8027001c4928118800f007c00580110a06146428b8013154e00cc0034013803e00f40088503091606440c38025014201841558017008100360c98077001a008a008c49f000a249401b8057005900360028021093e015c02a8925006e011c2d2859500a229340f0800c800b004c050400182d61c4438b872f0d161c6c3af832704960004002801108b615a200ac04b014a0054411803b011d00560a5804b014a1274026802f007e013c005802508ce155c00a8058809f047c005403f8096013a017c02f0049000e001804b0296009413d804f00b100ce03880328037127c00d401584960052013c49f004d00de24380368077324c0294029806200fa00ac27b002a0b82001c0030051009e01d8026800f03ac00340558076085a029c003021a001a028c03b0c6d012e0038003010501261b68006808f1f0c003404580761a3a021c03b1c65010634b8006807f00ec39640359a72001a019c00301d100c625b8006805b00ec24b402b80061892012c0030175008e0618006802f01ac0034015806a1dcc3ba875b0419003e1b2835f0365003600686eb0dca1bc44f1400d801a1ba437789f2801b277c37089e080130a8c001c0070012070c003800901aa1fac0c9808b001a000c0ab80fd01da36b43a587450fca1ef400384ad000603f427e80d50fd6064c71582ab00d612d405086d30c0e360429a400d802e003c006803d002a052c0118059000e000c0c580a50ac2023c07e80250171008e02c800301fa001c0118191019e052c06980c10c42023c04581970b7e1ccc3bc8e2b005a0b9c4a980a4802b005c0a58007002e003401e8015001e000c0158133032600fa015c007019e255469f4015800e008c019881c801b005c01e8031000e033c3e3848300d20a347918015124a000c2068191020220ac0a580b901fa024c052800d0115003e0038925007a00c40078921000e033c3e3848300d20a34063825d06a2111c015400f800603f40038017007a00c4020881d015206440a580cf01a6030400788af029a02e427a86ab00b200d40768072801f001c00b803d0062010440e80a90296029405c8191001e0162020c0070062033c4928003003201340198e51088a05fc148830b061e387424180c3032600fc0ce8112807f03f402c80a50eae02e2019c14b000e033c3f581930322006471c804d0006022c07e80a50b7e12b40244031800e033c00184b500d2249403580ca802f007c01e4003800e068c00140139e060872001c0070076005c08086b3124a)) (q (ReplayFast.packedGroup 2 0x2c0038001002a00cc001804b014a134c24c803105863abc004856b0af6119400c8035004623d4492860900860264007885e800f001449284d3093200c40008eaf0ad615ec0c6826f10be00a4022865c800b02940258001820200040038005124a00dc17f40078002001c008850109160014492803700a2) (ReplayFast.packedGroup 1 0x28435a80050932002c0068001000e02840158003002a134c17d800908ca23d400e80330092055c0e48957136a0784374899e801b000400a803c800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23990 : (runProg 6 (evenMask 217) (s23990,get4 s23990 0) p23990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h38 h47 h48 h52 h56 h74 h85 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s23990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z894,Z5959,Z894,Z894⟩,⟨(R u27 Z1560 27),(R (R Z7151 u104 104) u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2827 u56 56)⟩,⟨⟨Z184,Z4426,Z184,Z184⟩,⟨Z1111,Z6379,Z1111,Z1111⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7491 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u10 Z475 10),(R Z4823 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1245,Z6745,Z1245,Z1245⟩,⟨(R u101 Z2310 101),(R (R Z7816 u104 104) u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3335⟩,⟨⟨Z712,(R Z5381 u100 100),Z712,Z712⟩,⟨(R u91 Z1424 91),(R Z6951 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2584,Z3589⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4038 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z929,(R (R Z6051 u21 21) u85 85),Z929,Z929⟩,⟨Z1608,(R (R Z7326 u21 21) u85 85),Z1608,Z1608⟩,(R u116 Z2892 116)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4538 u56 56),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1143 u85 85),(R (R Z6426 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1940 101),(R (R Z7545 u104 104) u128 128),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z3160⟩,⟨⟨(R u10 Z579 10),(R Z4858 u8 8),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6798 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2378 u112 112),Z3384⟩,⟨⟨Z751,Z5461,Z751,Z751⟩,⟨Z1501,(R Z7010 u104 104),Z1501,Z1501⟩,(R u116 Z2675 116),Z3663⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4146,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z985,(R (R Z6244 u21 21) u85 85),Z985,Z985⟩,⟨Z1643,(R Z7387 u128 128),Z1643,Z1643⟩,(R u121 Z2937 121)⟩,⟨⟨Z347,Z4726,Z347,Z347⟩,⟨Z1184,Z6527,Z1184,Z1184⟩,⟨(R Z2112 u97 97),(R (R Z7586 u21 21) u85 85),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3203⟩,⟨⟨Z647,Z4955,Z647,Z647⟩,⟨(R u27 Z1368 27),(R Z6860 u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R u48 (R u47 Z2445 47) 48),Z3439⟩,⟨⟨(R u48 Z781 48),(R Z5550 u100 100),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨Z1522,Z7066,Z1522,Z1522⟩,(R u37 Z2712 37),Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4290,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1026,Z6308,Z1026,Z1026⟩,⟨(R Z1737 u38 38),(R Z7426 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z401 u104 104),(R Z4784 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6672 u128 128),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R (R (R Z7632 u21 21) u85 85) u128 128),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R u48 Z3267 48)⟩,⟨⟨(R u10 Z682 10),(R Z5134 u56 56),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1390 91),Z6917,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2560,Z3508⟩,⟨⟨Z817,Z5751,Z817,Z817⟩,⟨Z1540,(R (R Z7096 u21 21) u85 85),Z1540,Z1540⟩,(R (R Z2779 u38 38) u56 56),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z904,(R (R Z5978 u21 21) u85 85),Z904,Z904⟩,⟨(R u91 Z1580 91),(R (R Z7294 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2836⟩,⟨⟨(R Z191 u100 100),Z4458,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1115,(R Z6399 u128 128),Z1115,Z1115⟩,⟨(R u101 Z1893 101),(R (R Z7499 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u10 Z482 10),(R Z4832 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1250,(R (R Z6766 u21 21) u85 85),Z1250,Z1250⟩,(R Z2325 u111 111),Z3347⟩,⟨⟨(R Z719 u74 74),Z5420,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1446,(R (R Z6961 u21 21) u85 85),Z1446,Z1446⟩,Z2592,Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z933,Z6077,Z933,Z933⟩,⟨Z1622,Z7333,Z1622,Z1622⟩,(R u57 Z2916 57)⟩,⟨⟨Z294,(R (R Z4574 u56 56) u100 100),Z294,Z294⟩,⟨Z1147,(R (R Z6441 u21 21) u85 85),Z1147,Z1147⟩,⟨(R u37 Z1961 37),(R Z7565 u128 128),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3174⟩,⟨⟨(R u108 Z600 108),(R (R Z4867 u8 8) u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1329,(R (R Z6807 u21 21) u85 85),Z1329,Z1329⟩,(R u48 (R u47 Z2385 47) 48),Z3390⟩,⟨⟨Z758,(R (R Z5469 u56 56) u100 100),Z758,Z758⟩,⟨Z1505,Z7024,Z1505,Z1505⟩,(R u116 Z2682 116),Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4182,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1000,Z6249,Z1000,Z1000⟩,⟨Z1653,(R Z7403 u104 104),Z1653,Z1653⟩,(R u121 Z2943 121)⟩,⟨⟨Z352,(R (R Z4741 u8 8) u100 100),Z352,Z352⟩,⟨(R Z1196 u85 85),(R Z6607 u104 104),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u10 Z2135 10),(R (R Z7594 u21 21) u85 85),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R Z3207 u128 128)⟩,⟨⟨Z669,(R Z5020 u100 100),Z669,Z669⟩,⟨(R u27 Z1377 27),(R Z6873 u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u48 Z2455 48),Z3446⟩,⟨⟨Z789,(R Z5604 u56 56),Z789,Z789⟩,⟨Z1527,Z7071,Z1527,Z1527⟩,(R u101 Z2734 101),Z3782⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4318,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1030 116),(R Z6345 u128 128),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1762 u97 97) u100 100),Z7438,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z405 u104 104),(R (R Z4795 u8 8) u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1232,Z6715,Z1232,Z1232⟩,⟨(R u108 Z2265 108),(R Z7664 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u48 Z3274 48)⟩,⟨⟨Z686,Z5171,Z686,Z686⟩,⟨Z1394,Z6926,Z1394,Z1394⟩,(R u116 Z2568 116),Z3514⟩,⟨⟨(R Z827 u112 112),(R Z5778 u100 100),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1544,(R (R Z7104 u21 21) u85 85),Z1544,Z1544⟩,Z2790,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3998 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,Z6008,Z909,Z909⟩,⟨(R u91 Z1590 91),Z7309,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2853⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4498 u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1135,(R (R Z6407 u21 21) u85 85),Z1135,Z1135⟩,⟨(R u101 Z1901 101),(R Z7514 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z522 27),(R Z4838 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1254,Z6779,Z1254,Z1254⟩,(R u48 Z2342 48),Z3359⟩,⟨⟨(R Z723 u74 74),(R Z5439 u56 56),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1476,(R (R Z6969 u21 21) u85 85),Z1476,Z1476⟩,(R (R Z2618 u35 35) u52 52),Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4106 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z941 27),Z6106,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1628,(R Z7354 u104 104),Z1628,Z1628⟩,(R u57 Z2929 57)⟩,⟨⟨Z298,Z4642,Z298,Z298⟩,⟨Z1158,(R Z6461 u104 104),Z1158,Z1158⟩,⟨(R u37 Z1974 37),(R (R Z7572 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3182⟩,⟨⟨(R u108 Z611 108),(R (R Z4898 u8 8) u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1354 u74 74),(R (R Z6815 u21 21) u85 85),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u48 (R u47 Z2392 47) 48),Z3417⟩,⟨⟨(R Z772 u111 111),(R Z5477 u56 56),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1511,(R Z7035 u128 128),Z1511,Z1511⟩,(R u116 Z2691 116),Z3694⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4242,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1013 u52 52),Z6293,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1657 u128 128),(R (R Z7411 u21 21) u85 85),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u57 Z2950 57)⟩,⟨⟨Z384,(R Z4755 u8 8),Z384,Z384⟩,⟨(R Z1200 u85 85),(R Z6620 u104 104),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2148,(R (R (R Z7609 u21 21) u85 85) u104 104),Z2148,Z2148⟩,Z3211⟩,⟨⟨Z673,(R Z5069 u56 56),Z673,Z673⟩,⟨(R u91 Z1381 91),Z6886,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2516 121),Z3471⟩,⟨⟨(R Z798 u8 8),(R Z5671 u100 100),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1532,Z7080,Z1532,Z1532⟩,Z2753,Z3789⟩⟩,⟨⟨⟨Z141,Z4358,Z141,Z141⟩,⟨(R u116 Z1035 116),Z6354,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R Z7467 u104 104) u128 128),(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z447 65),(R Z4802 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1237,Z6725,Z1237,Z1237⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),(R Z7746 u104 104),(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,(R u48 Z3283 48)⟩,⟨⟨Z691,(R Z5212 u100 100),Z691,Z691⟩,⟨(R u27 Z1399 27),(R (R Z6933 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2574,Z3545⟩,⟨⟨(R Z852 u21 21),(R Z5870 u56 56),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1548,Z7112,Z1548,Z1548⟩,Z2800,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4026 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,Z6046,Z921,Z921⟩,⟨(R u91 Z1597 91),(R (R Z7320 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2857⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4518,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1139,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1139,Z1139⟩,⟨(R u101 Z1936 101),Z7525,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4849 u8 8) u100 100),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6790,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2365,Z3376⟩,⟨⟨(R u47 Z733 47),(R Z5450 u56 56),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1496,Z6990,Z1496,Z1496⟩,(R u116 Z2627 116),Z3639⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4130,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u91 Z967 91),Z6125,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1632,(R Z7374 u104 104),Z1632,Z1632⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z323 u8 8),(R Z4710 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1180,Z6482,Z1180,Z1180⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z7578 u21 21) u85 85),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,Z3193⟩,⟨⟨Z639,(R Z4911 u100 100),Z639,Z639⟩,⟨(R Z1358 u74 74),Z6823,(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u48 (R u47 Z2438 47) 48),Z3433⟩,⟨⟨(R Z776 u111 111),Z5507,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1515,Z7056,Z1515,Z1515⟩,(R u116 (R Z2698 u100 100) 116),Z3749⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4262,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1018,(R (R Z6300 u21 21) u85 85),Z1018,Z1018⟩,⟨Z1712,(R (R Z7417 u21 21) u85 85),Z1712,Z1712⟩,(R u121 Z2973 121)⟩,⟨⟨Z391,(R Z4770 u8 8),Z391,Z391⟩,⟨Z1212,(R (R Z6627 u104 104) u128 128),Z1212,Z1212⟩,⟨Z2160,(R (R Z7621 u21 21) u85 85),Z2160,Z2160⟩,(R Z3259 u128 128)⟩,⟨⟨(R u10 Z677 10),Z5104,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1385 91),(R Z6893 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2547,Z3486⟩,⟨⟨Z808,(R Z5747 u56 56),Z808,Z808⟩,⟨Z1536,(R Z7087 u104 104),Z1536,Z1536⟩,(R (R Z2774 u38 38) u56 56),Z3813⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4406 u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1107,(R Z6369 u104 104),Z1107,Z1107⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7487 u128 128),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u10 Z463 10),(R Z4815 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1241,Z6733,Z1241,Z1241⟩,⟨(R u47 (R u37 Z2287 37) 47),(R Z7805 u104 104),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3322⟩,⟨⟨Z705,(R Z5317 u100 100),Z705,Z705⟩,⟨(R u27 Z1403 27),Z6944,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u116 Z2580 116),Z3564⟩,⟨⟨Z883,(R (R Z5902 u21 21) u85 85),Z883,Z883⟩,⟨Z1553,(R Z7136 u128 128),Z1553,Z1553⟩,Z2804,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z896,Z5969,Z896,Z896⟩,⟨(R u27 Z1564 27),Z7161,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2829 u56 56)⟩,⟨⟨Z188,Z4446,Z188,Z188⟩,⟨Z1112,Z6390,Z1112,Z1112⟩,⟨(R u101 Z1889 101),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u10 Z478 10),(R Z4826 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1247,Z6746,Z1247,Z1247⟩,⟨(R u101 Z2311 101),(R (R Z7817 u104 104) u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3337⟩,⟨⟨Z713,(R Z5414 u56 56),Z713,Z713⟩,⟨(R u91 Z1425 91),Z6953,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2585,Z3593⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4042 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z930,(R (R Z6052 u21 21) u85 85),Z930,Z930⟩,⟨Z1615,(R (R Z7329 u21 21) u85 85),Z1615,Z1615⟩,(R u116 Z2898 116)⟩,⟨⟨(R Z272 u38 38),Z4542,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1144 u85 85),(R (R Z6428 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1941 101),Z7554,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z3167⟩,⟨⟨(R Z590 u44 44),(R (R Z4863 u8 8) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1307,Z6800,Z1307,Z1307⟩,(R Z2379 u112 112),Z3385⟩,⟨⟨Z752,Z5462,Z752,Z752⟩,⟨Z1502,(R Z7013 u104 104),Z1502,Z1502⟩,(R u116 Z2677 116),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4174 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,Z6245,Z989,Z989⟩,⟨Z1644,(R Z7396 u128 128),Z1644,Z1644⟩,(R u121 Z2939 121)⟩,⟨⟨Z348,Z4730,Z348,Z348⟩,⟨Z1193,(R Z6565 u128 128),Z1193,Z1193⟩,⟨Z2117,(R (R (R Z7587 u21 21) u85 85) u128 128),Z2117,Z2117⟩,Z3204⟩,⟨⟨Z665,(R Z4956 u100 100),Z665,Z665⟩,⟨(R u27 Z1369 27),(R Z6861 u104 104),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u48 Z2449 48),Z3441⟩,⟨⟨Z783,(R Z5583 u56 56),Z783,Z783⟩,⟨Z1523,(R Z7067 u128 128),Z1523,Z1523⟩,(R u37 Z2714 37),Z3775⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4298 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1027,(R Z6317 u104 104),Z1027,Z1027⟩,⟨(R (R Z1759 u97 97) u100 100),Z7428,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z402 u104 104),(R Z4785 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1228,(R Z6710 u128 128),Z1228,Z1228⟩,⟨(R u108 Z2252 108),(R Z7644 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3268⟩,⟨⟨(R u10 Z683 10),(R Z5138 u100 100),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1391 91),(R (R Z6919 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2562 u52 52),Z3509⟩,⟨⟨Z820,Z5752,Z820,Z820⟩,⟨Z1541,(R (R Z7097 u21 21) u85 85),Z1541,Z1541⟩,Z2781,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z905,(R (R Z5980 u21 21) u85 85),Z905,Z905⟩,⟨(R u91 Z1584 91),Z7295,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2837⟩,⟨⟨(R Z192 u100 100),Z4462,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1132,(R (R Z6401 u21 21) u85 85),Z1132,Z1132⟩,⟨(R u101 Z1895 101),(R (R (R Z7500 u21 21) u85 85) u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z484 10),(R Z4833 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1251,Z6768,Z1251,Z1251⟩,Z2329,Z3351⟩,⟨⟨(R Z720 u74 74),Z5431,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1450,(R (R (R Z6963 u21 21) u85 85) u104 104),Z1450,Z1450⟩,Z2594,Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,Z6078,Z934,Z934⟩,⟨Z1624,(R Z7335 u104 104),Z1624,Z1624⟩,(R u57 Z2918 57)⟩,⟨⟨Z295,(R Z4586 u100 100),Z295,Z295⟩,⟨Z1148,(R (R Z6442 u21 21) u85 85),Z1148,Z1148⟩,⟨(R u37 Z1962 37),(R Z7566 u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3178⟩,⟨⟨Z608,(R (R Z4872 u8 8) u56 56),Z608,Z608⟩,⟨Z1344,(R (R Z6808 u21 21) u85 85),Z1344,Z1344⟩,(R u48 (R u47 Z2386 47) 48),Z3412⟩,⟨⟨Z761,(R Z5470 u100 100),Z761,Z761⟩,⟨Z1506,Z7025,Z1506,Z1506⟩,(R u116 Z2684 116),Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4186,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1001,(R Z6262 u104 104),Z1001,Z1001⟩,⟨(R Z1654 u128 128),Z7405,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2945 121)⟩,⟨⟨Z380,(R (R Z4747 u8 8) u56 56),Z380,Z380⟩,⟨(R Z1197 u85 85),(R Z6617 u104 104),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u10 Z2137 10),(R (R Z7595 u21 21) u85 85),(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R Z3208 u128 128)⟩,⟨⟨Z670,(R Z5053 u56 56),Z670,Z670⟩,⟨(R u91 Z1378 91),(R Z6882 u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u57 Z2490 57),Z3447⟩,⟨⟨(R u48 Z790 48),(R Z5616 u100 100),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨Z1528,(R Z7074 u104 104),Z1528,Z1528⟩,(R u101 Z2738 101),Z3784⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4326,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u116 Z1031 116),(R Z6347 u128 128),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1763 u97 97),(R Z7462 u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z406,(R Z4799 u8 8),Z406,Z406⟩,⟨Z1233,Z6716,Z1233,Z1233⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),(R Z7665 u104 104),(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,(R u48 Z3276 48)⟩,⟨⟨(R u10 Z688 10),(R Z5188 u56 56),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1395 27),Z6930,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u116 Z2570 116),Z3515⟩,⟨⟨(R Z828 u112 112),(R (R Z5785 u56 56) u100 100),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1545,(R (R Z7105 u21 21) u85 85),Z1545,Z1545⟩,Z2792,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4002 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z910,Z6038,Z910,Z910⟩,⟨(R u91 Z1591 91),(R Z7312 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2854⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4502,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1136,(R (R Z6408 u21 21) u85 85),Z1136,Z1136⟩,⟨(R u101 Z1902 101),Z7516,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z541 91),(R Z4843 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6780 u21 21) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u48 Z2345 48),Z3372⟩,⟨⟨Z724,Z5441,Z724,Z724⟩,⟨Z1483,(R (R (R Z6970 u21 21) u85 85) u128 128),Z1483,Z1483⟩,(R u116 Z2621 116),Z3633⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4114,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u27 Z945 27),Z6108,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1629,Z7359,Z1629,Z1629⟩,(R u121 Z2930 121)⟩,⟨⟨Z300,(R Z4678 u56 56),Z300,Z300⟩,⟨Z1167,(R Z6462 u104 104),Z1167,Z1167⟩,⟨(R u101 (R u99 Z1996 99) 101),(R (R Z7575 u21 21) u85 85),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,Z3183⟩,⟨⟨(R Z612 u74 74),(R (R Z4899 u8 8) u56 56),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1355,(R (R Z6816 u21 21) u85 85),Z1355,Z1355⟩,(R u47 Z2398 47),Z3418⟩,⟨⟨(R Z773 u111 111),(R Z5504 u56 56),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1512,(R Z7036 u128 128),Z1512,Z1512⟩,(R u116 (R Z2694 u100 100) 116),Z3696⟩⟩,⟨⟨⟨Z88,Z4246,Z88,Z88⟩,⟨(R Z1014 u52 52),(R (R Z6297 u21 21) u85 85),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1658 u128 128),(R (R Z7412 u21 21) u85 85),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u57 Z2951 57)⟩,⟨⟨Z385,(R (R Z4758 u8 8) u100 100),Z385,Z385⟩,⟨Z1201,(R Z6622 u104 104),Z1201,Z1201⟩,⟨(R u108 Z2154 108),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u47 Z3219 47)⟩,⟨⟨Z674,Z5072,Z674,Z674⟩,⟨(R u91 Z1382 91),Z6887,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u121 Z2529 121),Z3472⟩,⟨⟨Z804,(R Z5704 u56 56),Z804,Z804⟩,⟨Z1533,(R Z7081 u128 128),Z1533,Z1533⟩,Z2758,Z3792⟩⟩,⟨⟨⟨Z149,Z4362,Z149,Z149⟩,⟨Z1036,Z6357,Z1036,Z1036⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),Z7476,(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4803 u8 8) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1238,Z6728,Z1238,Z1238⟩,⟨Z2276,(R (R Z7747 u104 104) u128 128),Z2276,Z2276⟩,Z3317⟩,⟨⟨Z699,(R Z5218 u56 56),Z699,Z699⟩,⟨(R u27 Z1400 27),Z6934,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2577,Z3546⟩,⟨⟨(R u65 Z859 65),Z5872,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1550,Z7126,Z1550,Z1550⟩,Z2801,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4030 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z6048,Z922,Z922⟩,⟨(R u91 Z1598 91),(R (R Z7321 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2858⟩,⟨⟨Z247,Z4522,Z247,Z247⟩,⟨Z1140,(R (R (R Z6419 u21 21) u85 85) u104 104),Z1140,Z1140⟩,⟨(R u101 Z1937 101),(R Z7540 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4855 u8 8) u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6791,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2374,Z3378⟩,⟨⟨(R u47 Z739 47),Z5452,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R Z1498 u85 85),(R Z6993 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u116 (R u99 Z2630 99) 116),Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4135,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),(R Z6167 u128 128),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1634,(R Z7375 u104 104),Z1634,Z1634⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z324 u8 8),(R Z4714 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1181,Z6509,Z1181,Z1181⟩,⟨(R u57 Z2070 57),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3194⟩,⟨⟨Z640,(R Z4917 u56 56),Z640,Z640⟩,⟨(R u27 Z1362 27),Z6833,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u48 (R u47 Z2439 47) 48),Z3434⟩,⟨⟨Z777,Z5508,Z777,Z777⟩,⟨Z1516,Z7058,Z1516,Z1516⟩,(R u116 (R Z2699 u100 100) 116),Z3750⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4266,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1019 116),Z6301,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1726,(R (R Z7420 u21 21) u85 85),Z1726,Z1726⟩,(R u121 Z2976 121)⟩,⟨⟨Z393,(R Z4773 u8 8),Z393,Z393⟩,⟨(R Z1223 u56 56),(R Z6669 u128 128),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2168 u74 74),(R (R (R Z7622 u21 21) u85 85) u128 128),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u10 Z678 10),Z5116,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1387 91),Z6895,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2548,Z3489⟩,⟨⟨Z811,(R Z5748 u56 56),Z811,Z811⟩,⟨Z1537,Z7089,Z1537,Z1537⟩,(R (R Z2776 u38 38) u56 56),Z3816⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4410,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1108,(R Z6370 u104 104),Z1108,Z1108⟩,⟨(R u37 Z1880 37),(R Z7488 u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u10 Z466 10),(R Z4820 u8 8),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1242,(R (R Z6735 u21 21) u85 85),Z1242,Z1242⟩,⟨(R u47 (R u37 Z2290 37) 47),(R Z7806 u104 104),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3327⟩,⟨⟨Z706,(R Z5323 u56 56),Z706,Z706⟩,⟨(R u91 Z1421 91),(R Z6945 u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 Z2581 116),Z3572⟩,⟨⟨Z884,Z5930,Z884,Z884⟩,⟨(R u27 Z1554 27),(R Z7146 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2805,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z5970,Z898,Z898⟩,⟨(R u27 Z1570 27),(R Z7162 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2830 u56 56)⟩,⟨⟨(R Z189 u100 100),Z4450,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1113,Z6395,Z1113,Z1113⟩,⟨(R u101 Z1891 101),(R (R Z7495 u21 21) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u10 Z480 10),(R Z4827 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1248,(R Z6747 u128 128),Z1248,Z1248⟩,⟨(R u101 Z2320 101),(R Z7841 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3339⟩,⟨⟨Z717,Z5415,Z717,Z717⟩,⟨(R u91 Z1426 91),(R Z6958 u128 128),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2586,Z3602⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4046 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,(R Z6070 u104 104),Z931,Z931⟩,⟨Z1620,(R (R Z7330 u21 21) u85 85),Z1620,Z1620⟩,(R (R Z2909 u104 104) u128 128)⟩,⟨⟨Z285,Z4546,Z285,Z285⟩,⟨(R Z1145 u85 85),(R (R Z6437 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1958,Z7555,Z1958,Z1958⟩,Z3172⟩,⟨⟨Z596,(R (R (R Z4864 u8 8) u56 56) u100 100),Z596,Z596⟩,⟨(R u10 Z1319 10),(R Z6805 u128 128),(R u10 Z1319 10),(R u10 Z1319 10)⟩,Z2380,Z3386⟩,⟨⟨Z753,Z5463,Z753,Z753⟩,⟨Z1503,(R Z7014 u104 104),Z1503,Z1503⟩,(R u116 Z2678 116),Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4175 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,Z6246,Z990,Z990⟩,⟨Z1646,(R Z7397 u128 128),Z1646,Z1646⟩,(R u121 Z2940 121)⟩,⟨⟨Z349,(R Z4733 u8 8),Z349,Z349⟩,⟨Z1194,(R Z6605 u104 104),Z1194,Z1194⟩,⟨Z2122,(R (R (R Z7589 u21 21) u85 85) u104 104),Z2122,Z2122⟩,(R Z3205 u128 128)⟩,⟨⟨Z666,(R Z4962 u56 56),Z666,Z666⟩,⟨(R u27 Z1372 27),(R (R Z6862 u104 104) u128 128),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u48 Z2450 48),Z3443⟩,⟨⟨(R u48 Z784 48),(R Z5594 u56 56),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨Z1525,Z7068,Z1525,Z1525⟩,(R u101 Z2729 101),Z3776⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4306,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u116 Z1028 116),(R Z6318 u104 104),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1760 u97 97) u100 100),Z7431,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z403 u104 104),(R Z4787 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1230,(R Z6711 u128 128),Z1230,Z1230⟩,⟨(R u108 Z2253 108),Z7646,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u48 Z3270 48)⟩,⟨⟨(R u10 Z684 10),(R Z5144 u56 56),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1392 91),Z6921,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2563 u52 52),Z3510⟩,⟨⟨(R Z825 u112 112),(R Z5755 u100 100),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1542,(R (R (R Z7099 u21 21) u85 85) u104 104),Z1542,Z1542⟩,Z2784,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3986 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z906,(R Z5998 u104 104),Z906,Z906⟩,⟨(R u91 Z1585 91),Z7301,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2839⟩,⟨⟨(R Z193 u100 100),Z4466,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1133,(R (R Z6405 u21 21) u85 85),Z1133,Z1133⟩,⟨(R u101 Z1896 101),(R Z7511 u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z485 10),(R (R Z4834 u8 8) u56 56),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1252,Z6773,Z1252,Z1252⟩,(R u48 Z2332 48),Z3352⟩,⟨⟨Z721,Z5432,Z721,Z721⟩,⟨(R Z1469 u21 21),(R (R Z6965 u21 21) u85 85),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R (R Z2615 u35 35) u52 52),Z3619⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4074,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z935,Z6080,Z935,Z935⟩,⟨Z1626,(R Z7342 u128 128),Z1626,Z1626⟩,(R u57 Z2925 57)⟩,⟨⟨Z296,(R Z4606 u56 56),Z296,Z296⟩,⟨Z1155,(R (R (R Z6445 u21 21) u85 85) u128 128),Z1155,Z1155⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R Z7567 u21 21) u85 85),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,Z3179⟩,⟨⟨(R u108 Z609 108),(R (R Z4890 u8 8) u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1346,(R (R (R Z6810 u21 21) u85 85) u104 104),Z1346,Z1346⟩,(R u48 (R u47 Z2388 47) 48),Z3413⟩,⟨⟨Z764,(R Z5471 u100 100),Z764,Z764⟩,⟨Z1507,(R Z7026 u128 128),Z1507,Z1507⟩,(R u116 Z2686 116),Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4210,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1011 u52 52),(R Z6289 u128 128),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1655 u128 128),Z7409,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u57 Z2947 57)⟩,⟨⟨Z381,(R Z4752 u8 8),Z381,Z381⟩,⟨(R Z1198 u85 85),(R Z6618 u104 104),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2144 108),(R (R (R Z7596 u21 21) u85 85) u128 128),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3209⟩,⟨⟨Z671,Z5059,Z671,Z671⟩,⟨(R u91 Z1379 91),(R Z6883 u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u57 Z2497 57),Z3449⟩,⟨⟨(R u48 Z793 48),(R Z5649 u56 56),(R u48 Z793 48),(R u48 Z793 48)⟩,⟨Z1530,Z7076,Z1530,Z1530⟩,(R u101 Z2740 101),Z3786⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4346,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u116 Z1033 116),(R Z6348 u128 128),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),(R Z7465 u104 104),(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4800 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1235,(R (R Z6718 u21 21) u85 85),Z1235,Z1235⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z7720,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,Z3277⟩,⟨⟨(R u10 Z689 10),(R Z5189 u56 56),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1397 27),(R Z6931 u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u116 Z2571 116),Z3536⟩,⟨⟨(R Z829 u112 112),(R Z5787 u100 100),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1546,(R (R (R Z7106 u21 21) u85 85) u128 128),Z1546,Z1546⟩,Z2794,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4006 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z918,Z6040,Z918,Z918⟩,⟨(R u91 Z1592 91),Z7317,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2855⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4506,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1137,(R (R Z6412 u21 21) u85 85),Z1137,Z1137⟩,⟨(R u101 Z1903 101),Z7520,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4845 u8 8) u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6785 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2354 u38 38),Z3373⟩,⟨⟨Z726,Z5443,Z726,Z726⟩,⟨(R Z1494 u85 85),(R Z6974 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u116 (R u99 Z2623 99) 116),Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4118,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z947 27),Z6113,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1630,(R Z7361 u128 128),Z1630,Z1630⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z321 u8 8),Z4682,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1168,(R Z6464 u104 104),Z1168,Z1168⟩,⟨(R u101 (R u99 Z1997 99) 101),(R (R Z7576 u21 21) u85 85),(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,Z3184⟩,⟨⟨Z621,(R (R Z4900 u8 8) u56 56),Z621,Z621⟩,⟨(R Z1356 u74 74),(R (R (R Z6817 u21 21) u85 85) u128 128),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u47 Z2408 47),Z3420⟩,⟨⟨(R Z774 u111 111),(R Z5505 u56 56),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1513,Z7054,Z1513,Z1513⟩,(R u116 (R Z2696 u100 100) 116),Z3743⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4250,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1015 u52 52),(R (R Z6298 u21 21) u85 85),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7413 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z387,(R (R Z4764 u8 8) u56 56),Z387,Z387⟩,⟨Z1202,(R (R Z6625 u104 104) u128 128),Z1202,Z1202⟩,⟨(R u108 Z2155 108),(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3252⟩,⟨⟨Z675,(R Z5092 u100 100),Z675,Z675⟩,⟨(R u91 Z1383 91),(R (R Z6888 u21 21) u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2537 u97 97),Z3475⟩,⟨⟨Z805,(R (R Z5713 u56 56) u100 100),Z805,Z805⟩,⟨Z1534,(R (R Z7082 u21 21) u85 85),Z1534,Z1534⟩,Z2760,Z3810⟩⟩,⟨⟨⟨Z161,Z4366,Z161,Z161⟩,⟨Z1095,Z6359,Z1095,Z1095⟩,⟨(R u99 (R Z1817 u97 97) 99),Z7477,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z455 u74 74),(R (R Z4809 u8 8) u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1239,Z6729,Z1239,Z1239⟩,⟨(R u47 (R u37 Z2278 37) 47),(R Z7758 u128 128),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,Z3319⟩,⟨⟨Z700,(R (R Z5273 u56 56) u100 100),Z700,Z700⟩,⟨(R u27 Z1401 27),(R Z6938 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 Z2578 116),Z3547⟩,⟨⟨(R u65 Z866 65),Z5890,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1551,Z7131,Z1551,Z1551⟩,Z2802,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4034 u8 8) u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R (R Z6049 u21 21) u85 85),Z924,Z924⟩,⟨Z1603,(R (R Z7322 u21 21) u85 85),Z1603,Z1603⟩,(R u116 Z2886 116)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4530,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1141,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1141,Z1141⟩,⟨(R u101 Z1938 101),(R Z7543 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z3155⟩,⟨⟨Z565,(R Z4856 u8 8),Z565,Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6792 u128 128),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R Z2376 u112 112),Z3380⟩,⟨⟨(R u47 Z742 47),(R Z5454 u100 100),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R Z1499 u85 85),Z6995,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u99 Z2639 99),Z3660⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4138,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z977 91),Z6233,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1635,(R (R Z7376 u104 104) u128 128),Z1635,Z1635⟩,(R u121 Z2935 121)⟩,⟨⟨Z334,(R Z4718 u56 56),Z334,Z334⟩,⟨Z1182,Z6510,Z1182,Z1182⟩,⟨(R u121 Z2093 121),(R (R Z7582 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3201⟩,⟨⟨Z643,Z4946,Z643,Z643⟩,⟨(R u27 Z1363 27),(R Z6840 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u48 (R u47 Z2443 47) 48),Z3436⟩,⟨⟨Z778,(R Z5517 u56 56),Z778,Z778⟩,⟨Z1517,(R Z7060 u104 104),Z1517,Z1517⟩,Z2700,Z3752⟩⟩,⟨⟨⟨(R Z113 u35 35),Z4270,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R u116 Z1022 116),Z6305,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1734 u38 38),(R (R Z7421 u21 21) u85 85),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2977 121)⟩,⟨⟨Z396,(R (R Z4774 u8 8) u100 100),Z396,Z396⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6670 u128 128),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2170,(R (R Z7630 u21 21) u85 85),Z2170,Z2170⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨Z679,(R Z5123 u56 56),Z679,Z679⟩,⟨(R u91 Z1388 91),Z6899,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2558,Z3491⟩,⟨⟨Z814,(R Z5749 u56 56),Z814,Z814⟩,⟨Z1538,Z7093,Z1538,Z1538⟩,(R (R Z2777 u38 38) u56 56),Z3817⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4414,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1109,(R Z6371 u104 104),Z1109,Z1109⟩,⟨(R u37 Z1882 37),(R (R Z7489 u21 21) u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u10 Z471 10),(R Z4821 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1243,Z6737,Z1243,Z1243⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z7807 u104 104) u128 128),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3331⟩,⟨⟨Z707,Z5370,Z707,Z707⟩,⟨(R u91 Z1422 91),(R (R Z6946 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 Z2582 116),Z3577⟩,⟨⟨Z887,Z5956,Z887,Z887⟩,⟨(R u27 Z1558 27),(R Z7149 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2806,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z901,(R (R Z5977 u21 21) u85 85),Z901,Z901⟩,⟨(R u27 Z1572 27),(R Z7172 u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2831 u56 56)⟩,⟨⟨(R Z190 u100 100),(R Z4454 u56 56),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1114,(R Z6397 u128 128),Z1114,Z1114⟩,⟨(R u101 Z1892 101),(R (R Z7498 u21 21) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z481 10),(R (R Z4828 u8 8) u100 100),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1249,Z6765,Z1249,Z1249⟩,⟨(R u101 Z2322 101),(R Z7842 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3341⟩,⟨⟨(R Z718 u74 74),Z5417,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1428 91),(R (R Z6959 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2587,Z3603⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4058,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R Z6072 u104 104),Z932,Z932⟩,⟨Z1621,(R (R (R Z7331 u21 21) u85 85) u128 128),Z1621,Z1621⟩,(R u57 Z2915 57)⟩,⟨⟨Z287,Z4550,Z287,Z287⟩,⟨(R Z1146 u85 85),(R (R Z6439 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z7556 u128 128),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,Z3173⟩,⟨⟨(R u108 Z598 108),(R (R Z4866 u8 8) u100 100),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u10 Z1324 10),(R (R Z6806 u21 21) u85 85),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R Z2381 u112 112),Z3388⟩,⟨⟨Z755,(R Z5467 u100 100),Z755,Z755⟩,⟨Z1504,(R (R Z7015 u104 104) u128 128),Z1504,Z1504⟩,(R u116 Z2680 116),Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4178,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z995,Z6247,Z995,Z995⟩,⟨Z1649,(R (R Z7398 u21 21) u85 85),Z1649,Z1649⟩,(R u121 Z2941 121)⟩,⟨⟨Z350,(R Z4737 u8 8),Z350,Z350⟩,⟨(R Z1195 u85 85),(R Z6606 u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u10 Z2126 10),(R (R Z7591 u21 21) u85 85),(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R Z3206 u128 128)⟩,⟨⟨Z668,Z4964,Z668,Z668⟩,⟨(R u27 Z1374 27),Z6871,(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u48 Z2451 48),Z3445⟩,⟨⟨(R u48 Z787 48),(R Z5598 u100 100),(R u48 Z787 48),(R u48 Z787 48)⟩,⟨Z1526,(R (R Z7069 u21 21) u85 85),Z1526,Z1526⟩,(R u101 Z2732 101),Z3780⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4310,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1029,Z6325,Z1029,Z1029⟩,⟨(R (R Z1761 u97 97) u100 100),Z7432,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z404 u104 104),(R (R Z4789 u8 8) u100 100),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1231,Z6713,Z1231,Z1231⟩,⟨(R u108 Z2259 108),(R Z7661 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3271⟩,⟨⟨Z685,(R Z5156 u100 100),Z685,Z685⟩,⟨(R u91 Z1393 91),(R Z6924 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2565 u52 52),Z3512⟩,⟨⟨(R Z826 u112 112),(R Z5760 u100 100),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1543,(R (R Z7101 u21 21) u85 85),Z1543,Z1543⟩,Z2788,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3990 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,Z6005,Z908,Z908⟩,⟨(R u91 Z1586 91),(R (R Z7307 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2841⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4470,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1134,(R (R Z6406 u21 21) u85 85),Z1134,Z1134⟩,⟨(R u101 Z1897 101),Z7512,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z518 27),(R Z4836 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1253,Z6777,Z1253,Z1253⟩,Z2336,Z3353⟩,⟨⟨(R Z722 u74 74),(R Z5433 u100 100),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1470,(R (R Z6968 u21 21) u85 85),Z1470,Z1470⟩,(R Z2616 u52 52),Z3620⟩⟩,⟨⟨⟨Z35,Z4078,Z35,Z35⟩,⟨(R u27 Z938 27),(R Z6098 u128 128),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1627,Z7347,Z1627,Z1627⟩,(R u57 Z2927 57)⟩,⟨⟨Z297,(R Z4634 u56 56),Z297,Z297⟩,⟨Z1156,(R (R (R Z6446 u21 21) u85 85) u128 128),Z1156,Z1156⟩,⟨(R u47 (R u37 Z1973 37) 47),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,Z3181⟩,⟨⟨(R u108 Z610 108),(R (R Z4894 u8 8) u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1351,(R (R Z6812 u21 21) u85 85),Z1351,Z1351⟩,(R u48 (R u47 Z2389 47) 48),Z3415⟩,⟨⟨Z771,(R Z5472 u100 100),Z771,Z771⟩,⟨Z1508,Z7034,Z1508,Z1508⟩,(R u116 Z2688 116),Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4238 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1012 u52 52),(R Z6291 u128 128),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1656 u128 128),(R Z7410 u128 128),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u57 Z2948 57)⟩,⟨⟨Z382,(R Z4754 u8 8),Z382,Z382⟩,⟨Z1199,(R Z6619 u104 104),Z1199,Z1199⟩,⟨(R u108 Z2145 108),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u10 Z672 10),Z5065,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1380 91),Z6885,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u57 Z2499 57),Z3469⟩,⟨⟨(R u48 Z796 48),(R Z5659 u56 56),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨Z1531,Z7079,Z1531,Z1531⟩,(R Z2748 u85 85),Z3787⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4354 u56 56),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u116 Z1034 116),(R (R Z6349 u21 21) u85 85),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),(R Z7466 u104 104),(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z443 65),(R Z4801 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1236,(R Z6723 u104 104),Z1236,Z1236⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),(R Z7742 u104 104),(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,(R u48 Z3280 48)⟩,⟨⟨(R u10 Z690 10),Z5208,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1398 27),Z6932,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2573,Z3539⟩,⟨⟨(R u1 Z833 1),(R Z5788 u100 100),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1547,(R Z7110 u104 104),Z1547,Z1547⟩,Z2797,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4014 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,Z6042,Z920,Z920⟩,⟨(R u91 Z1596 91),(R Z7319 u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2856⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4510,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1138,(R (R (R Z6417 u21 21) u85 85) u104 104),Z1138,Z1138⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z7523 u104 104),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z546 91),(R Z4847 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6787,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2362,Z3375⟩,⟨⟨(R u47 Z728 47),(R Z5444 u100 100),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R Z1495 u85 85),Z6986,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u116 (R u99 Z2626 99) 116),Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z954 27),(R (R Z6117 u21 21) u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1631,(R Z7371 u104 104),Z1631,Z1631⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z322 u8 8),Z4690,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1170 u21 21),Z6469,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2000 101),(R (R (R Z7577 u21 21) u85 85) u128 128),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3192⟩,⟨⟨Z622,Z4908,Z622,Z622⟩,⟨(R Z1357 u74 74),(R Z6821 u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u48 (R u47 Z2437 47) 48),Z3432⟩,⟨⟨(R Z775 u111 111),Z5506,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1514,(R (R Z7055 u21 21) u85 85),Z1514,Z1514⟩,(R u116 (R Z2697 u100 100) 116),Z3746⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4254,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,(R (R Z6299 u21 21) u85 85),Z1016,Z1016⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u57 Z2955 57)⟩,⟨⟨Z390,(R Z4766 u8 8),Z390,Z390⟩,⟨Z1206,(R (R Z6626 u104 104) u128 128),Z1206,Z1206⟩,⟨(R u108 Z2157 108),(R (R Z7620 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u10 Z676 10),(R Z5098 u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1384 91),Z6890,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2541,Z3477⟩,⟨⟨Z806,(R Z5716 u100 100),Z806,Z806⟩,⟨Z1535,Z7084,Z1535,Z1535⟩,Z2771,Z3811⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4370,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1106,Z6362,Z1106,Z1106⟩,⟨Z1831,(R Z7478 u128 128),Z1831,Z1831⟩,Z3052⟩,⟨⟨(R u10 Z460 10),(R Z4813 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1240,Z6732,Z1240,Z1240⟩,⟨(R u37 Z2285 37),(R Z7768 u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3321⟩,⟨⟨Z701,(R Z5276 u100 100),Z701,Z701⟩,⟨(R u27 Z1402 27),Z6940,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u116 Z2579 116),Z3550⟩,⟨⟨(R Z878 u85 85),Z5894,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1552,Z7134,Z1552,Z1552⟩,Z2803,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4035 u8 8) u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,(R (R Z6050 u21 21) u85 85),Z927,Z927⟩,⟨Z1606,(R (R (R Z7324 u21 21) u85 85) u104 104),Z1606,Z1606⟩,Z2889⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4534,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1142 u85 85),(R (R Z6425 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1939 101),(R Z7544 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z3158⟩,⟨⟨(R u10 Z576 10),(R Z4857 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6793 u21 21) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2377 u112 112),Z3382⟩,⟨⟨(R u47 Z744 47),(R Z5460 u56 56),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1500,(R Z7000 u128 128),Z1500,Z1500⟩,(R u116 Z2674 116),Z3661⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4142,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u91 Z980 91),(R (R Z6241 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1640,Z7386,Z1640,Z1640⟩,(R u121 Z2936 121)⟩,⟨⟨Z335,Z4722,Z335,Z335⟩,⟨Z1183,Z6512,Z1183,Z1183⟩,⟨(R u121 Z2100 121),(R (R Z7585 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3202⟩,⟨⟨Z645,Z4954,Z645,Z645⟩,⟨(R u27 Z1365 27),(R Z6857 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u48 (R u47 Z2444 47) 48),Z3437⟩,⟨⟨Z780,(R Z5538 u56 56),Z780,Z780⟩,⟨Z1521,Z7065,Z1521,Z1521⟩,(R u37 Z2703 37),Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4278,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1025 116),Z6306,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1735 u38 38),(R (R (R Z7422 u21 21) u85 85) u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨Z400,(R (R Z4780 u8 8) u56 56),Z400,Z400⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6671 u128 128),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 (R u99 Z2198 99) 108),(R (R (R Z7631 u21 21) u85 85) u128 128),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3265⟩,⟨⟨Z680,Z5126,Z680,Z680⟩,⟨(R u91 Z1389 91),(R Z6900 u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2559,Z3495⟩,⟨⟨Z815,Z5750,Z815,Z815⟩,⟨Z1539,(R Z7094 u128 128),Z1539,Z1539⟩,(R Z2778 u38 38),Z3818⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4422,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1110,(R Z6372 u104 104),Z1110,Z1110⟩,⟨(R u37 Z1885 37),(R (R Z7490 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u10 Z472 10),(R (R Z4822 u8 8) u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1244,Z6742,Z1244,Z1244⟩,⟨(R u101 Z2307 101),(R Z7815 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3333⟩,⟨⟨Z711,Z5372,Z711,Z711⟩,⟨(R u91 Z1423 91),Z6948,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2583 116),Z3579⟩,⟨⟨Z890,Z5957,Z890,Z890⟩,⟨(R u27 Z1559 27),(R Z7150 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2824,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23990 ok23990)
