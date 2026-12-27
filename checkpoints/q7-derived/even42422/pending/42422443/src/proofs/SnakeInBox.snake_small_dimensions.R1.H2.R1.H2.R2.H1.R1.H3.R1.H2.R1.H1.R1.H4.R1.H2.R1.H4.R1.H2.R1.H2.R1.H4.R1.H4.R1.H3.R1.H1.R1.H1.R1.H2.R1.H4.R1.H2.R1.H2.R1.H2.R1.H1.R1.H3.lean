import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s27811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864793392700719162) (lf 57349) (lf 57349)) (node (lf 8707709976289488437388) (lf 1112492471449255948) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376104027) (lf 990882084149575716) (lf 6376104027) (lf 6376104027)) (lf 139104664527069)) (node (node (lf 113261375897744) (lf 8265006121918684200988) (lf 113261375897744) (lf 113261375897744)) (node (lf 2023609) (lf 1112510066856788028) (lf 2023609) (lf 2023609)) (node (lf 70925010313297) (lf 1153042459476590662) (lf 70925010313297) (lf 70925010313297)) (lf 3178761)) (node (node (lf 4093878299) (lf 131952670310440) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808194401697948) (lf 6936768480020026228744) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16040943843) (lf 3227975)) (node (node (lf 99517413531813) (lf 8265006138411358617658) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486246157188972610) (lf 8781496932788888633356) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1859763) (lf 3441021))) (node (node (node (lf 2483101701) (lf 131956428898400) (lf 2483101701) (lf 2483101701)) (node (lf 167129056133160) (lf 1112519959240359948) (lf 167129056133160) (lf 167129056133160)) (node (lf 9224371956933029675162) (lf 8117414165925346115632) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358887647)) (node (node (lf 10537345171) (lf 9150611967044938924060) (lf 10537345171) (lf 10537345171)) (node (lf 3825541145) (lf 135805658841158) (lf 3825541145) (lf 3825541145)) (node (lf 15504007331) (lf 1153052355081388112) (lf 15504007331) (lf 15504007331)) (lf 3293467)) (node (node (lf 14832345229) (lf 864790096044884020) (lf 14832345229) (lf 14832345229)) (node (lf 12819226783) (lf 990866690986786824) (lf 12819226783) (lf 12819226783)) (lf 139104396091565) (lf 3391829)) (node (node (lf 15503515811) (lf 1135043453861691476) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 9445723834631716569100) (lf 6376005711) (lf 6376005711)) (lf 16443547829) (lf 900805697045331996))) (node (node (node (lf 79791760605869319544422404) (lf 774711505353768988) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 132503030800529) (lf 1112492473059868708) (lf 132503030800529) (lf 132503030800529)) (node (lf 1135028616763637916) (lf 9445723854422925869104) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 70926889590849)) (node (node (lf 10671546515) (lf 1080962877219045406) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559963) (lf 1153057309057876060) (lf 105016045559963) (lf 105016045559963)) (lf 7449927751) (lf 3309867)) (node (node (lf 4362330137) (lf 131954818515016) (lf 4362330137) (lf 4362330137)) (node (lf 141300197728433) (lf 6051225687487578062860) (lf 141300197728433) (lf 141300197728433)) (lf 140203907735759) (lf 3277151)) (node (node (lf 97318121824421) (lf 1112479277041090568) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698602707) (lf 8117414153830718210074) (lf 14698602707) (lf 14698602707)) (lf 8389615675) (lf 837761899331797032))) (node (node (node (lf 17985282052) (lf 94568469659676) (lf 17985282052) (lf 17985282052)) (node (lf 93091568025198314593337380) (lf 990890336124108848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202833862815) (lf 8191345264005464424508) (lf 140202833862815) (lf 140202833862815)) (lf 141304224686273)) (node (node (lf 12416393353) (lf 131952939434024) (lf 12416393353) (lf 12416393353)) (node (lf 68723570810909) (lf 6051225685288554807304) (lf 68723570810909) (lf 68723570810909)) (lf 8120770601) (lf 3359035)) (node (node (lf 15235080355) (lf 1135030262943416416) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 8707601870102859120652) (lf 56630687899719) (lf 56630687899719)) (lf 140753663541424) (lf 3309935)) (node (node (lf 163834346553390) (lf 1112510063367127048) (lf 163834346553390) (lf 163834346553390)) (node (lf 1108007568553951382) (lf 6936768495413189017636) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70926889492541) (lf 125355869470820)))) (node (node (node (node (lf 155655) (lf 131954281414720) (lf 155655) (lf 155655)) (node (lf 7449485359) (lf 135799081844748) (lf 7449485359) (lf 7449485359)) (node (lf 8255168603) (lf 1153011673150832676) (lf 8255168603) (lf 8255168603)) (lf 9445872513900345131196)) (node (node (lf 11879456905) (lf 8486403079600620503068) (lf 11879456905) (lf 11879456905)) (node (lf 1564839) (lf 1062952878165819452) (lf 1564839) (lf 1564839)) (node (lf 12987084341976450695248) (lf 1071986461069115462) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3293449)) (node (node (lf 51131384569883) (lf 9298167911833444024360) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564735) (lf 8191147077034557440008) (lf 1564735) (lf 1564735)) (lf 1639378441399517284) (lf 3195211)) (node (node (lf 810742502202319010) (lf 1080987068756918336) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1794255) (lf 999876089399001100) (lf 1794255) (lf 1794255)) (lf 8121131109) (lf 3383707))) (node (node (node (lf 4764917767) (lf 131956697333860) (lf 4764917767) (lf 4764917767)) (node (lf 97318524526761) (lf 806234503587856410) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332555767837) (lf 990888681219342384) (lf 53332555767837) (lf 53332555767837)) (lf 140203773386943)) (node (node (lf 98966516727954) (lf 1135039057962696732) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416622761) (lf 122052099571763) (lf 12416622761) (lf 12416622761)) (lf 7852630117) (lf 3277089)) (node (node (lf 1302559) (lf 102266124795962) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1152996279988043784) (lf 1581121) (lf 1581121)) (lf 8855504637150434525356) (lf 3359063)) (node (node (lf 8486285992611741450374) (lf 1144046261780856928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449862223) (lf 6493992588950267789338) (lf 7449862223) (lf 7449862223)) (lf 974935) (lf 1035913685866692636))) (node (node (node (lf 92919001325703) (lf 7379454319987958022172) (lf 92919001325703) (lf 92919001325703)) (node (lf 8855301943827497320592) (lf 135800692539428) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825498701911) (lf 9445804919216218685488) (lf 69825498701911) (lf 69825498701911)) (lf 14167680482238421270592)) (node (node (lf 14429642887) (lf 1080987066475216926) (lf 14429642887) (lf 14429642887)) (node (lf 1126004373065261234) (lf 1153052358504087662) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1108016365720846502) (lf 3211569)) (node (node (lf 6509797401) (lf 117659287601236) (lf 6509797401) (lf 6509797401)) (node (lf 1153027620231151792) (lf 693631313797922828) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 9372026984762366017710) (lf 3211625)) (node (node (lf 97318121808009) (lf 1112485874110955528) (lf 97318121808009) (lf 97318121808009)) (node (lf 1531287651155091538) (lf 990876586591436826) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980599019) (lf 1008898685172187176))) (node (node (node (lf 112711552868493) (lf 1116987276057837596) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685090997) (lf 1062946277069520944) (lf 12685090997) (lf 12685090997)) (node (lf 8265145767599913156766) (lf 8781650081564498575420) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141303956119745)) (node (node (lf 10404224882845128286226) (lf 1080962877890134056) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557187765) (lf 693629114774667272) (lf 106115557187765) (lf 106115557187765)) (lf 1621361843262521384) (lf 3178813)) (node (node (lf 10773132748219717271556) (lf 1117018063457157220) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98531217785703672605851654) (lf 792710504929165324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 111830139851395718072385586) (lf 3506547)) (node (node (lf 130304007577765) (lf 1062924286836965384) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430052505) (lf 8191147092427720228900) (lf 14430052505) (lf 14430052505)) (lf 114852675792889672658419772) (lf 138550009004156)))) (node (node (node (node (lf 548883) (lf 1035937875122503752) (lf 548883) (lf 548883)) (node (lf 12819243183) (lf 990890333708189708) (lf 12819243183) (lf 12819243183)) (node (lf 14832853203) (lf 1071946878650286116) (lf 14832853203) (lf 14832853203)) (lf 9445872510601273245884)) (node (node (lf 1812127763) (lf 8265105201110486532124) (lf 1812127763) (lf 1812127763)) (node (lf 2023591) (lf 16576544838) (lf 2023591) (lf 2023591)) (node (lf 17248821469) (lf 1062970465587003472) (lf 17248821469) (lf 17248821469)) (lf 3244301)) (node (node (lf 51131384569869) (lf 1080990365681238056) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341883) (lf 846751501434454024) (lf 8523341883) (lf 8523341883)) (lf 200119438647396) (lf 3342667)) (node (node (lf 1026919682631073957) (lf 1135017065582329928) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1810637) (lf 990868890010124300) (lf 1810637) (lf 1810637)) (lf 8389566549) (lf 16107307075))) (node (node (node (lf 11208302727) (lf 138554572406908) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783057) (lf 98416626106394) (lf 106114751783057) (lf 106114751783057)) (node (lf 12839492374438441861148) (lf 1153018270220599344) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445881518900173848766)) (node (node (lf 12080873618) (lf 864785697058848798) (lf 12080873618) (lf 12080873618)) (node (lf 12953526425) (lf 135805524607056) (lf 12953526425) (lf 12953526425)) (lf 15369789605) (lf 3195173)) (node (node (lf 10671579287) (lf 1116994973712973882) (lf 10671579287) (lf 10671579287)) (node (lf 8657575997) (lf 1071931485487497224) (lf 8657575997) (lf 8657575997)) (lf 1957999) (lf 3539291)) (node (node (lf 26940786647049) (lf 1117024664285020260) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412361) (lf 8117306067439661121562) (lf 53331750412361) (lf 53331750412361)) (lf 2023639) (lf 94568604368926))) (node (node (node (lf 110512261177481) (lf 8486258964412544385052) (lf 110512261177481) (lf 110512261177481)) (node (lf 483379) (lf 1112519960850972708) (lf 483379) (lf 483379)) (node (lf 69825364451415) (lf 1062952873400778812) (lf 69825364451415) (lf 69825364451415)) (lf 141304358969585)) (node (node (lf 3825410057) (lf 810742502201393192) (lf 3825410057) (lf 3825410057)) (node (lf 35738222026805) (lf 6936606350433440595976) (lf 35738222026805) (lf 35738222026805)) (lf 6913040457) (lf 3326257)) (node (node (lf 1297089471254331416) (lf 138550008840276) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 680003) (lf 8781343810401557757964) (lf 680003) (lf 680003)) (lf 9372022478413690945710) (lf 3195245)) (node (node (lf 828759099802173604) (lf 1112492471180820488) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 186924762103893) (lf 990876586591518746) (lf 186924762103893) (lf 186924762103893)) (lf 17114816731) (lf 1116985076229275688))) (node (node (node (lf 112161730035853) (lf 6862999529118679597084) (lf 112161730035853) (lf 112161730035853)) (node (lf 16443220149) (lf 1153018270221000752) (lf 16443220149) (lf 16443220149)) (node (lf 9371950412022486253726) (lf 120952453726278) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770506746634698944)) (node (node (lf 120407194837147) (lf 8412580081105698816040) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557138589) (lf 6493992579054663139336) (lf 106115557138589) (lf 106115557138589)) (lf 893035) (lf 3326269)) (node (node (lf 10773348927598900822020) (lf 138554572636284) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4899528713) (lf 8707655913298387664908) (lf 4899528713) (lf 4899528713)) (lf 2007251) (lf 3408249)) (node (node (lf 103915460010125) (lf 1112473779751305228) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711950489) (lf 846766894597242916) (lf 16711950489) (lf 16711950489)) (lf 141304224768237) (lf 864790094165835828)))) (node (node (node (node (lf 1335431) (lf 138548129792084) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 1112511163147206668) (lf 16040583343) (lf 16040583343)) (node (lf 16846151899) (lf 8781641061171104284708) (lf 16846151899) (lf 16846151899)) (lf 115457138711704186634747998)) (node (node (lf 1728659) (lf 9298167905236374257692) (lf 1728659) (lf 1728659)) (node (lf 4362543157) (lf 135804584968262) (lf 4362543157) (lf 4362543157)) (node (lf 15504023779) (lf 1071978764487606352) (lf 15504023779) (lf 15504023779)) (lf 3375385)) (node (node (lf 103914386186381) (lf 1144046258022760488) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575583) (lf 8707709954294892953608) (lf 12953575583) (lf 12953575583)) (lf 139104127639781) (lf 3260753)) (node (node (lf 11745435815) (lf 1080990367828721736) (lf 11745435815) (lf 11745435815)) (node (lf 14832738445) (lf 1152998479011381260) (lf 14832738445) (lf 14832738445)) (lf 16712114405) (lf 131951597060120))) (node (node (node (lf 40134926082057) (lf 7895918118056491204636) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751766673) (lf 1071955127940530202) (lf 106114751766673) (lf 106114751766673)) (node (lf 1135030266232520908) (lf 1071953475720052784) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 70927023841377)) (node (node (lf 10268893331) (lf 131952939352094) (lf 10268893331) (lf 10268893331)) (node (lf 9150449853405299277976) (lf 999920075568562268) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16443547813) (lf 3162411)) (node (node (lf 14966579351) (lf 131954281644096) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421873) (lf 8781641045777941495816) (lf 106115691421873) (lf 106115691421873)) (lf 13503584176538449985582) (lf 3293533)) (node (node (lf 2751766537) (lf 1112466082901360648) (lf 2751766537) (lf 2751766537)) (node (lf 184724396580942) (lf 8707655920994969059354) (lf 184724396580942) (lf 184724396580942)) (lf 17249018041) (lf 1008893187614048286))) (node (node (node (lf 900812294115631238) (lf 783720903631814684) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1532083) (lf 96765009772592) (lf 1532083) (lf 1532083)) (node (lf 105785658228184424664121374) (lf 999902477678149692) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358904001)) (node (node (lf 10268893321) (lf 94569274966056) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860085) (lf 8190984947447971807240) (lf 68723570860085) (lf 68723570860085)) (lf 6912811049) (lf 3359031)) (node (node (lf 1335331) (lf 1144031964640034902) (lf 1335331) (lf 1335331)) (node (lf 1671368) (lf 738667309400621068) (lf 1671368) (lf 1671368)) (lf 141303419347121) (lf 3342701)) (node (node (lf 828759099802157192) (lf 98415418146824) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12618104422856248672278) (lf 1153006175592775706) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9372081034554964132026) (lf 105564660170816))) (node (node (node (lf 11745353873) (lf 7084387479601361141788) (lf 11745353873) (lf 11745353873)) (node (lf 1515699) (lf 103359462211635) (lf 1515699) (lf 1515699)) (node (lf 6510338141) (lf 140746078945350) (lf 6510338141) (lf 6510338141)) (lf 3195139)) (node (node (lf 981886983818403986) (lf 8486403086197690269736) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100905971885) (lf 8117306057544056471560) (lf 139100905971885) (lf 139100905971885)) (lf 1007723) (lf 3522881)) (node (node (lf 125905424130211) (lf 8264979113515059462196) (lf 125905424130211) (lf 125905424130211)) (node (lf 876623) (lf 846753701128798220) (lf 876623) (lf 876623)) (lf 2056419) (lf 3187075)) (node (node (lf 1062952877965025444) (lf 1112479277309526028) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 136354475983000) (lf 8707709969688055742500) (lf 136354475983000) (lf 136354475983000)) (lf 141304224719069) (lf 131953476108340))))) (node (node (node (node (node (lf 155653) (lf 1008908580776837178) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 76970511982604) (lf 1433647) (lf 1433647)) (node (lf 6241869907) (lf 999889283538534436) (lf 6241869907) (lf 6241869907)) (lf 139104664395965)) (node (node (lf 113261375897734) (lf 1080969474154692636) (lf 113261375897734) (lf 113261375897734)) (node (lf 1564851) (lf 999902483382517820) (lf 1564851) (lf 1564851)) (node (lf 6510321745) (lf 1062971565098647622) (lf 6510321745) (lf 6510321745)) (lf 3211529)) (node (node (lf 6241361947) (lf 1134999473396285480) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808194401632412) (lf 792708305905909768) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16846282987) (lf 3293511)) (node (node (lf 125905692598437) (lf 1080969476167958586) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695949) (lf 9445579719443640451084) (lf 1695949) (lf 1695949)) (lf 1728691) (lf 3506557))) (node (node (node (lf 2483134469) (lf 1117015862554853472) (lf 2483134469) (lf 2483134469)) (node (lf 167130062790702) (lf 1153019920293822476) (lf 167130062790702) (lf 167130062790702)) (node (lf 1810525) (lf 8191201142220318539824) (lf 1810525) (lf 1810525)) (lf 141304358887615)) (node (node (lf 12147957907) (lf 1080990364875931676) (lf 12147957907) (lf 12147957907)) (node (lf 8120639529) (lf 140749501890630) (lf 8120639529) (lf 8120639529)) (node (lf 1053968771944571042) (lf 9445732885811436437596) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3326235)) (node (node (lf 14832607389) (lf 1008905284121002036) (lf 14832607389) (lf 14832607389)) (node (lf 17114325167) (lf 999873890375745544) (lf 17114325167) (lf 17114325167)) (lf 139104127590573) (lf 3424597)) (node (node (lf 11745419399) (lf 1080990369439334496) (lf 11745419399) (lf 11745419399)) (node (lf 7449747535) (lf 8707863078881247084556) (lf 7449747535) (lf 7449747535)) (lf 991351) (lf 85771571331100))) (node (node (node (lf 9740205152083657170950) (lf 6641584557038233780252) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 132504104607889) (lf 98417297113124) (lf 132504104607889) (lf 132504104607889)) (node (lf 1135030266232406172) (lf 9445732861622180626480) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 70926889394241)) (node (node (lf 14429642899) (lf 8264979101420431556638) (lf 14429642899) (lf 14429642899)) (node (lf 138001528627387) (lf 1071978769118249054) (lf 138001528627387) (lf 138001528627387)) (lf 6912794663) (lf 3326251)) (node (node (lf 6509813785) (lf 1117002670294368328) (lf 6509813785) (lf 6509813785)) (node (lf 141300197695665) (lf 6493947545257412608012) (lf 141300197695665) (lf 141300197695665)) (lf 140203907735727) (lf 3318163)) (node (node (lf 92919941079177) (lf 792708304630841352) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430134419) (lf 8707709964190497603610) (lf 14430134419) (lf 14430134419)) (lf 8523833435) (lf 864783497096069160))) (node (node (node (lf 17985404941) (lf 1008900885000749084) (lf 17985404941) (lf 17985404941)) (node (lf 11363716799950966136882) (lf 1112510066051481648) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140202699612319) (lf 8707854098070271393852) (lf 140202699612319) (lf 140202699612319)) (lf 141304224555201)) (node (node (lf 1269787) (lf 1135001675372658728) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696767540) (lf 6493947543058389352456) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 1621361843396968520) (lf 3391803)) (node (node (lf 1017911383462019235) (lf 1144037462198173792) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 56630687883271) (lf 8781388846397831544844) (lf 56630687883271) (lf 56630687883271)) (lf 140753663525040) (lf 3342703)) (node (node (lf 163834346553378) (lf 999897532694511624) (lf 163834346553378) (lf 163834346553378)) (node (lf 15101255881) (lf 792723699068698660) (lf 15101255881) (lf 15101255881)) (lf 70926889361469) (lf 126455381098598)))) (node (node (node (node (lf 286727) (lf 1116998270368809024) (lf 286727) (lf 286727)) (node (lf 11142328850567662002214) (lf 98415686582284) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376087579) (lf 990882084149657636) (lf 6376087579) (lf 6376087579)) (lf 9445872513900345000124)) (node (node (lf 97316510998665) (lf 1080973872201269276) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564823) (lf 1062952874139287612) (lf 1564823) (lf 1564823)) (node (lf 15101321437) (lf 1153051255569743942) (lf 15101321437) (lf 15101321437)) (lf 3326217)) (node (node (lf 4093878285) (lf 8486529186987256873000) (lf 4093878285) (lf 4093878285)) (node (lf 4362592315) (lf 8707655911099364409352) (lf 4362592315) (lf 4362592315)) (lf 200118431989860) (lf 3244363)) (node (node (lf 1026915284316102818) (lf 9298167925027583557696) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1925327) (lf 1062926485121712140) (lf 1925327) (lf 1925327)) (lf 8121131093) (lf 3408255))) (node (node (node (lf 4765048839) (lf 131956831551590) (lf 4765048839) (lf 4765048839)) (node (lf 97318524526737) (lf 806241100657721370) (lf 97318524526737) (lf 97318524526737)) (node (lf 68725987057693) (lf 999895880608301104) (lf 68725987057693) (lf 68725987057693)) (lf 9445881521099734106334)) (node (node (lf 10470228114) (lf 1144046257217454108) (lf 10470228114) (lf 10470228114)) (node (lf 12416622745) (lf 122057803939920) (lf 12416622745) (lf 12416622745)) (lf 7315693605) (lf 3293473)) (node (node (lf 2080595991) (lf 1008908582655885370) (lf 2080595991) (lf 2080595991)) (node (lf 4362592305) (lf 990866690986868744) (lf 4362592305) (lf 4362592305)) (lf 9298240007368015970476) (lf 3408215)) (node (node (lf 1384489) (lf 9298276029010826690656) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 6936714446720102334490) (lf 16040845519) (lf 16040845519)) (lf 2040055) (lf 131951865495580))) (node (node (node (lf 110511187370119) (lf 756690504942682140) (lf 110511187370119) (lf 110511187370119)) (node (lf 8855301943827497287824) (lf 990890335318802468) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 53332690001951) (lf 103359462293564) (lf 53332690001951) (lf 53332690001951)) (lf 141304359002361)) (node (node (lf 7895918115861830975622) (lf 1080990365010149406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126003273486450842) (lf 5682227753418909384712) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 135255434215590) (lf 3244337)) (node (node (lf 6510092317) (lf 123156845822036) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231119024) (lf 8117261023746805940236) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 8855513644349823500462) (lf 3228009)) (node (node (lf 101716168319113) (lf 846751500763291656) (lf 101716168319113) (lf 101716168319113)) (node (lf 186923151433810) (lf 999883785980395546) (lf 186923151433810) (lf 186923151433810)) (lf 16980599003) (lf 1026913083681701928))) (node (node (node (lf 94568470151309) (lf 1135001674567352348) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416622757) (lf 1112518862144634928) (lf 12416622757) (lf 12416622757)) (node (lf 9371954918371161194654) (lf 9445732868219250393148) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141303419248833)) (node (node (lf 10404368998033204142098) (lf 7084387486198430908456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100906021045) (lf 8117261021547782684680) (lf 139100906021045) (lf 139100906021045)) (lf 1925227) (lf 3195197)) (node (node (lf 10773348927599102173218) (lf 131956831780966) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1646665) (lf 792710505600253964) (lf 1646665) (lf 1646665)) (lf 2023669) (lf 3539315)) (node (node (lf 103915728511117) (lf 1071955126732570632) (lf 103915728511117) (lf 103915728511117)) (node (lf 16711868569) (lf 8707655926492527198244) (lf 16711868569) (lf 16711868569)) (lf 114852675792889672658288700) (lf 139649520631934)))) (node (node (node (node (lf 548899) (lf 131954818285640) (lf 548899) (lf 548899)) (node (lf 131404458762415) (lf 990868891822161932) (lf 131404458762415) (lf 131404458762415)) (node (lf 16846135515) (lf 1153011673150914596) (lf 16846135515) (lf 16846135515)) (lf 2089087)) (node (node (lf 5570256915) (lf 1080981568782778396) (lf 5570256915) (lf 5570256915)) (node (lf 2023575) (lf 120958292295750) (lf 2023575) (lf 2023575)) (node (lf 140752589668572) (lf 1071977664975962192) (lf 140752589668572) (lf 140752589668572)) (lf 3260685)) (node (node (lf 10537361549) (lf 9150620980841263448104) (lf 10537361549) (lf 10537361549)) (node (lf 8523341871) (lf 846751502105542664) (lf 8523341871) (lf 8523341871)) (lf 132507057873125) (lf 3178833)) (node (node (lf 1368103) (lf 8486529204579442917448) (lf 1368103) (lf 1368103)) (node (lf 1941709) (lf 999876089399083020) (lf 1941709) (lf 1941709)) (lf 8389566517) (lf 131956428505155))) (node (node (node (lf 1237127) (lf 774704908015468568) (lf 1237127) (lf 1237127)) (node (lf 132504104607919) (lf 84670381948954) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492372788973043740) (lf 990888681219424304) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9408965512754617893054)) (node (node (lf 12080873624) (lf 94568603877406) (lf 12080873624) (lf 12080873624)) (node (lf 16711688377) (lf 130853897093200) (lf 16711688377) (lf 16711688377)) (lf 16443613413) (lf 3227941)) (node (node (lf 12819095707) (lf 1135009372222488634) (lf 12819095707) (lf 12819095707)) (node (lf 4362543153) (lf 1152996279988125704) (lf 4362543153) (lf 4362543153)) (lf 69826438324327) (lf 3178845)) (node (node (lf 3288670245) (lf 1117024664419237990) (lf 3288670245) (lf 3288670245)) (node (lf 1513262256791076936) (lf 8707601877799440515098) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2039929) (lf 810734804009386014))) (node (node (node (lf 110512261243017) (lf 1080956280014962716) (lf 110512261243017) (lf 110512261243017)) (node (lf 417827) (lf 1153019921904435236) (lf 417827) (lf 417827)) (node (lf 52232909938719) (lf 1071960072789737532) (lf 52232909938719) (lf 52232909938719)) (lf 141304358969569)) (node (node (lf 1261038683667218440) (lf 837764099965665320) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35738222026781) (lf 630578719320277000) (lf 35738222026781) (lf 35738222026781)) (lf 6913040425) (lf 3391797)) (node (node (lf 1297089473536049180) (lf 139649520484436) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 811075) (lf 9445426597056309575692) (lf 811075) (lf 811075)) (lf 141303419363565) (lf 3244397)) (node (node (lf 792726454291169416) (lf 98415418064904) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1761367) (lf 999883785980477466) (lf 1761367) (lf 1761367)) (lf 17114816699) (lf 1134999474738790440))) (node (node (node (lf 10671497351) (lf 7084360458003596869660) (lf 10671497351) (lf 10671497351)) (node (lf 16443154597) (lf 1153057306105086000) (lf 16443154597) (lf 16443154597)) (node (lf 1843297) (lf 122052099571782) (lf 1843297) (lf 1843297)) (lf 9482770504547611443392)) (node (node (lf 120407194820755) (lf 1080969474959999016) (lf 120407194820755) (lf 120407194820755)) (node (lf 139101174472885) (lf 6936714436824497684488) (lf 139101174472885) (lf 139101174472885)) (lf 7449960547) (lf 3350935)) (node (node (lf 10773348927599102173188) (lf 139654084264062) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5436416009) (lf 8781442889593360089100) (lf 5436416009) (lf 5436416009)) (lf 2007219) (lf 3424633)) (node (node (lf 130304812884133) (lf 738667308125552652) (lf 130304812884133) (lf 130304812884133)) (node (lf 16711753881) (lf 846766895268331556) (lf 16711753881) (lf 16711753881)) (lf 141304224768221) (lf 900818891184865332)))) (node (node (node (node (lf 1335443) (lf 1008923973939626070) (lf 1335443) (lf 1335443)) (node (lf 1071961176731410598) (lf 1062947927746248716) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070875) (lf 8707863092075386617892) (lf 14967070875) (lf 14967070875)) (lf 115457138711704186634747966)) (node (node (lf 10403111059) (lf 9371954881531346681884) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 129754385449030) (lf 3825639465) (lf 3825639465)) (node (lf 15772459235) (lf 1153043558988234832) (lf 15772459235) (lf 15772459235)) (lf 3162395)) (node (node (lf 121506572230797) (lf 1008901985586118702) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114341567) (lf 8781496930589865377800) (lf 17114341567) (lf 17114341567)) (lf 130307900350637) (lf 3293521)) (node (node (lf 11342766215) (lf 9150620998433449492552) (lf 11342766215) (lf 11342766215)) (node (lf 15906480269) (lf 8191345237617185357836) (lf 15906480269) (lf 15906480269)) (lf 16712114357) (lf 756690508969213980))) (node (node (node (lf 9740061028098481635332) (lf 8264852999531353325596) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 132504104607917) (lf 1112519960179884058) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008927827197264028) (lf 1153018270220681264) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 70927023808609)) (node (node (lf 10671562903) (lf 1116987276192055326) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 1071977669606621276) (lf 1531963) (lf 1531963)) (lf 1099008066820260004) (lf 3195179)) (node (node (lf 14966841503) (lf 1135012670757371968) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744829) (lf 8707863076682223829000) (lf 141300197744829) (lf 141300197744829)) (lf 140203907735787) (lf 3342685)) (node (node (lf 3825606697) (lf 806229004821676040) (lf 3825606697) (lf 3825606697)) (node (lf 184724396580936) (lf 9445525683944693301274) (lf 184724396580936) (lf 184724396580936)) (lf 1153058410315284664) (lf 1144001176435408926))) (node (node (node (lf 900812294652502150) (lf 837764099160358940) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466531) (lf 135801497763888) (lf 1466531) (lf 1466531)) (node (lf 140202833862875) (lf 1062952873400860732) (lf 140202833862875) (lf 140202833862875)) (lf 141304358772929)) (node (node (lf 12416393353) (lf 1008900885806055464) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 8707493781512778776584) (lf 68723570860061) (lf 68723570860061)) (lf 8121000009) (lf 3408183)) (node (node (lf 303139) (lf 1026943871886327904) (lf 303139) (lf 303139)) (node (lf 15302492360) (lf 738667310071709708) (lf 15302492360) (lf 15302492360)) (lf 140753663541484) (lf 3162479)) (node (node (lf 7181131823) (lf 74774777298952) (lf 7181131823) (lf 7181131823)) (node (lf 14967038163) (lf 8191345245313766752282) (lf 14967038163) (lf 14967038163)) (lf 2072701) (lf 11543904340))) (node (node (node (lf 13892837521) (lf 8264979100320919928860) (lf 13892837521) (lf 13892837521)) (node (lf 1564857) (lf 103366106153020) (lf 1564857) (lf 1564857)) (node (lf 70925010329681) (lf 999920069864292422) (lf 70925010329681) (lf 70925010329681)) (lf 3318163)) (node (node (lf 981886983952621714) (lf 1080973873006575656) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100905906333) (lf 8191093033839028895752) (lf 139100905906333) (lf 139100905906333)) (lf 16040960235) (lf 3547567)) (node (node (lf 99517413499043) (lf 8265006135112823734324) (lf 99517413499043) (lf 99517413499043)) (node (lf 745539) (lf 8117414146134136815628) (lf 745539) (lf 745539)) (lf 2056403) (lf 3219847)) (node (node (lf 1062946280693858444) (lf 806241099718197260) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136353804779672) (lf 8781496945983028166692) (lf 136353804779672) (lf 136353804779672)) (lf 141304224653533) (lf 1116991673299042356))))) (node (node (node (node (node (lf 286725) (lf 1135009370343440442) (lf 286725) (lf 286725)) (node (lf 3288719399) (lf 98415686500364) (lf 3288719399) (lf 3288719399)) (node (lf 8255152219) (lf 1062939679261245476) (lf 8255152219) (lf 8255152219)) (lf 139104127525053)) (node (node (lf 9731940489) (lf 9298023790048298139676) (lf 9731940489) (lf 9731940489)) (node (lf 1466535) (lf 1112511166368432188) (lf 1466535) (lf 1466535)) (node (lf 8657838173) (lf 1071978764487606342) (lf 8657838173) (lf 8657838173)) (lf 3227913)) (node (node (lf 33537051025421) (lf 1080981569588084776) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298010295745849426076) (lf 792708306576998408) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1126030764565946594) (lf 3342663)) (node (node (lf 125906229469349) (lf 9298167921729048674362) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794253) (lf 76971183226892) (lf 1794253) (lf 1794253)) (lf 9224480056518695862450) (lf 3539325))) (node (node (node (lf 1105927) (lf 1135030261064368224) (lf 1105927) (lf 1105927)) (node (lf 1369129474381430824) (lf 1153057303689166860) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 68725718605853) (lf 8707709976285125509168) (lf 68725718605853) (lf 68725718605853)) (lf 140204578824415)) (node (node (lf 12147990675) (lf 9150620974244193681436) (lf 12147990675) (lf 12147990675)) (node (lf 8120639513) (lf 120958292295760) (lf 8120639513) (lf 8120639513)) (node (lf 1876069) (lf 8781713149551467921500) (lf 1876069) (lf 1876069)) (lf 3178785)) (node (node (lf 121508719730829) (lf 1135006073687605300) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325151) (lf 1062924286098456584) (lf 17114325151) (lf 17114325151)) (lf 9298240007368016167116) (lf 3490133)) (node (node (lf 15503581351) (lf 1117024664016584800) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 8781650055176219508748) (lf 6375989319) (lf 6375989319)) (lf 1040503) (lf 1008892088102420508))) (node (node (node (lf 9740205152083657170948) (lf 6862945485923151052828) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8855301943827497320616) (lf 135800692457508) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1826911) (lf 8781713125362212110384) (lf 1826911) (lf 1826911)) (lf 70926620958785)) (node (node (lf 10671546503) (lf 1080969474288910366) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393243) (lf 1071986465699643500) (lf 138001394393243) (lf 138001394393243)) (lf 131407143526567) (lf 3440943)) (node (node (lf 6510092319) (lf 1135017068803883080) (lf 6510092319) (lf 6510092319)) (node (lf 869299194305118384) (lf 6936669403027247153164) (lf 869299194305118384) (lf 869299194305118384)) (lf 140203773485231) (lf 3440993)) (node (node (lf 97318121824393) (lf 806241099449761800) (lf 97318121824393) (lf 97318121824393)) (node (lf 14698569875) (lf 8781496940485470027802) (lf 14698569875) (lf 14698569875)) (lf 8523833403) (lf 900812294115098664))) (node (node (node (lf 147336437276676) (lf 1035922482765021212) (lf 147336437276676) (lf 147336437276676)) (node (lf 11363716797751741530148) (lf 999897535378866224) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 140202699579551) (lf 9445723861019995635772) (lf 140202699579551) (lf 140202699579551)) (lf 141303956250849)) (node (node (lf 32437673631771) (lf 1144008874627416104) (lf 32437673631771) (lf 32437673631771)) (node (lf 11658900736126696767516) (lf 6936669400828223897608) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 1621351947657871400) (lf 3440955)) (node (node (lf 1351717) (lf 1035953270164340836) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 9445471633052583362572) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 974965) (lf 3359091)) (node (node (lf 103915728511141) (lf 1062924286098300936) (lf 103915728511141) (lf 103915728511141)) (node (lf 16711950551) (lf 792723699739787300) (lf 16711950551) (lf 16711950551)) (lf 68727329366109) (lf 16107536528)))) (node (node (node (node (lf 548871) (lf 1135012668878323776) (lf 548871) (lf 548871)) (node (lf 11879702695) (lf 135799081926668) (lf 11879702695) (lf 11879702695)) (node (lf 104576584825608357357961242) (lf 999889283538616356) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513899808129212)) (node (node (lf 96766755176584) (lf 9150485866255372320796) (lf 96766755176584) (lf 96766755176584)) (node (lf 2023615) (lf 1071960077420576828) (lf 2023615) (lf 2023615)) (node (lf 141302345490653) (lf 1153052355081388102) (lf 141302345490653) (lf 141302345490653)) (lf 3178765)) (node (node (lf 6241361933) (lf 1080989266169593896) (lf 6241361933) (lf 6241361933)) (node (lf 4228341807) (lf 8781442887394336833544) (lf 4228341807) (lf 4228341807)) (lf 200119438647402) (lf 3260747)) (node (node (lf 1026919682362613922) (lf 1117024661869101120) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1925339) (lf 1071933684510670860) (lf 1925339) (lf 1925339)) (lf 8121131061) (lf 3178881))) (node (node (node (lf 1122439) (lf 1117019161089736806) (lf 1122439) (lf 1122439)) (node (lf 106114751783081) (lf 98416626024474) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725718556701) (lf 1062946276331012144) (lf 68725718556701) (lf 68725718556701)) (lf 9445881521099734106302)) (node (node (lf 98966516727954) (lf 774711505487986718) (lf 98966516727954) (lf 98966516727954)) (node (lf 16711622837) (lf 135804584968272) (lf 16711622837) (lf 16711622837)) (lf 15906676963) (lf 3326241)) (node (node (lf 4228112411) (lf 1035930180420157498) (lf 4228112411) (lf 4228112411)) (node (lf 4362575921) (lf 999873890375827464) (lf 4362575921) (lf 4362575921)) (lf 9298226494919463764140) (lf 3424599)) (node (node (lf 3288670247) (lf 1080990369707769956) (lf 3288670247) (lf 3288670247)) (node (lf 1827023) (lf 738675005982015514) (lf 1827023) (lf 1827023)) (lf 2089207) (lf 1116978479159509020))) (node (node (node (lf 92919001391241) (lf 8264898035527627112476) (lf 92919001391241) (lf 92919001391241)) (node (lf 8855301943827363070096) (lf 1112510065246175268) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 69825498701903) (lf 990895278289109052) (lf 69825498701903) (lf 69825498701903)) (lf 141304359002337)) (node (node (lf 1253401) (lf 1117024659587399710) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 6051162634893771505672) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 135255904018598) (lf 3260721)) (node (node (lf 6510092313) (lf 16107536468) (lf 6510092313) (lf 6510092313)) (node (lf 1153027620096901296) (lf 8191048000041778364428) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 9372026984762365821102) (lf 3309929)) (node (node (lf 101716705222793) (lf 846775145363636232) (lf 101716705222793) (lf 101716705222793)) (node (lf 1531287651155091538) (lf 1062934181703106586) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980598971) (lf 1035920282936459304))) (node (node (node (lf 112160656195725) (lf 1144008873822109724) (lf 112160656195725) (lf 112160656195725)) (node (lf 16443187381) (lf 1153018270220443696) (lf 16443187381) (lf 16443187381)) (node (lf 9371954918371161129118) (lf 9445795918614033694780) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9482770506747171700960)) (node (node (lf 10404369013426501156891) (lf 1080966176425066536) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100906021037) (lf 8707556831907562078216) (lf 139100906021037) (lf 139100906021037)) (lf 7449976939) (lf 3277117)) (node (node (lf 10773348921001831055364) (lf 1117019162968784998) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436416071) (lf 8117360102938608271372) (lf 5436416071) (lf 5436416071)) (lf 2056437) (lf 3252619)) (node (node (lf 130304812916909) (lf 1112519958971924488) (lf 130304812916909) (lf 130304812916909)) (node (lf 16711950537) (lf 8781442902787499622436) (lf 16711950537) (lf 16711950537)) (lf 114852565098911132447113276) (lf 131953073455150)))) (node (node (node (node (lf 9518817198302440767492) (lf 123154966773844) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 16040468655) (lf 1112510063635562508) (lf 16040468655) (lf 16040468655)) (node (lf 14832853147) (lf 8191345250811324891172) (lf 14832853147) (lf 14832853147)) (lf 70927023726687)) (node (node (lf 1237139) (lf 9371909845535072895004) (lf 1237139) (lf 1237139)) (node (lf 9076653869361316282518) (lf 135804450734150) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1859683) (lf 1153042459476590672) (lf 1859683) (lf 1859683)) (lf 3293453)) (node (node (lf 12684861595) (lf 1117024660258488360) (lf 12684861595) (lf 12684861595)) (node (lf 12953575611) (lf 8117414143935113560072) (lf 12953575611) (lf 12953575611)) (lf 139104396091627) (lf 3211601)) (node (node (lf 3154452519) (lf 1080989268317077576) (lf 3154452519) (lf 3154452519)) (node (lf 1679501) (lf 1062926485121794060) (lf 1679501) (lf 1679501)) (lf 7852433461) (lf 756688309945958424))) (node (node (node (lf 1368199) (lf 1080956279746527256) (lf 1368199) (lf 1368199)) (node (lf 106114751766697) (lf 135800021450778) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709890863261) (lf 999895880608383024) (lf 123709890863261) (lf 123709890863261)) (lf 2105473)) (node (node (lf 2080579607) (lf 963864888861179934) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 135805658841168) (lf 12416524441) (lf 12416524441)) (lf 134706081079461) (lf 3309861)) (node (node (lf 14966579355) (lf 1144016571477246010) (lf 14966579355) (lf 14966579355)) (node (lf 8657575985) (lf 8191345235418162102280) (lf 8657575985) (lf 8657575985)) (lf 13503584176538450182222) (lf 3195229)) (node (node (lf 31338833158153) (lf 1135043461646352504) (lf 31338833158153) (lf 31338833158153)) (node (lf 1513262256791076936) (lf 792718201510559770) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 13872528070710259515448) (lf 86871082958878))) (node (node (node (lf 756688309946753158) (lf 9150341751067296202780) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 417811) (lf 846775148047990832) (lf 417811) (lf 417811)) (node (lf 69825364418591) (lf 1153024867290366012) (lf 69825364418591) (lf 69825364418591)) (lf 141304358969537)) (node (node (lf 10268893321) (lf 864785697729937448) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311931) (lf 630578719991365640) (lf 68723839311931) (lf 68723839311931)) (lf 8121016393) (lf 3424565)) (node (node (lf 1297089473536049176) (lf 1008923975818674262) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 15369609417) (lf 6493992581253686394892) (lf 15369609417) (lf 15369609417)) (lf 132507192107185) (lf 3260781)) (node (node (lf 828755251310133384) (lf 135798813409288) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 52232641470535) (lf 1062934181703188506) (lf 52232641470535) (lf 52232641470535)) (lf 16846250171) (lf 98967590404148))) (node (node (node (lf 11745239175) (lf 8264952078723155656732) (lf 11745239175) (lf 11745239175)) (node (lf 9002857885867424759972) (lf 103366106071100) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690051153) (lf 129749620490310) (lf 53332690051153) (lf 53332690051153)) (lf 9482761497348356702400)) (node (node (lf 837756402579759250) (lf 9298023796645367906344) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557073053) (lf 738665110377365512) (lf 106115557073053) (lf 106115557073053)) (lf 909419) (lf 3408193)) (node (node (lf 95119098552483) (lf 1135043457082949752) (lf 95119098552483) (lf 95119098552483)) (node (lf 1646729) (lf 9445525676248111906828) (lf 1646729) (lf 1646729)) (lf 2056439) (lf 3449251)) (node (node (lf 130303739076749) (lf 806234502648332300) (lf 130303739076749) (lf 130303739076749)) (node (lf 136354475983048) (lf 8117414159328276348964) (lf 136354475983048) (lf 136354475983048)) (lf 139105067180253) (lf 98965710864436)))) (node (node (node (node (lf 10872832134) (lf 131955757809750) (lf 10872832134) (lf 10872832134)) (node (lf 1450033) (lf 1112518859728715788) (lf 1450033) (lf 1450033)) (node (lf 14698569883) (lf 846773491667009584) (lf 14698569883) (lf 14698569883)) (lf 115457138711704186634616894)) (node (node (lf 14161207443) (lf 8486529180390187106332) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 135805524607046) (lf 8120639541) (lf 8120639541)) (node (lf 15369789603) (lf 1071986461069115472) (lf 15369789603) (lf 15369789603)) (lf 3195163)) (node (node (lf 121508719730843) (lf 131953073684526) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325087) (lf 9445579717244617195528) (lf 12819325087) (lf 12819325087)) (lf 139104396091621) (lf 3342673)) (node (node (lf 15503532199) (lf 1117024662405972040) (lf 15503532199) (lf 15503532199)) (node (lf 1695823) (lf 8707854071681992327180) (lf 1695823) (lf 1695823)) (lf 16980549861) (lf 94568470151196))) (node (node (node (lf 9740205143286557491204) (lf 1080950782456741916) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106114751733905) (lf 1112485875990003748) (lf 106114751733905) (lf 106114751733905)) (node (lf 1135030266232520860) (lf 8191345257408394657840) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70927023808577)) (node (node (lf 10268893319) (lf 1144008873956327454) (lf 10268893319) (lf 10268893319)) (node (lf 4094124059) (lf 1112519964609069148) (lf 4094124059) (lf 4094124059)) (lf 1892455) (lf 3244331)) (node (node (lf 999903581552459926) (lf 963880282963492936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744817) (lf 8781650052977196253192) (lf 141300197744817) (lf 141300197744817)) (lf 132507192090799) (lf 3162463)) (node (node (lf 3288670217) (lf 1112473779482869768) (lf 3288670217) (lf 3288670217)) (node (lf 5839167571) (lf 846761397039104026) (lf 5839167571) (lf 5839167571)) (lf 8523849851) (lf 94569275457576))) (node (node (node (lf 1155085) (lf 864785696924631068) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 98418102501424) (lf 1466515) (lf 1466515)) (node (lf 140202833862871) (lf 1071960072789819452) (lf 140202833862871) (lf 140202833862871)) (lf 141304224751841)) (node (node (lf 1253513) (lf 1026915284315570216) (lf 1253513) (lf 1253513)) (node (lf 35738221977629) (lf 8781280757807751200776) (lf 35738221977629) (lf 35738221977629)) (lf 8120999977) (lf 3424567)) (node (node (lf 11208532131) (lf 131956429127776) (lf 11208532131) (lf 11208532131)) (node (lf 1867976) (lf 8117306059743079727116) (lf 1867976) (lf 1867976)) (lf 132507124990128) (lf 3211631)) (node (node (lf 163831125229602) (lf 135798813491208) (lf 163831125229602) (lf 163831125229602)) (node (lf 14430134423) (lf 8707854079378573721626) (lf 14430134423) (lf 14430134423)) (lf 68727732019293) (lf 117659288076374))) (node (node (node (lf 113260302041222) (lf 1080966175619760156) (lf 113260302041222) (lf 113260302041222)) (node (lf 1515687) (lf 103362079621180) (lf 1515687) (lf 1515687)) (node (lf 6510338129) (lf 1062970465587003462) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 1286173) (lf 9150485872852442087464) (lf 1286173) (lf 1286173)) (node (lf 7084401006900703232156) (lf 8707601867903835865096) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15906726115) (lf 3162439)) (node (node (lf 125905692565667) (lf 9298023803242437673012) (lf 125905692565667) (lf 125905692565667)) (node (lf 876611) (lf 8191201122429109239820) (lf 876611) (lf 876611)) (lf 2056371) (lf 3375485)) (node (node (lf 1062952877965025420) (lf 1112485874379390988) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 136354475868312) (lf 9445579732637779984420) (lf 136354475868312) (lf 136354475868312)) (lf 141304224653501) (lf 1135006071808557108))))) (node (node (node (node (node (lf 548869) (lf 1008911879311720512) (lf 548869) (lf 548869)) (node (lf 4228259887) (lf 76973800472588) (lf 4228259887) (lf 4228259887)) (node (lf 6241869851) (lf 1071946878650204196) (lf 6241869851) (lf 6241869851)) (lf 9445872513900345131228)) (node (node (lf 11879456909) (lf 8412616103305648078876) (lf 11879456909) (lf 11879456909)) (node (lf 1466519) (lf 1062952873400696883) (lf 1466519) (lf 1466519)) (node (lf 8657838161) (lf 1153043558988234822) (lf 8657838161) (lf 8657838161)) (lf 3260681)) (node (node (lf 51129237069837) (lf 1080987067146305576) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808193998979228) (lf 8117360100739585015816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1941613) (lf 3162443)) (node (node (lf 125906229502117) (lf 8412724209487914467392) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925325) (lf 990868890010042380) (lf 1925325) (lf 1925325)) (lf 8389599349) (lf 3359103))) (node (node (node (lf 4764803079) (lf 1144037460319125600) (lf 4764803079) (lf 4764803079)) (node (lf 167130062790696) (lf 738675004706947098) (lf 167130062790696) (lf 167130062790696)) (node (lf 68725987057749) (lf 96762392526896) (lf 68725987057749) (lf 68725987057749)) (lf 140204578824383)) (node (node (lf 12147990681) (lf 1117024659453181980) (lf 12147990681) (lf 12147990681)) (node (lf 12953526453) (lf 135804450734160) (lf 12953526453) (lf 12953526453)) (lf 7315693667) (lf 3211553)) (node (node (lf 990895282651873420) (lf 864793394579767354) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9371810785588751483038) (lf 1071931485487415304) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9298240007368016167084) (lf 3539285)) (node (node (lf 15503515783) (lf 1135039062526099552) (lf 15503515783) (lf 15503515783)) (node (lf 7449731143) (lf 8781713105571002810380) (lf 7449731143) (lf 7449731143)) (lf 974951) (lf 1026906486611935260))) (node (node (node (lf 110510650499207) (lf 7084306414808068325404) (lf 110510650499207) (lf 110510650499207)) (node (lf 8855234388183685070992) (lf 98417297195044) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332690001999) (lf 9445795912016963928112) (lf 53332690001999) (lf 53332690001999)) (lf 14167680482238421467232)) (node (node (lf 14429708439) (lf 131951999221790) (lf 14429708439) (lf 14429708439)) (node (lf 855787295844221082) (lf 1112519965682810988) (lf 855787295844221082) (lf 855787295844221082)) (lf 135255904018658) (lf 3178801)) (node (node (lf 4362313753) (lf 1144024268058640456) (lf 4362313753) (lf 4362313753)) (node (lf 1153027620231151800) (lf 693631313126834188) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9372026984762366017742) (lf 3514795)) (node (node (lf 101716705222821) (lf 792708309194244104) (lf 101716705222821) (lf 101716705222821)) (node (lf 119861130453138) (lf 84667764621338) (lf 119861130453138) (lf 119861130453138)) (lf 17114833147) (lf 92368641097768))) (node (node (node (lf 95118293082253) (lf 131952939335708) (lf 95118293082253) (lf 95118293082253)) (node (lf 103916265447589) (lf 1062946276330856496) (lf 103916265447589) (lf 103916265447589)) (node (lf 9371954918371161194702) (lf 8707863105269526151228) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141303956250817)) (node (node (lf 50031738724379) (lf 7084360464600666636328) (lf 50031738724379) (lf 50031738724379)) (node (lf 11658900736126696718364) (lf 693629114103578632) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 1621361843396739112) (lf 3522875)) (node (node (lf 55528894308389) (lf 131956697563236) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 6936768482219049484300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 958547) (lf 3391859)) (node (node (lf 97318390243469) (lf 1062947927477813256) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101255833) (lf 8117360116132747804708) (lf 15101255833) (lf 15101255833)) (lf 68726792364093) (lf 136350985748600)))) (node (node (node (node (lf 286739) (lf 1144019868133081152) (lf 286739) (lf 286739)) (node (lf 131403519221927) (lf 990868890009886732) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967087323) (lf 1062939679261327396) (lf 14967087323) (lf 14967087323)) (lf 9335178535360133824700)) (node (node (lf 1204243) (lf 131951865004060) (lf 1204243) (lf 1204243)) (node (lf 1368215) (lf 12013142086) (lf 1368215) (lf 1368215)) (node (lf 17248821471) (lf 999920069864292432) (lf 17248821471) (lf 17248821471)) (lf 3195149)) (node (node (lf 6241624093) (lf 9150611973642008690728) (lf 6241624093) (lf 6241624093)) (node (lf 4228341791) (lf 9445525674049088651272) (lf 4228341791) (lf 4228341791)) (lf 1639378441399517284) (lf 3293515)) (node (node (lf 1026919682631049378) (lf 1135039060378615872) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128657491869900) (lf 1152998479011299340) (lf 128657491869900) (lf 128657491869900)) (lf 8389566565) (lf 3309953))) (node (node (node (lf 10134560903) (lf 136355549151352) (lf 10134560903) (lf 10134560903)) (node (lf 132503030849705) (lf 135800021368858) (lf 132503030849705) (lf 132503030849705)) (node (lf 12839366271999406669852) (lf 1071953475719970864) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445881521099733975230)) (node (node (lf 12080840850) (lf 1080956280149180446) (lf 12080840850) (lf 12080840850)) (node (lf 12953526441) (lf 129754385449040) (lf 12953526441) (lf 12953526441)) (lf 130307497681061) (lf 3178789)) (node (node (lf 6375596059) (lf 131953878990906) (lf 6375596059) (lf 6375596059)) (node (lf 70922862567473) (lf 1062924286098538504) (lf 70922862567473) (lf 70922862567473)) (lf 9298240007367613317292) (lf 3539287)) (node (node (lf 2751782921) (lf 9150621013826612281444) (lf 2751782921) (lf 2751782921)) (node (lf 1958095) (lf 738675006653104154) (lf 1958095) (lf 1958095)) (lf 2023655) (lf 1134992877669023772))) (node (node (node (lf 110511187435657) (lf 8412471988117571960860) (lf 110511187435657) (lf 110511187435657)) (node (lf 434227) (lf 999897534573559844) (lf 434227) (lf 434227)) (node (lf 69825498701855) (lf 999902477678067772) (lf 69825498701855) (lf 69825498701855)) (lf 141304359002305)) (node (node (lf 1677910025) (lf 1135039058096914462) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 6493884492663606050824) (lf 1548349) (lf 1548349)) (lf 8121016421) (lf 3309873)) (node (node (lf 1297071879068287000) (lf 136350985551956) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 581699) (lf 8707556834106585333772) (lf 581699) (lf 581699)) (lf 9372026984762097385646) (lf 3178861)) (node (node (lf 6789194545579406164104) (lf 846751504722788360) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 186924762046546) (lf 1153006175592693786) (lf 186924762046546) (lf 186924762046546)) (lf 17114816747) (lf 131952670801960))) (node (node (node (lf 112161729937549) (lf 1080959578549895196) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685058213) (lf 1153019922709741616) (lf 12685058213) (lf 12685058213)) (node (lf 9371954918370892693662) (lf 9445804925813288452156) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9482770506747171569856)) (node (node (lf 10404369013426366930962) (lf 8265006128515753967656) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557138605) (lf 8781343808202534502408) (lf 106115557138605) (lf 106115557138605)) (lf 7315742819) (lf 3309885)) (node (node (lf 88255274414891845003001860) (lf 136355549380728) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 8191147079233580695564) (lf 44535120453641) (lf 44535120453641)) (lf 2007267) (lf 3375481)) (node (node (lf 130304007577741) (lf 806229005090111500) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101141145) (lf 9445525689442251440164) (lf 15101141145) (lf 15101141145)) (lf 114852675792886373586534460) (lf 837768496401563700)))) (node (node (node (node (lf 1204359) (lf 16107307092) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 999897532962947084) (lf 16040452263) (lf 16040452263)) (node (lf 14967070931) (lf 8707854084876131860516) (lf 14967070931) (lf 14967070931)) (lf 69827243663455)) (node (node (lf 1269907) (lf 1080987066340999196) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 122057803939910) (lf 1515577) (lf 1515577)) (node (lf 7181492323) (lf 1062971565098647632) (lf 7181492323) (lf 7181492323)) (lf 3326221)) (node (node (lf 14832345243) (lf 1135039058768003112) (lf 14832345243) (lf 14832345243)) (node (lf 12953575599) (lf 8191201120230085984264) (lf 12953575599) (lf 12953575599)) (lf 132507057873069) (lf 3244369)) (node (node (lf 11342766243) (lf 9150611991234194735176) (lf 11342766243) (lf 11342766243)) (node (lf 15906611405) (lf 1071933684510752780) (lf 15906611405) (lf 15906611405)) (lf 16980582645) (lf 810731505474502680))) (node (node (node (lf 1122313) (lf 774706007795548188) (lf 1122313) (lf 1122313)) (node (lf 97318390276241) (lf 1112518860668239898) (lf 97318390276241) (lf 97318390276241)) (node (lf 139103322218653) (lf 1062946276331094064) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841401)) (node (node (lf 5838725143) (lf 1008900885134966814) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 140754065293392) (lf 16711622825) (lf 16711622825)) (lf 15906676901) (lf 3326245)) (node (node (lf 122608365592731) (lf 1008911881190768704) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788228421268288241712) (lf 8707854069482969071624) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 13503516619794991923246) (lf 3277149)) (node (node (lf 3825541157) (lf 806221308240166920) (lf 3825541157) (lf 3825541157)) (node (lf 184723389923400) (lf 792718202181648410) (lf 184723389923400) (lf 184723389923400)) (lf 17249018101) (lf 963857191340261406))) (node (node (node (lf 900803498022609030) (lf 9297915703657241051164) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1482931) (lf 98418102419504) (lf 1482931) (lf 1482931)) (node (lf 105784551419033653416149022) (lf 990895278289190972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358904033)) (node (node (lf 1253527) (lf 900814494748966952) (lf 1253527) (lf 1253527)) (node (lf 33539064504349) (lf 8117197971152999383048) (lf 33539064504349) (lf 33539064504349)) (lf 8121016361) (lf 3522869)) (node (node (lf 1297089473536032792) (lf 1117010366875762774) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 15302492360) (lf 6936714439023520940044) (lf 15302492360) (lf 15302492360)) (lf 141303419363505) (lf 3309933)) (node (node (lf 828759099802173576) (lf 74772159815688) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12618104422856248672326) (lf 1071941381092147226) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16846119099) (lf 102266125287482))) (node (node (node (lf 13892722823) (lf 9297969746852769595420) (lf 13892722823) (lf 13892722823)) (node (lf 93696104730989123072213014) (lf 135802303070268) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329693) (lf 130849266335814) (lf 70925010329693) (lf 70925010329693)) (lf 3162371)) (node (node (lf 981871590655615122) (lf 8412616109902717845544) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139101174472877) (lf 738665111048454152) (lf 139101174472877) (lf 139101174472877)) (lf 876643) (lf 3440961)) (node (node (lf 99517145063587) (lf 1144050656337707128) (lf 99517145063587) (lf 99517145063587)) (node (lf 745551) (lf 846753700457709580) (lf 745551) (lf 745551)) (lf 2023651) (lf 3539321)) (node (node (lf 130304812884109) (lf 738667312688955404) (lf 130304812884109) (lf 130304812884109)) (node (lf 123159665246360) (lf 8191201135623248773156) (lf 123159665246360) (lf 123159665246360)) (lf 139105067049149) (lf 1008905282241953844)))) (node (node (node (node (lf 872488965) (lf 1144031962760986710) (lf 872488965) (lf 872488965)) (node (lf 35737416622121) (lf 1071955127001006092) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846119067) (lf 846773492338098224) (lf 16846119067) (lf 16846119067)) (lf 141304358985967)) (node (node (lf 14161240211) (lf 1080989265364287516) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 130853897093190) (lf 8120705081) (lf 8120705081)) (node (lf 15772475619) (lf 1153051255569743952) (lf 15772475619) (lf 15772475619)) (lf 3277083)) (node (node (lf 12684861581) (lf 837768498280611892) (lf 12684861581) (lf 12684861581)) (node (lf 17114325179) (lf 74772159971336) (lf 17114325179) (lf 17114325179)) (lf 132507057823917) (lf 3375445)) (node (node (lf 11745419427) (lf 1117015860944044116) (lf 11745419427) (lf 11745419427)) (node (lf 5436465223) (lf 8781641047976964751372) (lf 5436465223) (lf 5436465223)) (lf 16980549813) (lf 810733704497758236))) (node (node (node (lf 9740205152082650513412) (lf 9371657643955939688476) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132504104607913) (lf 846775147242684452) (lf 132504104607913) (lf 132504104607913)) (node (lf 9298167940976811278492) (lf 8707854091473201627184) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889590881)) (node (node (lf 14429659287) (lf 8264925058224903012382) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 1153042462899437660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6913024071) (lf 3260715)) (node (node (lf 6509813789) (lf 1026930677746794568) (lf 6509813789) (lf 6509813789)) (node (lf 141300197728441) (lf 8781713103371979554824) (lf 141300197728441) (lf 141300197728441)) (lf 140203907735783) (lf 3211615)) (node (node (lf 3825541129) (lf 806234502379896840) (lf 3825541129) (lf 3825541129)) (node (lf 6107619411) (lf 846761397710192666) (lf 6107619411) (lf 6107619411)) (lf 8389615723) (lf 810740301567524904))) (node (node (node (lf 147336437276676) (lf 900814493943660572) (lf 147336437276676) (lf 147336437276676)) (node (lf 1482805) (lf 135801497845808) (lf 1482805) (lf 1482805)) (node (lf 140202833862863) (lf 1153024867290447932) (lf 140202833862863) (lf 140202833862863)) (lf 141304224751809)) (node (node (lf 1515673) (lf 1035922483570327592) (lf 1515673) (lf 1515673)) (node (lf 68723839311925) (lf 9445363544462503018504) (lf 68723839311925) (lf 68723839311925)) (lf 6778593321) (lf 3522871)) (node (node (lf 15235063971) (lf 1117015864433901664) (lf 15235063971) (lf 15235063971)) (node (lf 1867980) (lf 8191093036038052151308) (lf 1867980) (lf 1867980)) (lf 1153054011731837104) (lf 3285391)) (node (node (lf 163834346455074) (lf 990890333439754248) (lf 163834346455074) (lf 163834346455074)) (node (lf 14967038103) (lf 8781641055673546145818) (lf 14967038103) (lf 14967038103)) (lf 70926889492573) (lf 123156846215264))) (node (node (node (lf 113261375783046) (lf 9297996768450533867548) (lf 113261375783046) (lf 113261375783046)) (node (lf 1515671) (lf 135802303152188) (lf 1515671) (lf 1515671)) (node (lf 8657838175) (lf 1071977664975962182) (lf 8657838175) (lf 8657838175)) (lf 3383707)) (node (node (lf 1946378253) (lf 1008898681950863400) (lf 1946378253) (lf 1946378253)) (node (lf 9298023808194401697964) (lf 8781388844198808289288) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16846266603) (lf 3211591)) (node (node (lf 125906229436579) (lf 9298167918430513791028) (lf 125906229436579) (lf 125906229436579)) (node (lf 876635) (lf 8707709956493916209164) (lf 876635) (lf 876635)) (lf 1859795) (lf 3416479)) (node (node (lf 1062952877763625100) (lf 846775145632071692) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794139) (lf 90165322760228) (lf 1794139) (lf 1794139)) (lf 141304224522429) (lf 1144013271063314484))))))
set_option maxRecDepth 524288 in
private def p27811 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36661968db29b1b120c6d24d799b1a31f25e7c483021e260e3aa8ce90861150619683a300d2365410e839d06f20e642078d99191a322c1a4850d0ea21dec36482230406020c00b838f0a0635e455186290a820b244c180fb057a2f3a6ccc39d065a0de46cc8621191236d62868db38ea21dec3648d9a9b63123c2364daf86f2080c15e81e09b2b08741ce832d1b2a1dec3648223040636b60408dab810636a6016808c9b2b0de43a8850d1b29368e5918b2716522f2e2078621179536662078bcb891a11b2034cd9906f201a428687550ebe1cdc3a8877b0c6a08741ce8da31b4e2c441a48bca9b4f00b4042807c97971b2410e839d06ee0cbc11182030102020c0428017090e2f2c5908da5821e10c25e5c48707422c8c31a839d09162f2a6d1c37900d214343a8877b1b431c542438d9f86e60eea6cdc1bd044d2f2e1cc893700ce22046858d9b02022f2a6ccc37900d214343a8877b0d920e746cc4d9d812e342a6cccd9d005a36640414d77803e35da6cec21d011a02046ccc2031b270cd4111406998a20cbc1ce8d991b260e846418635043a0d242438d8d100e24dc63e80691b37103c6c34d9998a208741ce8b8b1b2a1dec3648223044e080c0d58083002e00640168b25003e06c40308c050d2a1d0c3778d9701fa04440828c7d1a162f326cbc2e704be07f40c44d9597161a3c6c84d9398a20cbc1d08c8308e636342458c7c9b23042c0314d8d98a20e846418d8d01fa04245e68d8f812e106c07b4d8d98a236345c5839d06ee10c439c87370e6a1d0c3af877b0d9e1c643538223044e0eec1018081010a2c9401c81569b1b0ddc0888cec9b1724ec033880c9b130de42868c829b0f11b44c48d858a82157a6c1c68f0ea20de42868b251716360600f80609aff0eec6bec2271af7352438d4d79891611b26bbc3791abd35d62d885ad08e135ce1c283831ae316c42d684669adf072c02d4d4d80be1a3434787790ef61a6c34180eb001200fa651c48719450ec624183b1073e0e442438c808d6b007c01f43b1872635341c883b10d6a0e541cf83a306f20ddc23983850706120c63e8c7f170e18842368467025204d40938bc9021634b4031850b0d1a12943bc835d0d360fa4075808f01551ad61cf848318990ec62418391072a0e7c1d883a306ee11cc1c2838318fa31fc5c3862108da04a409a8bc901fe018c34a868d0d1e1d0c3bc877b0d6a1a6c34180eb011e003c00180091ade02bc12f826f180212ac0b84d6f819a037401e8b208d3f1d7c34f4d6d824610f26b5c0630d1a35a63bc869b1acf0af40764d658aae15326b1c62108d935860d98cf89a5b1d3c3ab87790e861a6c34a8d2c9abf353c0304d5b8bce356a6aec0970155356e0888d598a1a32fc0314d578a1a355669f87389aa7097412d801c9aa3017c6a7ccbf0a1935361cf83a109060e4463d4cf7803e33da6a5c5db0a1933de0de8cf69a931d0c3674d47873601c26a2c39106b1350e24183ba9a8332fc2854d3f8e861d5a237c39500e111ae237838908d515062a0853b071d344e2d6831f1a2518be2d6862e85db0bb42e686089a7b0dd41ae42c784b20b1a69dc15b197934e634b84f10de61c4638883809a6f01841da8d358d2e1bcc38e42c7863a0b1a699c03f0d0b1db43424d318ef61d4237ac6f504c534be18d865906950afe1f3847081cb094407282be8f13094415f47878f121e1a696c05f000603aa695c6fd0e9d34a6346805e9a4f33043464d25800e017a691c73d0ef21c4a37cc6f90df61e12690c0dd00ad1b863c486e09a3f0744144834a9a3b0c8c2a5451d8b3a147268dc28904f6075a2ddc5ab056e16ea36bc5ab0b7519f633e86d684c7093c13145c78b5a171c31547218efe1c8268ac47109251dce2d78d16879b0ef41e646f78dee1b663ba87728a3b147430446999a2a1dc233fc1510d1e1dec35340d384ee1b6433f869901a534662d5859b055a16ea3b2c67f0eca15a268bc49909951bd637a8d158efe1b4a689c5d30c5d1cae39583d89a2315f414a427584ae09d2687c0dd00b53436278850c8e531e2439441a982ba06a2685c41501ed184612c82c90aea0a52306c6110ada1832684c84711ce0b5c4754d0784b217341654d058b3a183c681c57909750d3612c82c686930d3413d83489a0309ec14481d499ff025c07b42b5856a075a3a6c343067a0a5233dc67b0e9933f60fa839b00dd1b161cc812100d9082e10582770d8a1dd436e4cfb872a01ba0ecc1e700dd074e0e9827d03b113260d28499099133e60118cf780c233d61108cf38d1e1dec3644cf186e23342677c7790d7133b6031843119d71a4c674c75f0e6d339e2558ce5837205b2670c4fb19c2058c671c4b706bd33860d0819f0a95337e2ce858499bb00840dc803e99b719ec3604cd989f60e3a66bc7430d6933563bd86ba99a7106c1c74cbd804632f40304cd1804e00fa667c4f50412077a666c05900ae0ad40e8472b8ad21cac665c77f0ecd332635786fd8ef21bf2663c6b10ef61a0a662c4f10a1507260e4805899871ae43bc868c99831de434d4cbf8eae1d0c34a4cbd82da32ee34886b38eda1aca65cc4ab0a150f661de83d88143028400e4cb78756153a65ac5af033a0a52659c3af010532c60bc801c995f0e541ad4cad9366134c48a4cab89a22672654c29905a20cda653c1750039) (q (ReplayFast.packedGroup 6 0x376c01c839d1b4e37c468b8c7d164a0cb40de8db186e6089c6bd8d429a2f0e8c1ce85e718fe32043108d171792106c6d84d17865a0e8c63f8621152a0e746cb8083006a123c236838d0aa2345c1af4df1873a376c1d183851be232246f68c8a9be30e141d1839d0bce31fc6408ded8c4236c26f5c039074201a46f58ded190537be08d8415092210fa6f6c3a10bc2321c1cc85db0242124422146ad8de61ab26f5c03900d2176c6f34de99b8a1a9c3bd869d1acd379e2078de5873204842204de39bbe0e3a6eec40f1bb9377e28185010b0936f6090843e807301a46de803905c52f3e1b98bce9bb717842f18c7c85c731d42f38c70807301a46de8ddb043a0e741bb832d0216364434a868d0d1e1d0c3bc877b0d9e1a6c3538223040600e41718dad025204d46e284831ace2f226edcb8b0bce2e1a01cc3b10d1e00e43bd81290d4e37161968152807336f41d886970de61c741dd868f0ef61a9c34a87430d9e0e7419681570446089c1018039010600b46e24dd7803207f40c54dbd873a0e446de82e318ea2e146c8832d0d2a1d0c3678223044e080c6eb807f005a37660de8b1e9baf2e146c886950e860de46eb42e3873a0e845c48c83065a364434a87430d9e088c11382031bb201fc01682e29bb30de41d08b891b221a543a18dd78eae142c252821d011a0dd41ad4dbd872201a42ed840f1b7a31d42f08ddd18f136f61c8821d073a0e8c6de8ddf171632241968d910d1e1dec3538ddb011a37646eb84871bc304a40a94ddb971601a42ed802d1bb5377e1c880690bc237846eccdbd081e01a42ed839d1bbe0cb46c886950d1e1d0c3bd86cf0d4e088c1018dd90101378603485e10722176c10e808d005a376c6efc40f171e377624684389bb70cb46de840f073a364434a868f0e861dec36786a70446080c0418dd98252054c23984389baf2f2c1a481fd0fb137560c6826b0529374e1118153040604a40414dd19b9e31dc1d48c729b9f0e8c1d08c849b9b150c0fe89389b9708241114dc9819a02aa6e2c37915a62c946ad8b209b8718842a645978b2e183a2e6c5cd05911bae3bd86ea9b670ac41a24d9984d602ba6c6ccef0e9d35a61b5803e85c706f4591406980d2312c0348d69065a043c07e837918ea36e41718c709ad301a46c68db31b3204a4196837918e631d428687511ad21dec5e386a702a611cc23c8c711b830e6408d8dbb882a10ea6ccc32d00d236346e2839d06f231d428687510eaa36643bd875f178e1b243768223044e0b9c1728203035606c412f82bb0102020c5ff8017003203d403381889b1b01a46c68c4a9b6b080c0ef4d8d86f236ec07e832d1b1a042c0878b8b170e0b8e2868097082a1d5407c875f05761bb4171825f016136ce0348c4b1b6601a46da81351b7304045e34db59b6603f40348101021e2f1c6ce8c709b6701a46258dc106f2370c0948135065a36e46d98db5179936e603483791ad236e26e3c6610691370e1968069073a0de46e18db90ea21d543bd875f0d921bb411182e504060aec0418017178e106c07d4dc5873a369c58f4dc386f236646dc4dc19b7603f46de8b7701fe04345de8c4d1b7f04d46ce4dbd9b7a04d46c64dbd81fa363c6c64dbb80d22e14034837900c61a543a187571b73143463a4db78a1a36663aa875f0dda34b615e82e48a831bcc34b406980d204a41d083790a82313c62881350a1a2ef43a887550ef61d7c35387371b6e2c446968b77010a366407e810300da0e646264d2d86ee03fc6964db786f214343aa875f0e6e1d443bd87150d921a9c1d08c4f1aee2ddc6cc8103189a356462a8487066a36da6ccc3a1189e36646268d5918aa121c19a81529b330ddc6c4c4830861356620783990242123421d454187420e742a08d89065a1d443ab877b0e861b2434a822304063564591802d00fe02146c88b889ab315041d08d991b1115062a08d589b6f055411380390775368e3af86a89ab301a40948135065a35646d981011b4536ce1ce8379179a2b9c286802d010a1d4403f877b040636be36482229b470cb41ce83791ad21434592802d010a01fc6cbc2031b5e088c6cac6b90ef21b1a6acc32d00d204a46ac8d8d821604045a34d5986f236345a38d59179936361bc83771ad214345c580630d2a1a3434787430ef21dec377869b0d4e0b9c075814f04be360e0478d79819a02ba6b4c3771ad21d3a2a0c069026a35e42a08101021e2f222a0c32d06f2360c2868c7d1b36150436487358ef61cd26c1c32d0eaa1d7c376873705ca150415e8bc89af301a409a8d7902520de41bb8d990a1a2f3419681011b361b24366877b0ebe1a7437586a901d60b9c0a7808f04be033409080a88dab0cb46cd45658dba1b5413b856504c935e601b821d073a360c046877b0d9235e45c5832d0216088c1138063040606ac0d8869500fe30143a180190dde365a6bcc0371b061dec364821d073a0de42868d770e9e1d545a387790ebe0cb408086b90dda089c6d781ab036201fc5ac80191b2d15061bb8d8c80d30e8c03483a1073a0de42a08c4f18aa3144629850d17961d54626875f0e6e0e846278377090610c407e81031b1e2ef25e7c1bd007d15061d1806907420e741bc83771b2a369c2a08b251b4614345e78b208a830e8419685411b6636222a0c54106f20cb46bc8d990a1935e663e84831af1) (ReplayFast.packedGroup 6 0x2c221ac435073e04d429e85658202043c5e8453d886a04d4094832d073e0de41bb85650a1a1d443aa877b0ebe1a9c36486ed0e6e0b9429e829b08650c3615e8ae885370cb4173859505ca0e7c1ce8223044e053c1018ddb053634b4574429b85360c340ca824f019e06c413286d30efe1b6c13b82bd1465159619683770bce2f4429e80ed0d361de4363839d0446089c10181bd1bb62caa21ac39f086a03f4080810f1b1e2f4221ac32d074e0e7c1bc85650836231421a850d0ea21d543bd875f0d921bb417282bb01f6005c6dc8cb2886b0e7c1d38565083610d4462c32d073a0de464985e70a1a1d443aa877b0ebe1b24376822305ca080c15d885d810620ce00b80fa8acb0e746d3832d073e0de42b2839f074e20cc21ac5e10bce3254247839d1b4e0e7c2f38b2b0bc210d464a4833865a0de46498bd70bce36da2b2c50d0ea21d543bd875f0d921bb42b282e48e8b0af45ec4565865a0af46cd8ae88a7b0af45e844898032062a21ac621065a0e741bc846d070a37e2176c019031102b61648039074a0e7c1bc80ad191e2e4c6ad8c96815b00e41cf832d043a0e746b38039073e0b24196837905da04a409a8127086a179c286874f0ea21d543ab87790ef61d7c3a1869b0d4e1bb434a80ac886b2e442448bd085db00e41cf82c9065a08740fe82ed091e0d24306893b0bc2179c64a42ed843a0e7c1d382ed073a36b40fe82190a7a0cb421a81270836358c2b2453d8216043c5c8443590ba20dc431834502860ac441942ed86f2324c6ad8b96859300e41d2839f073a0de41648473086a0e6429e87451936325c2f0832f0a1a1d443aa877b0ebe1a9c36486ed118a04a40a980fd02022f4c20a809701f201c422080b10b3e0bb23a2c48b059114f624882c8886b11cc1cf821d073a0cb421a8b950216353c6c84435873e0e9c2398d85091a0cb4207821d073a0de421a8129026a1d142f0850d0ea21d5c3bd87430d4e1a546c88dc5086f04045a44435869236b421a80fd021604046ce8b48886b10dc0fe893910ba14f421a838e886f32842af85e1110610dc4c74d85874a0e7c10e839d1726042c1968e011a9f1a5434787430ef61b3c353822302a6080c685c1291b590b2601c82c91a9e0e641d2839f073a0de46c28c9b192e1784197850d0e9e1d443aa87790ef61d7c34d86c90dda23140948d0b01fa04046dd8bd29a170e941cf837705ca0b9c12f8d0b082a2f4c075808f024202c2685c399057a2f4c08d843a918b088c1018083002e231407e81011a162f4a462c2e505ce097c701454588da23142a2838e9b0b103c6a78d6b8732048421d48c588da02046c38d851189353e6b583a5073e0de464d8c970bc2353c7004d6b873e08741ce840f065a15946b3cb951b221a543a186cf0446080c6d68129026a12245ea4565865a0e7c1bc8565025204d43a285e10a1a1d543ab875f0e861bb434a8d9116922aa60808d2c8e8b2e642448bd88acb0cb410e83a7073e0e741bc8dad08da080c2b285e10a1a1d443bd8dae8acb0d246e68ca0859300e41d383a5073e0e741648c97193a2f2c094813517aa12246ac8b94891304041bb8d6a859300e46f98d6706f214343aa875f0dda1d443bd86c90d4e18d41d2839f1ab22aac6ff85f3091203f40808bd3082a025c07c8d0b063a0b22244c32d08460e7417282e704be380c0948aa90446089c0a7815304060654186829b1bb62cb40d880cf0aca12243ba87449c070cb46d38b2d0446089c10181ab036202040418c0d002e00640c480671a160af45e948c5918a24e409f80671105359e1bc8df30a1a1d5c3a186950072359c700c3a5073e36445c94d6780720de46f9850d0eae1d0c34a8e010e9e1de434d839f073a0ddc5e58129026a36445a481011acd02b61bb8d911692040407582e7029e023c12f80cd015938061d3839f1b222e5a6f9cdf30bb637fe1cc8121088537ee252850a9be700e41c885db074a0e7c1bc8df51726364434a87430eae37ca6fac40f0871365e3af868680d31cd438a40399b2e00e46258c5100d231341ca8deb0ef61c546a18def86d60d626f5c3791be937a609a8d8e9b7b1d443bd87149b2f00e462580691b2d36e610182229b2f2ddc6268c5106f2120c086869780c61a5434b87430de61d5c38e8d178a160eec396c4a506d60d72034c03918960e8462780690bb61cb42458399081e087421f8ddd18aa0d2419a8487126e019c403472d8072312c1d08c4f091600e462583a1189e01a42ed80450e5922c61c884388e5b3154625821d06920cd424381fd126d01161c88ddc8087011400080428d570a2c1a2444d8d26368c0ab44478eea1cb2171c259059100e603485db00721aac63a82e30bc231e468b83990bb6111c6f7812907320ddc6dc8bc7024211342214447873237bc1ce8c73065a2a441bb8db9178e04bc6cb8081010600cc223844d88e637a2223c399089a019c21f883b0822111c1f08838889b22c445b88b9089a196445e4d979b2e2f1a68bcc79091a0e642078dbc8d5701a41d08deb0d5631ec2f38c828d5701a46f58039073a345c09481351bf631f45e6832d0906043c6cb8dc51bb61aac5928dfd8e861b3c6cd4dfb873a0de42f38bc9065a365c6ed8b21072a37e60de82270d9237de3bd8df58ea237ce2858df1894a0d7a6edc02d010a01fa68bc0691bd6))) (q (q (ReplayFast.packedGroup 6 0xf5a1ecc5a907b116d62d185b48b4b169430e461b8b4a186a1b2c34f06c90da61a7836884c3133c655424f849e0982132c24f04c90d9e1a783668e5b0c2c65445cd84b2173237dc6fb1a591c8e1d6872c8df70e7c6e746e78df61b9a13bc77504ed1bce3ba87228de31bcc37846c38de61b0a35bc6f30d6d1a8e37986a28e0f1dec38340158ef60052358c77b0d611c963a3872485931dfc16446e38efe1b8a39ec7430f1d1bbe3a186ee8e631db43a547018eda1c0236dc7790db519de3bc86768e1f1de43ad470d8ef21cf22b4c76b0ad11c2e3b48568881b1cc420643818e1a0e02384c70b07011c1e38483808dbb1c3c1c046db8e0e0e0213bc6dd04ed19e636d8276802b19e400a46778cee0052264c5af099118ae2d6862a859b096416642cb84b20b2a319c5ad0c6518b62d6862c8c6316b431844cb8b5e132a263c5af098d13362d784cc82c7096c0b143e18b620f823afc3af1acd1d063af87409bf30e446f9c4b906bd353e2098d4e9bd70e4421d4de787060e2421d420d841a06a26f1c20d05291d863a187609ba30e441af4dcd875e08542a54dbf872200c61ba8358805f00bc01882949b7712942884db98982138a6dbc3b71b6b1c54347c77b0d1e018a6d6c01f1b591a2e379868a9b5b365c38a875700bd366e1b683b69b2f0dbc1db4d918b92363e2ce86089b17179c2184d87804e1ad26c2c48f0ce5332e13b856919961b6a6b3c035042e01fa6b1c59d0c1d356609882949a9f10442c24d4d813e378a696cdd1074a0e9c64c4437821610da5e5ccdb0d411b7e13b86fb0dbd2f0615e88028b2f19c42cb86728d3b1dec34e46a99b2e1aa25a2c01b015d28ce1578344930711941fb472d883604d4396478b8f162d140818b7a8f1703fc0868bc08ecf1a0c3abc77b0d1d1d460c181d28e93007c1934737803e0116022805e8e5b03dc376c01700f91b4e3698b9b02122d32369c10502222f6a368c5d10c5d1b3e2f3850c8d83007c0de806119e6089a35dc01f1a991ae600281de8d3700b402a466f8c4608642a6461986320d1413f813c8a8b042c080810f16950a6e1bc83770bce0a6a253c5790a06132c2a84145890a10c2056c25f015d024e37986d0808b1a3c3bd8683064d00e60228039073e02b41d28c59012603f40a28c57081e0e64219c48b0875051607e81031bd22efa049c04500720e7c05683a518b2024c094813b026a04e40a284a7073e0e9c62e8a7f14f608741ce8545073e10cc62d44a7873e315c5df8c5b073a0de41bb84a70a1a1d3c3a887550ef21dec3af869b0d721a0c39b80eb0862003c0018009029a18645898db51bb518660de803a894f0e9c1cf8c5d18b629fc53d821d073a129c2a2cb13005a02146ed8217052a33ec0fc81cb01b60152253c5db074e0e7c62e83a518b20cd462f862106520dc40de83951bd61dec24787490cde0d7c21ac5b3094a13a20bdc3951bed05160568039073e0e9462c8093026a2efc094804518b608741bc8377073205142ed850d0e9e1d443bc877b0d361a9c075808f02421b146ac807100e6317c0fc8335029e0074066817b015105160228039074a0e7c0568de718b1024e0228039073e02b41d38c5d18b60e9462c839d06f20ddc0498c57028a106c21a850d0eaa1d7c39b843108e61214236862118bd10d61d2839f18b2051420d839d074e31742ef8ded18bd0a6e4c1850c828b0e7c1ce8da716260de41bb8bbf053614343a787510eaa1de43bd875f0d361a0c3648737086210d40a28d9a886b0e7c1ce8da716260ddc0758003064d0a6e1cf839d1b4e2c4c14d8433837a10cc1134327837a33c214dc3a7073e31741d28c590bbe317c31085db073a29fc53d832905360aec21a820301060c9c01a8033052a123c2dc866e886b0e7c1ce8da7162606f411084338d920e543bd8dea85370e7c5df839d1b4e2c4c013837906ee0a6c076869b0d421de43a1874f0d021b0428581e103c6129410f8005007e0dac657429b804e0de41bb8141053603bc34d86a10ef21d0c34086c103c2078c10f800500750a6e0138379001e000c0f186b90ef21d3c340850b0e5a00f2049c39f073a0e9c62e83a518b208742078bcb0732317c1a4833509161512022c039073e02b41d28c5916f2011407e80ff021a2efc6df8c56808b00e41cf80ad16f2316c1d38c5d14f20e9462c8a7d043a0de41bb80630d2a1a343a187790eae1a6c286850b0b1e0a6c0948135177e03ac07680930b82011462b81270bbe317c31081fd10da18643c5877f094e0b22022c37900c61a543a187570a1a176c347877b0d4e103c0228c5f066a054c23988b085931d9c2b4429b86f2316c3ab850b094a1b04367821d073a36b4101822103fa06ac0ef815902b6062c5f940ad80720e941cf839d06f20ddc16480ad086a323c64b85e7021e0cb428687510eaa1dec3af86a70d921bb439b82e70866097c35d81290a7a0a6a35dc32d1b4e366c596443580720e7c21a82c9015a28cc09a8bd5065a324408782bd073e0e743698ddb0d7528ce1cf832d1922043c10e8a33083634b41a4860d193e178c6c588849a5b0e7c1d38c9d073a37b2519c39f17aa0af4196810f073e2f541ce8da70d772cbc0de837906ee089c364877b0d3a1aec462c0ef001e078a369c3790406088c3648cd503c110d605682c9086a00e229ec113012e) (ReplayFast.packedGroup 6 0x3b2c09480eb0d423b3669f8cc49d97005c2838c4b069e07241d6807d0106021c1018c1f007213c472f86dc9d931c043844ec7881e04842194e0d812e14f4706846e9d8b061c13a4d91881e04846c84ec39b4e0c846ed41df89e2077a760c00f03bd3afe1cc811b00d938fe1c781331c7d3af666080ea9d7707240dc81bd17e6307c2e9c08703b10c7e2e9831f0c59022e04581ef00dd1aa635481509d73107c20e8eb49d6f0e540438135083601f4040838f002e084471f80fa9d6b12b425985848ef3021c3bc4eb399d20e02756c6810dfa32a26c8c38f1bd60d7c22084911c8636425bcc1a10942058a0e2c02d0112378c0e28eac8543122c21c41c996f20724150802d02b60dd406e805b06ba06ac2528cbc9d63097c0b44eaf852a3ab606d869a9ceb038473a4eab8b3a12ea754c3a90db5378e03e8de300fd07260e48bf29d4b134c1104ea1842e086414a4e79827204ec14a4de38642378a0e4cc4b069e0a840168b791d42315c0868ea51c96316c75481c9183e00e403180970d1a00740ac8e7909e21b6c1ff840101f604d462c41c9805a02240e44ea99d423a9409382a1005a0374753c35d00b606140594ea586ea0a82751c20300fd3a866df82a09d3f045c74ec09701f13a6e1d6838e9d2f0e3c07c8e3f8baa0b8a397c7570efd0a861508b131c7e1cbc6254749811e003c058825f02e11cbe5bc801f021a0c2602f86910d0a39a2150cbf30e5e2de4589801f1c7e043402f86910d0a1a3437e869519b60a847258c5b1d2e005c0128c4b06e200f401f80cd019e0344057826b19521d240d783089d2f38fc58982a10e5e3a5c5bc801f021a017c34886851d36009c6254e9b807a033404b80af06ba37260bf801c8e5f0a847258c5b1c7e108c0938b791626007c086805f0d221a143978017004a312c1b88dc900791cbe589872f1d2f0dc462547a1811e3722397cb1316f2007c71f810d00be2efc346872f080e108c0938cc10d2a34fc15087a1011a0d742528e9718ba3a66276850a9d2f085442f808302fa04a400e808f01d51cbe1ce872e9c7f0a8471f4e958372010a749c27b02793a460978e8f881603aa737c491087138fe6a28c569b33037c6cc42a19c7e0a845894cc389ea077a3adc033006a0a52397c3af1cde1d6a150cb79003e043402f869319d21a44342868d0dfa330434a8cdb06d6312c0138d870e9239a401e82a1035e307c5f980cd019e1cbc04b80af04d632a462e830918b61dae1c98e24861329fc53d8e8d14f229f4661801d006600d414a83090266082c3b580fa9d1b0e1420f841d1d17365c1af476b85761daa661cb79021a29ec53f815902ba05fc1af838519860aec07d8d5982663562397c0cd16f204342118a7914fa2efc09384070156005c04780eb025204b409781430dbe3164217872f075a0f640418e61042a317271fce3f18951c2e392870a9d0f13f41c74e3f98ae2c4c5bc8e87072e38fc07e80ff177e39ae20a8097063a33fa71fcb131d0e315c5898b79003e38fc7348e6a9d0f315c5bc8e8701fa03fc5df8e89882a025c6f583ef01553a1e5bc8c5b18ae007c02f8b7906d6007c01386910d0a1a3437e86951a7e29ec53f83911ba212947348bf31bf212c46a78e8518b20e941b484c118ba0ebc28584eb071d3a166e884b11bf2353c1c883ad09160e3c21c85c91b2e3a0e04c8e709d030e4c0184e7f839a11c273ec39306b139ee06f80d7052939e615d8cc389e2078c66180629cef045c6ae4e7581aa0a52739c0dd162539c61ed83c69cdf13b462e4cd3872e180422045cd89f6334a18ec44101f20c742e64e6d9c9e1612712c4b71c4939ae71c8bf29cd306e46784e67873607d40384e65836634ea731c2a904e939861d384c106c913f627f84fd0b09397e6a482209c9339240b44e5d89fe395272dc4fb075e395272cc4db10a9395e383873e9cab0e4c1c74e5389ea1c1a728c7730a95392e1c98e4a9c9f02641e34e4d8036062a725c4b706b5392612f80b29c8f06c435acd810ece1ad2722c00b1979390e1c984ad0966353c2208519071d390620e85849c7b38f43a44e3b9c76017a71fc76700bd389627d81e91c4938f63b38d809c771a44342803c9c7312dc6e84e37875e369a71ac2b703a138ce1cb8e318bf61492717c02302b601946618cce8cef19dc6944e2d83de33ea715c31f0ba618ca654c3a7195138a6101822099cb12946724e2789f638962aa85289c471a7c1c04e21880e03ba70fc54100bd387637e86809c37079c03540c58c42119a060c0c1018a007270cc5db0a1d385e1cc835e9c2b177c2884e1382b6077a669c3ab19a538462ef850c9c1f13c43834e0d815616840c382ab04e9382e1c1806c9c131b6c3a74723880e10045df872318b1381e70181de9c0b00bc02a4e038d861c42700c39500d937fe34680628eb70eb462c8c4b08021d6a6e7c40701d936b62868d9b86fe10c26cbc4b1097216126b3c499097534b6007816c995733042038cab01d53386660840701de32ae00886da995313041b4478f8a6e1d84381477f803e017a3bdc4f10db51de610a80808eeb0ebc040476d841224723b5c4f103c11be637c85ea8ed311b40e6c5d3063e0b8a0e2c1c5039a0a523adc34f0db51d2e1c48ce0894f15d42534747873e36b23a1c39f1b3519be1cf8d968c3b0ebc33743d78b52)) (q (ReplayFast.packedGroup 6 0xe7c1db4f1b8b5e16b42a34f19844600e462bcd4918ad08a605980ab04ae08a278bcf17122a137c4d84f1789c2136c486402f805e016a78ac8fb132a13744ce4f1389da0e8c36d4f11894a0d726b2c6211ac93c3e083840701d5110e20083a10e0d10f621e838508853c3607f806280b3015c02c81991ce91bc6378873a9e170e6c0364f099a6a0ee2783c26901513c1627881e29e07009c1b34e0b9c16376a780c3af00fd022e1cd808a8a5f0ebc6ed45278a4e0e1c2974c1f833207420cfc01d1aa6067c14a45c98b92172c1c7461b8626186a4cdc019031d265e20086dc93270e441c748fd804612ac60f47898b8a1e2247cc591085a17aa19bc58b0c7a0cdc2da48f7932623f447c84cf11ed264e4cb84dd09ae264a4cbc99b09a6265a77fc4fb0a553bf620783ab071d3bee01180609df332a4000805e9def15541d7854a9deb0e8c1db4e25869e3892779c47507653bc62608eec996f188465b4eef804e3bac6544eed89ca19ec3814eeb9ade19ba774c1e700e13b9e19286329c0712447014ee58bb610e2771c4eb0bb614aa770c38d08751bde019874c866f1bdc19b4edf891a031276ec12100e13b6e0898cfe9db33b5c69a8eba9daf007c760c10d00bd03161d580c481cf33543ab84f10e0e018c03080e7000a078a33bc15b0ced2f861018080815b0dac05681c517c22c447608b009d9734fc2854ec1873e0d3c0438e0119f61b1408981ef162a2b947608b1897c331740e28be1183a174c5f8802103723a0c6288e3f83de3b12655ccab0e252f862528be1184b00840dc8e3e97c312947658be1096e309476ac4f11da719bc768c7151a62142a765c0871d953b3e094846c9d970e7c1a78e0103b21b14765811317ea2eac760c4f11d76101c7604ecb99f607640f78bf89d8b021c67d4ec18db61c4a75dc48307693a0e27884ab0a16382435bc6b70eb1389665484ed1d9132fe0108e690e861a2e345871c9897188423540ad86be312c1b581c51c4a2d9c5bb8ad116fe12dc5ab8021197d0056358801502de023c0564e2586be07147128b11163212dc5798bbf80462efa728c7570e2a1d0a712c35f094a38941af8027003e1d1c3a180fd01fe1c5c3428e69007a03340558097178612dc5d54e2598a212dc5f8815b037232f2701c5fb087135be38087168a5313ec2aa8215075e1d7c7288528997f009c1cf83b70e261c5c37e8685195239a45c08e2516ad312e0e2835f094a312c53f8b7698b7393c6ef4c578e360eda625ca7f162213c400f8c1f8a1632fc0304bf3803e2efe3a18b139a6a018253fc74314f71c546988cc48e47101c38340db81b635ba21fc48d087d087e042806c8393005c02d41c598960d3c0e48bf31626087c07e8a7b14fe00b4042806d00d60e0c1cc839b1b4e376c7618c5718b6080c0818723177e071404b8c1f003a00e40ac84f11c06077a739c18701652fce0e4839517e5395e27d854c97e7312c0e4821f01fa31747068bf3177d36462d08ec497e712940e4821f01fa3aec1ac846f14f629fc0818c571b222fcc729c0211c7f39a434186b11c13056c0b64d919bf212c40c38d4f016629e61f78dea8f8f06e453c421f839229ec53f821f0f8e2c4c016808500da01ac1c1839b1b4e376c76181c51b22015465381f89b231f1c7394ca78396070c6538229812a0a520e2c1c5045202ec34d4d6982da3396005803e94fb388c07747c78392087c7008087183e312c0138a7d0f8e316a53eca7d0392087c70080870a0e307c01c8c4b069e3174252834c98bb0e541af4a7d8392087c700839507fe29f45df809719fe03e403d8e3e98b30b8c2ea838e94fb07241ca8a7b14fe101c2058c5718b20eb46c842979cae115a10fc1c9072a00c46258b13052e087a53cc021095639a4384ccc702d90a5e0e48027052e316c0f787c7183d0a5e0e48395052e31641d2834f02262efc097812118ae11e42038a7914fa13c436d87090e0e1ccc380873f085e10c422b85dd0bca0f541ac83cf06d61c7c1b484bf0ec9087e625821f18b6072467d8087183e2c4c01387c783920e5473e835f06d612dc5f987b5837a00840ad803f198e339210fc1c919f6087c5894795894a32ba10fc1c90242315c0438c1f004e0e5414b8c59074a0d3c0898bbf025e11e420384f109fa1b6c38886810d4a1a8c0a980eb06b2087c0018d6889fb13c438886a30d8613f214bc29703921dde1ca80308e0b0e9c72946b9827201f227ecec101d50a5e0e48395075a29ec53f835f052e316c25984c3071e3a0c27e44c38832105c75a4297962607241ca83591d760d7c252836b075a048462b8113177e101c76584c3052e1c140e48cfb072a3aec1af83ad14f629fc62e803500661ed43e3813b052a037c15480ae8987141c625834f0392048462b8113177e101c0438c1f00720d362788e090a150a5e0e48b13072a0d7c1ac836b1d7633ec765850718960eb40e4812118ae044c5df840714f629e453e8a7f18ba00cc01a87730d7204ec14a834d052e037c0578187055a0aa41538d050fa21f043ca87cd0f861f4c2c586410b6a0c2c06784c30dbe1dda62ec01d00fe05f424e819f02c51c1609486b98102080c2838c4b004e0d3c0e484f10d721c143888ca9007231743bc8c1e8d731a2c36186b919e13b2e0e483951d760d7c252812118ae044c5df8407011e) (ReplayFast.packedGroup 6 0x404e18c8344a0230cd4113500f9da23d62301c43d0876180c6a7500d887a17e46a74e97882a3a5a74fc4151d3d402e0168d52849308440408319049140267d981268d7300cc35c5007880e041c2184833826a20cc659447b965211ec5914de3806a378a802c211010114561cb85270a2a14b2801c3a3073e2c9a800c39f07422c8a7ffc46108ca0fe27fec03302720f7c04a80d70195330e0ad8cc29ff70e5c292838d08713fe61d183b29fef15641d6821509f6370a7fac3a11337102c36d419184de3cdc0c880cd0356010a117c19113360904117807e9fe72cb45988ea9880213d47544fc78d221a1434686fd074a3f1c6c34ff187460e7c63f4fef881604bc0764fed84ae09641824feb84ba096407c4ca388fa328a7f4c097022a3f927f3c0971fcb09bc0584fe3826a36727acc47d1eb13f861d18f8c9fbf1c547ad4fdd80c23c2623e83a11e113a5e6ce81171d2d3f6e1bb84309f033c2402f4f5f8b4209d2751c0251d451a6e1238249055e075206ac0d50d353cee23983ba8cef34d47c645c782123e0219bc0230ced0a7e14f83368607171c1814ef7820e3d7a777c3a91e753ade1b98eee9c1b383462e49978742265a60fc3ad1d6d0df6009837c856f0adc60f4c5f842a3bda2d2c39b18bd093e14e824e86230c442d24e0b810a382a3c4c3110f1139c620b8e708ef30ebc3bc4edd87323b727cbc3991f2d167e179859e9fb313d40f1425384a2094c0f14d239a461162783c0df1e0d38860d58d0e84ab09541288e209a3b34742a3416f837205ba7ebc39503b1367608b8d9c9fab104c75a4fd1873e0dbc7a34fcb881e0a82632c415023a110262fc1f700dd2c7658e8c5e98ab3f4c7c64b1d963a0db462a4b839fa63d6a58ecfd117062c746328fcb1fa71c545fec7571f312c765fe8dbf16393f467e88bfd06ea2c727e8cfd117fa2c740168d209fa32ff40428b1c8d7b1acc35e4fcf9c1e1c527e6c0a300393bce1d08ef29f973c7462a4fc9880210c27e3c4d31e8d3f162e48608863b0e640908097082a0c7476d4c6b810e3de25fec1c506e631ac5fe4fbd822637a26aec0cd18db044c6ae4c6b838a0e7c62a4bfd98d631945fe8c6d038a3ef41ca848306be3f0e2528f4898d731ac38a8bfd18da13c46988bfd18da3f062858ec7894a3742635c1c51f7a0e541da847d090631ac7638c6498df00846374fbf801605b27decc55038a2fcc5c14fbb869e10041d286da9f6f152c2a483250a0611843174e8386e23892637c1b91d052ff662a8c6f1d5a12dc5fe4ead87260d7a5fece6917f931be62a80271f6e07143428717073e0e4c7568c6f09f63aec6328efd18d63ee623e83ba9f6f0dc462a4fb58726338a7d9c09701f53ec62008ea89f5f0db4654454f86e232a22a4c54f0716152253ec2bd09ea29f27d6c09701e918c61c984ba860718c4689831b06053eae2e085ea9f5315143c5492588960f62152c2a512493e9e394877c9e83056c7d34cbb99763822127c58d049d167e15381e18b3e09d20eec58d1e8103be6778cc103c207741bf800f01dd3e9e0308cbb02e13d7e2038f5f1a4e018a2d2c5c50b49166e18c8346855b0ab42cd82749f4b0be42204fa38bf607f27d0cdbd0a190166190805899e7089c67980629f3f16642dd4f9d810a1b127cdce5100c535ee2438335077235ec1114f99821a018a7cbc1251f11046e08d80709f2b056c6674f938c0616127c8c11300d93e3e6ef8efc9f1b120c1dc4f8b83e201ba7b5c407057a3dac0078be09d2f04cc04b8e969f1307c40384f73804e0dbc7b9866e9f0f0e647634f8582523d3a7c1c0031d213e0615e84f519c13dfe06681569efb101c7b5406980d210c27bdc1eb023e021c0354f79842a3c02499c01f126539a60108e689eef0e9c7a3478f874e1e3c7a34e1d8a6e1d8e3618762898f126426340419c3a01027bacb13076d3dce345803e9ee30dbc337868b1b0d3dbe01383711d5a33c267accf500c50df61bd801106fa3dac15e8f6d8d42336c0f14f6b857a04240774f69821e37127b3c26f03113d9608a8de89ec7070c0ae81889ec3025406a80ae9ebf041c0754ceb99d6018a79dc4f51e753d7625a84af0b093d6e23a8f5987420ee21d8c3b707620eea7abc5e709da35427aac251061e1b7a17bc2f70c193d4e1d183b8870313c415e83810dba1a7c66d80ef001e3c127a8c32d044d3d3e203810301d53d3608784790802362a5f0ccc119de03b40ee812917c13d2e289851b11c13d262788ed1077114561cb838d0a2a11027a3c02706d13d1600f8045821a01127a1c10d1c3f10c470f873a9c07027c1e345679a4e017a1e8c3971c050f2e1e8856707950f6605b83d89e830a742da4f3f872a0d6279ec28f03ad3cee30a85349e73121c1dd4f37968a063a79ac04f01193cce18c87ac9e6304cc1714f2f8d16010a3d6c2b1068d1e9e3d687a709ba1e6a132c69904c93cb611c8348927702bc00d818c9267042c02f4927824602ca492c58b0b6924861cc812500e1247e48f893b124a0b44499491f923e249c16c8920923f0b5416f891e817302f405c801c9e57095c12e80b09e5317fc21e4f278aa63bfa792c0c300393c5e1c683890b5e16b42a84f159e2e3c52791c1bd03662bf22f7c38d070a154c29242e18b260b8413185ef0cfa1e12790c4d711453c7e370877c9e3b)))) (q (q (q (ReplayFast.packedGroup 6 0x12c42638e6b1a9e2d2488f84c1057a25ac496855b1a0e39ba892d0df126518061d6840f091635c420783971a963f2c3008e86a247102c7118fee94773a6469f8a3aa16f120c2f390b70765444688880f88ceb0d0c33a512186d63cfa88fc4a50a9e1bfc6988a0b141a07a40f28b95038a14441c88df90962176c2f08d4f1cde2e6288ec4ed069e1a3488e8fb1075a2cb288ec4ed09820e9c1a786950d1a1d8437e90871f6214dc6548407165a080c0128ae9223704d404151198a9e430476b5117813e39c2772c3911bf2374425284b10a12353c772511586d63aea7fdc4910bf63fea889c5c90b093f5624885590bf60f447fd84111fa9437e34686fd0a9f009c2a74ff99ff21c5438d87130ec21bf473083d3074e0d3c27a87051d5214d41ff840715b2184c56583ad026a11c242ec3ad21be330c15d82bd04062ba409a885c9ddf1d8477751118576437a887d0091bd144361d3834f09ea019434a868d19b61b6c86f83ff080e0aec8838ae8a21704d47d95109a06a2eba883c09720792bae58a8aeb220b0af486f5103880e040c0a2510195d2176c80f4eed9dda3d1a741c027074e3a0a7b7c02103723dba87fc5e1219d01061b880270372010465450fd80c243ee34886851cd134ae01384ed06e212ac6548d2b0a1543e62608e1ca1ef044c70050f59b7e3062768c4f109563b441d950f3880e0df47aa50f1894a3172877c02d1a4143b60118f74811300b40448d2186ea3482875c02300c9439e66086fd21ce3a42282c49b0a0a15b425d50e98e363fe2873c0091951015e1ba80569c3b13d470e8cc2a1cb36fc5ae50e386da0e8c7ba800121c33c746b78ca880af39d402b435b86d612941ad509186da4242765c4a51d95437e0ad8fd8a1bb36f474c504583d6411286dcce91e991ae61d686b8a1b327c44f78294a1af120c5c350d587a22d9246ec96511ba135c4b450c5821a43125efc0ff17bd2b1e5628ac705293abe2d883f881ab035475750d38c0a0e5c63245279ebe07842934f93817604f22fbc5f71f25328e2418ca29a23121464745758aea3442525c10d01fe2baa4cec10d149523ee4ce899909ae23ea074c0e901da003c1bf81e2a1a303fc0858bc2a19f0cc417250cd838e070414a479b8f36134c3d450cb821604346314e6d833e068c14a4cd387ba0f1a2fac39719a611042fa8e6ca1930ddc1bc88c4a18f0e3422050c581fe2f72175c2eb016114b630283970a59083e14a820f0496084e18d854c841f083c10950c3822a33fa109c2130529414e085810d16293756829801900663752852c257214906460f28190a1831bf434650bf83ca3d9a85ec0971b310e0615e8f05001e03a2082c40b020a0e0251dc71b1de928e651c8a3b052942ee2d68548a173006c05850b78e2a42d669890608ce716ac2d686729eaf04447ab46238426188c2a450b3821a05162ef8144a1630ae40978d82815309bc0544e6b822e39aa80fc117203d42be1d18f749c93002c7244fc988f23f22419c41b106542b60918f28a0eb025483a499b874a266a855c1bd1edd159e07f8567057142a60af801ca14f0f841fd4c4b891e312a44fc4dd113d0ae607f8e9084cf099c15c4fdb890604347ed50a5854e0a52851c0e70e2942860168d0ea13f2c4c78e509d801e03aa84dc3a91335426613580b2a12f36f41d950959c1e1bfa849c5e70a21424626084e4a11f179c0848430a11b3f3c1db508b862e086a844c1b91c11082e095820a829f04bc0a7507782023714353869d20ed053e080814ea10f13b41d386da8de3101c70742e78de20b9a842c07f0406077a841c7151a8542062008e0e9f1f17e47c74f6b82123daa49dc0df127541fe2ea82caa0fb185483dc12f0816116283cc10120ef0af47f75075812e04f26a5c0991ce133966a58de482d333940b45073829a089a102c2c90409128e0af84a2a0e3040c748506f87b60312836c5e3131d41ae248900da01a10ea834c2bd020221e2833c039076d10fe207843ea0cb0aec17250639f0e2cea385c3bd0e160f32830c4ed0a190a8620785db054136b62f3810f1b59417e31285d8a0bb001466a8ccea0b70cb46e54e9d82263a726c1cd8302a141663098550a0af10041a65055880e3c4a829c25704b60632828c25d04ae02ba61ec4831879413e0018f4ea09b04940fc4d858c423612825c4dd105d412626b882aa08f09bc0574e5f9cbe1c6a822c11f00d5410e22b8b4ea0830e7c81fc4c1202919e67fe81cb8396070c14a4205840a081c33c503d822a03e281dc4a5198940e626089989b8b04bc6e2503789e2384a34cc69903b940d62038f54a02b13d480a501d839640720c4c01b0311249e13789269b8b04046e246ed875a04d437680faa057101c815503389e2382435b850ea0370cd480d8e14a0631a7435887491d213e9629e81130732105476e8fa5063940be80d8510a05b09bc17f502b820610ba814c4911b81046e1cc811aa04f086409d8cb2a04b0cd423f8152a0473eec3998f4ca043122c1cc840f024a10ea655ccab1f19407e20a8440a03b09ac0c44457825e102c22b501ba032089a6abcf4d0bce355a696cd2d1e9d406669886c89eab04041c040ef865a040415e822301de1b1a371c6e30cf115a67aa85688153025c08a80a8852f100423c8296a02f124421e4fb388363eca80ac2090a6d) (ReplayFast.packedGroup 6 0xa0c13c8a65037e100429e89fb021a1e7c08a834514aa1fc416a8cec837f2994141828704ae28ac09e812f0f6506be1418279035e06fc14c834506960bd4241847d0dfe298217ac28304f20d144fd856905ea1f7a2b4c7a5021a03fc530831314550a660df89fb035e15a452a85eb0df22984241810d0f4a0a6441282fb0fbd0a6612b87f705320964401857304f2164c407872c8b27164c37a46f9835e15a42f58a5504b2095c21187d510061fdc40585c10b2621d437c872c90eb15cc13c880f8c6a190436b8822901720942ff86050ac620823eaca55090e11f453786ff94ca17fc2078d6c8bd7295412c825710021fc44038487090611f45378a610bfe20342e085930bd61e043be86d90f0e0774188880b101e19444044569837e06bc12c8257059e15a440087f1100e0b6424384830fb220345378fa314c115a60d781bf0ad2120c530847d14ca103c1988a6f059e09641e886ff03fa1f5a37fc1bf035e0b3c12b82d103fa1f522b4c25904ae200c16887f6837f06bc2be8573050609e412c8569068a29543628a61090606fc3078f0b02262f045154569835e047c70041af835e06441a9c11f1e550d460fb8d46862710547f542dd881e0f420d7c1af0906298423e8a651b7e3e1c04641bf84b2095c0df82dd130a0b444bf42dd84b2095c16a82df12f106fe12c825712f6260416c898a835f29541418279068a096412b81bf12f6260416b8881035e24da0dfc25b04b2095c12e81bf12f20b7443d892b00ce0a86046802d003906fe12b82d105a6248c43a81af80ce0646805808c8257005404484ed03220e8c18986ff15a6281c50182a1170e435c7c687150e261c5c39a868506e6275c5bb8f65168e415420381030c0633840038353001a0d4421784310256170401f8591037e06bc2b449d781122b4c1b989d694fb0e1c1af49d7874642da150c3a309da35146e8839106d612941db87151a620a8428446ff874613b404485c3081a2c840868d5b1f1a2c4438a87131eca1d5c57386ff00bd10361d18d4506d60edc6de840c932f03fc5e44313832213b400a808906262b4c5c48f590e2a1c4c38b87350d0a265c5c384011e9a17e45bb89d7168e0dcc66e8fe916b1265e7ac87130e1a1c54698847d074613b46e88391094a14242ed901f168e265c097840b01fa116421e861509222e3a189c4ed01120c4c5918f590e2a1d5c698840d16420434692844286270e8c33b801f06263f7463d43139a8a0dac18949d78206265a301c103195517e60068f12832313b4283801501122c7c5c28a91151e007c4eb83ad11fa2ffc2fc8c711dae3d5c34a8691038a34fc3428dfb06ba0dac0c845f99ba20e443018df909623f2c6a585f91f89276e2528e190871275e00a8b8501122c7c00f8a8f152213b463988fd17fe275c0e2860318e23b5c086868d132e3fa45e349d789da042c4eb805f18e21a547658dd093af042c2768f4d0e661cec7d885411a491aa63548042932f330484d80111d210b1604b82c5207917e6207848d087217e4889485d83ca40b233bc6771dad1bfe00390548dbf1d9438f83ce8c93325423c8c9a8b87007c1b990ae89c712940568cae8627007c8574015874e0d3c04480150626021c36290451c5a3f5c70090f701fa170c271839509da0d7c79f84a506d6142c324874f15f233bc575464989060e9c1a790b707662b9482a87128b872cac0e28b2f206a2ba2271c0871c5a022427a86c5166e411458c84e315da101c15e871114fa1b0c0078fd889c7021c716808909ea1b1459b8fbd012e044c59d8e1b00da265c57e838519b64442189c01506260db41b58d4501122b54595810d1cfa2cbc1ae84a508a313b437f43bf8a82018a189c0150626438c1df440d9ba2129474c43bf811213041df8d4115ad0efe6e884a5098202244db89b914762b6c25684b30c02353c56c83d108fa2b7c77790e8862700540448ad506262cac08683bf165e3ed41c98af706be022456a80231656103488681c4881b022456a8b2b0046019434a8cdb0d1a0d3c4ec89dd0a623fcc261885c877f022488e8f98862702244eb89d913b627742118dd10722129477c8af700460c4c5978e83095a12cc30081c51a9e2cb408583d116660cc4032861508fe1a54346873d21ce44043244313804613041d3834f09da142c3a787530eb21bf438790870e6215046548e610a6a14dc27184e500ca00ac01483bf0626170c22882a301fe1b7c2064ef99ba212944ec89dd0c0612dc0e28b2f021613b4285874f0eb21bf42a08ef89a83120c7fc496b8bc60cc432446ff9a82018a00ac015010e1b148228e2d1fae0e5487b835f094a3adc0e286ff181e24b6010896a8dff0e9c1a78d2b181e442460540159d6e0052020c099016100564968fb5002a01040f686ff1fda3dbc88c8c0a9fdb048c3028fed1d051bfe7b78a48808344940e24015925a3ed41c98027069e2d6c010815b06be06e42a78041094a1bfc06680149d070e4c09186051ba2390c664c389088125ae2a78cc9211124b685a892d12d63a0c85ac01f21be0182741ca0d14162e543018b911d0610042038b931eca2d22301c26f024635146e88391016612c41f78602925b0714892892d12d72e546958b5a925b07144969125038a2e545c885e7216a1bfc2a7492d838a44940e28531141a282c6fc8dd10722)) (q (ReplayFast.packedGroup 6 0x63c12c825d1422120c08190d9207a03d41c4838d07fe106c0948a17074214845118f8d0e2a1c4c66a870d199e116450f86130aa61532290c0e7043a0a8417e828304f2096412b8635066a0d2c24983010a4226220c7c2a1008e039c142828304f20a1c101818f0bb6181439784871b261b246a4873519aa1c6c3cb8a111f1a0ddc1bc84311c2603f408189f51fce43623cbc0e704061cbc6c986c90eae0a840c786050ed708740318efb01fa26740f982fc8e5f0a840c786050bfa176c0238a23157e120c0868f990d261d5c674871508620ddc7c6418f850a0a84073821d0506086c101804704f2096412b818f0aa60d2c17f81f30e5e294c6b08a228e5f063c150825904ae039c10e828304f20a1410d855306960c0407e8203008e121c6c986c91a921d5c38d806307760db4502418f8e5e039c1508047031e0874142827903a227d40d987cf00ea354a397c2a104b2095c39780631df603f407f830503e626741898a288e5f0a84073820304b2095c34a87571a921c54111822106520bfc0f987430c1706cc52142a1a016039c397832d008e0874150828304f20d14046860b0a422022397c0470e5e27fa150c047054227fc150872fa01627346c087570e2a19bc53a42a181ce011c10e828304f20d1412d825d065a0a843ec46ed81ce0874142827904b63d9c80581d6831f07cc0c7468f84b2097407a835380e6354a17ec28304f2096412b82fd060a17f41a5404786a6011a2b9c1bd1ee5011e6a9802d0ae629d40238573139a2a242bec4f121e23b4a2b9c04701ce08741418279068a15f42b9832d0dda1a3c30546ed81ce011c10e828304f20d1437680671e551bb62be857304b2095c48f868f8ad2183a305c25904ae14663f8880105b22032023c0e7043a0a0c13c8345008e402c4e68519147e00840d88f7314e9011e0738d53065a011c01680e7065a146410e828504f2073c4df81bd0c15011e0738519043a0a1413c8047039e06cc305c25904ae235468480670f85011e28c821d050a09e412b81d10c16129465780470f86059c3f8460b836623cc46a851f11e114660fa818e86170b6478241bf803e0dcc7ba41af83d63b720c7c25b04ae12dc0c740e7835e06fc18580e706e6182c073c0890afa15cc12c825704ba354c012868f13c626dc37689d3221626ec05780b101ce277c1c88d451ba2103c24581231f963bf41f48519018a1822073c089073e0d3c75d84070e2a1c4c38380e70dfa13ac4f38369097a317a347c68f1aa6009437c825b002a287c12b825d015e0334397803d008600840d589f50ed6063450d84a51da91cbe34287170cdd1be612b825d003e02bc05880cd01fa38ea347cd53004a09645028a97003e442c51680ff0efe19c63488685007a033482845eb8eae420a2c9c557068218842478670861706bc04381af072a3f5c71685810ae6164a0dfc1af05060a1c22281bf027a17ac18580870ef21b1455d801515250c2e2f58283050e111409e847d0742022437c830b136e1bb407f840b025e11f41d08089042a0ebc4e9834f0e5e1e5c2a6861308b21a3c39f4797869e13ac4cd8dfe8e5f15541dc90a313cd0c2e205812f08fa0e84222857d05061cb4508830b140a0d3c00a8a1f042a0ebc397862f0f2e15541dd8fcf14351e5e1a7854d0a9213ec25e8a1b212a3f42397c2590922230c15e89ff116e07b40f28a1b18de27d2396c0ff1e121dfa37cc089137627bc516836f076a3cac38a80fd0e5d17ae1418287088a04f41d0808908021cb43cb83a105060a1c222813d08021cb404486f9136e2ff438a85eb1f711be61a7840107420dbc7798ed90e2a1c4c38386fd09e21be23cbc47d04ae274c5028a2d021a1dfc34686931982368c858472d810e1de471690450e5a28b454d90f314e91cb6142828304f20a1c1a78015158a2a347aa8a388ddb02244f5801513a5164e25d835e837f06bc2c981bf0dda3bcc38a875707420224396879713ce3e6471f89b68f2f1d5c20080891c1e001c37f8061136d1cb60d78593037e1bb477987130dfa1c5420083a11db21cb437f8a05069e383a396c6f90dff021c87b46f9940a286c00a8fd1143e12f437ac215075e13ec2aa854a8ddb0dac305836f04ae097473e853d01622a6c50280fd022a1dfc53a90db0d25182e04485eb86da274a2c9c2591d3d0c2e0448373136d06fe0d781bf06162844043811300da0e147f5430b8112277c14fc47d0742007c69b41bf81120dcc4ef41af94ae06bc1b781be835f295c0d781bfa01627120d7c259035e298474f8a2b0ad227ec07f8746835f06bc53283a1037e095c7798ed90e2a27ec39a869d06a629540878fc905b23fbc29e8a2a835f06fc0d78473053e298480589c514ae0e7c1b78ed91d7627ec38a871d0e6a1ab41a98fbd14aa28ac087840708620b7c7bf905085eb106c376429f891606ba14cc88505b221e20dfc2f5053229bc1418279069606bc12c82570b261fbc3f887f306160cc41f783ed14aa1e5c3fa87fb037e050414f84930f663ffc3ff4593a0160a0c13c8299069606bc046859309160d4c5308a6f0afa15cc12b8a550c160cc42f1897c8b270234249856982423caa17ad00b06e627120dfc48b037e047608e83128533402c14c808d035e3cfc1f79050808f011c6a94299835e12442478a6104ae09643f781af08e6) (ReplayFast.packedGroup 6 0x2a145418085005a0ebc3af8ec300ad200e1cd80309003071458b880110ea319c4018b7d010e308c4058c4f004e0e7c43c8c611d761c5c342887b17ee221601081b1007d21ee1cd8ce290f3313c4018b7d10ea319c58b8a85150638e45fb8c5d1ede12cc2568c691a9e396a405c80b162d21d658b81c506e60714400880316fa021c611850720ce200c5be886f872a203e38a8d3120760d7a401cb1710060712403c05d0119200658b8801072a2df40e2801f00c21d5c38a83730761200658b81c510022df4401c373003e201c0e248019002308c71688028def3de43af86f69007200c633480b86e60712401cb17038a0dcc0e2880118462c5c4018bf703b22df400f8807a13e313a401cc6f162d20060e28b1710022df400f8573189d200658b81bd1002009400b8cfb038a2c5c1b98c4f10061c5c342804304b603345fb835f030e02ba401c66f038920060e28b17189e19bc0e2802706e61c6c3898d490dfa088465482031e0231a23ffc57f09751e3e26082090f1d1fee2a38d1d0da11fde19a8b1c8a6f130427683a70a6d1fd64b2893f09aa25a23f9c415022e10ea162c41f058917d66a785f48fe3021475f42eb85d631923f6c0871c011f5662e846f0a4611021e8cffb096612b46a783d08fa7126c25d47b3875615442a586210ac51e7e0fb89208f2f047c036476b89ea0af418987108e5f13b436746f9891a103c06283db1f1e10e2376c13508d91b7e2418f8d0e2a1cd46988dac892f3e6434a86931a7e33a4708837f216510be1cf8407069e1c1c38986fd1fa2125c1b78f030e6a120c0818431085e16fc1de86c38b221b7a351c4c31ca919a60a982d51f9118ee42b80670fa5182e08c8f888943068425084ca8bfb366c28742eb8246025c1758e9e8b03199c36b40bd9156229c31d8896817702ec05e807c8a430e4477e451780fe0c8403e445f88be116c1c74353875637b2189c6a30d862312180ceeb1fa10bfe01188fd06f23dd217ecef50e2a41747ba42e1800a333a16ec3ab1b850a860d88cf8850f13ec1cb8efc84f3074402a425d8d02096e1b98cdc8323080c6b0418f999e0824078cd950441011e6a980f1031e402c4f38047004a2a6c1b786f8831f402c023825704ba063c38a875700c603f4058418f808e063c1dd8f1d076e0ec423983a113a62a5c6a18d771526176c6fa418f8e860dcc4e940e789e223f2023d00b008e039c50f89b71d6e2812073c04701e2286c073821d050a0a0c13c828704b209741d784f1031e10fc094835300fe2814016839f136e0d3c3378ed30e2a12946988e0f07fe374450886cf0c0627fc81e90d8831f011c0788a1b01ce080c0c78047201626dc3378a04831f13c412d82570e2a1c6c6988cd51a92142c81b8221094a27d40d5818c823b1dc42da40f18542039c10e828304f2096412b818f069606441808123031e04743ab871501e219a42c0419185ba04743ab87150d2633a407881910542039c2ed86050b023f6c29042dd81ce08741418279069604743ab87150d2a336c6a480f10542096412b8d9315920e8c661858114a618140f982fe831f04743ab87150d2a352415080e704b2095c2fe8743031e088c110832905fe07cc305418f831e04743ab87150e8603c407385211f1a0e8c54f418f823a1d5c38a8743054217f4078825904ae063c17f8329153e047434a8d491b96039a0c7c11d0eae1c540c78f590d2a336c07882a101ce07cc28b82e11586293c16e8cc285c30eb42078e5485bb0824561411d83220a84073821d00c63bec16e80fd01fe047417e81f31451063e078818f008e039c3ab871506260b842908f8d0cd30e8c1cf8a9e8a43082455d42e181ce0a840c785fd0d2a03c466d87570e2a3d6417083971bb90c4e10e831285c32b0c1048cc3123a07cc52740f18322063c150804701ce087412c825709f60b842fe8553075e10fc2908129023a04d416e86930eae368c38a8f591572120c086815306520c040788e5485c319a4073821d050609e4170466983220b743ab87150b020e7c3498da3031e011c073821d15462a4c2438335021a378421f458187723e342438abe8a430a0c14383af087e1534310813c887f0ebc21f8cb285bb0644150876b01cd064602380e705ba288c0c88a1f074608246bd4191808e039c0c7828304f2087416e834b14460cd4290848703220ebc27d8581050a201c040849308c2132c2a8452181ce0874141827905ba0b861a582a104b2095c302812306010b7617082a1031e0b742908669024621ba334c0470542148408e89ef05ba0b841418287031e039c1048a1f09f60ebc2a68621142e04f409781231079148616e8047031e039c10e8a1109060c4c1048a1f09f60ebc2a686130c42285c1d084011eb61c4c3868d0b08b110fe6d48080862706443f642dd8542011c0738553143e0e8c10482dd14223e3438a8cd5198627d40f986ec85bb0a8402380e70aa6287c104818f023a0c4c23e82dd142d0c4e1cb8313081e123448d85171d350c4e4f78283050e285c09e812f092222fa170c28304f20a1c1508047031e141c073821d04b2095c07e852108460e5c3028313060227bc1a5843f142e04f423e812f05c2154c3358a1f041222fa170c6351182232446782e10cd20a744664521850609e414382a1008e0a14073821d01fa0bf40f989f502b6))) (q (q (ReplayFast.packedGroup 6 0x4340858a80907320e441d889108aa226a41dc44f0896225241cc83b1072112441f47a5806a3f322b6c56d05c51e8e40c87a5084e1e8a40cc7af103210a4412461b90c621ac21388608c230574308419b9b923d7a0cbc19b032d17162e287870412186a318c63106b1201e4038c21072236fc05688071a8a3082403c80703892596281838e900f201c1ca803112aa201e5b3810d100e2c043bf85eb86e617aa403d0ef100e30840e28483183a0e7c4b2836d076925964b28807184202147e98b6692cb25540464807900e2d9c79f880716ce0e640568807010a2d9a4b1c40f073204846e887d50876379424685c91b1d201e6df8806889b3b5c086844c8027335470782090026077a037c08500dd065e0cb801c92b30ebc66c4955872a02b41ac493f99de1d3c65c4173870e3b820b4c0210d921b2c358868502d105ae0b9800502d524ae4958be7037a2be2495c1b303722c1a48ec2bd20f2056c5e58f04919f15b46814163893a058a2fec7351a6217f23c7c0212111078e278815b0a1e36340f1473b9a02092a35bc6b7121a133c48846b789ba135c4d6449b823e0d42219c28904f6073a14fc4f50f1d082e189875883ef382435b8cc4836b130c743412d825a0dac79f8432825b04b461d419586261cea09bc41b1db63a7409b860b18b104b6219829f18860e5409681951882048420787d4832b06d40ca8b0e836b10cc04288ce832b06d438b86850e2a1a740968433032a07d45f781f7163a0a7c6218cdd00123df47de8bba836b3aec1cf8c30832b10cc2378483077610cc467811317760214587829f18860eb4203812d072a29bc53987150e2e1a1462e8fb509862fbc299838f19ba3124275800d07461c1a096cc4708660e5414f8c4314de29cc1d6812d18823b740908dd1081e264c220849b0b921674304858505f20102096c433119e0214587829f18863ef45dd839514e229b408184070906350c38a87351a621a743588cd50862179c62e8b1d094a047c7c48bef00423a643a48e091e9e056c0ef81b5032a04b410548cf88660e5414f8c430d8a3e44700879718822eec07e8b1d080e120c4678c470bce10c439c87331a7e33048308c4907563daa467c433053e310c5378a7319f60eb462e876b8986146c72a476988363ecc86187688a6713ec1d58e54886710cc5ba8533188e0e4c0188b7508661dac6204533988214cc3b5cb0f1dae1d5c38a8c3b0cd3120c6cf45338a662fbc61d8c3106da0bfa299c5330a0e0a7c6218a6f14e6352c0188d3d1876158c6cb8383070e12c448e86250bf315342a381a5099514ce620810d06d630c461d839f1b6a3aea219c29f1886103c1c88533024610ca299cb750a66311c14f8c431ba2129458e810b00c61a5469f8e9918921484275850a8a670a7c6218c3b1a8a0dac1438fb518922fbc1d190ec853f30c461d88cf18920a7c6208d4506ea3adc587429f987624fc4678c4908ea14cc14f8c471ea61c4c37e85f91f5d0a7e49f88cf18920a7c5ba83a5069e399c5f78ea909ea056c3898e071256080c7058b0e8a6711d43b5829f16ea0e541d285330e2637bc1da4533869e0e944678c4908ea03f414f8b75023e2c740898bbb0cd204bc49f86fd0e1a021422c8b0f0a660dbc7bb4669825e426c89186a50e6619a23b5c29f16ea0e5449f88cf18920e941a790f71c021e5c5dd80fd0ed62c7249fc29f127e2dd2467c29f16ea233c49fc401081631047d28bba926f0e2472148cf919e1c5414f8b75074a29bc5398c3b12562c3c71b80850a5e00b43628059222a3102495c36f1f71233e495836b06ea2c3c0138c3b053e2dd41d2834f1f721c5c342825b119d24ae14f8f3f16e90a7e61d892b161e0dbc14f492b81ba00b42228dbf06ea34f42498d0f1f3e0ff248ecc491862131c48e49238c1a2092490d0dd1ea524761b690389237377c29048f1843232ca467cbef10f6383c62348c984ae0aa414a48b787120e2c2ec48b5916a255445b845512c522d646488b5089222f2464c44b089e2562462c395043d230e01081b119a108360e0820c917f0d3c4cd4705822638322c0c34f0e090ace159858090f3011c557474b87261d2a43ac3a71c491d2600187488e8f13d4764854e885f10bc0e245cf8b9e0e3a217c42f0e8e1ddc5bf442f98a22c641b7874716fe0e541cf88751d761c5438b869d0d0a0d6405681bd0ae6010c001842f06b635748388bc2885f31441b7839f1d761c543a38b7f15162a1c7de842f178521d63a38b7f18a2318c43a847d1f0e0d6a3a3cc5110f222fc3a348c1883604d41a948bf86ea36fc02e80dd1a7a22fc09380ab0166005c2d0805b1d4e398a45fcd3d01ba0dd41cf8097015e168445f8bf9055a09d401183fb0552017c1e98d0f0d1a009437e836d06cd22fe06e8097015e34f40168dc89157352c6cb47478e8e2c6243cc0fd10f2434486580ab1a8a105453c4879812e434243ac391038a0dbc01380371a8a374405681bd07761c5c7b8868516fe096c0218edd02422fe40668e7290170eac6b248019a7e1c5468b435b90020d6c6df8c6086b707141ad87570e2a3e341cf8c4e86b70d6c7cc8b7c86b7313c40080891846202c1ad8c67010a082467e8bf7038a0e8c87c435b872a0714405835b0e1e200462781c5101602248208c2286b71d3c3898e9906b63bd2405cc691002) (ReplayFast.packedGroup 6 0x8ec06e808d0f55012626880a7014603d402982ab009205dc025819b0999012e22a80f5014613440538053009205dc18c843700ee083c025827480ef0aac07a80a3014e014c024807702ee36441aa885e82ef0dac28e877304c1012615581d1056a01240bb801c80ef134405380f500a601dc28e84cd84ea3cd43d3404b8096023428a420f841e20b4450420f841e213c2678850841f135c26e889c80ef014c03b82ab1ebe0d641078fb50ab9083e1558f5f09a2028c22a8319086e014c6e4804b075e02340404077814e03d415580770b3e3d7a03bcf1500ee1b4c02983ef0cda0d2203bc0a701ea10dc36980530ada197c107807707060e1c2a684cc80ef10dc22a80f509aa029c15581e100a615142b6859f0cbe3c5410783190da6172c1f484cb069211ac2bf8579093e17ec210856f071e01dc28a465f81ba0ad22e5c0f50146134405382ab03c2014c2b6859f041e132c6eb90a88b3f06143b9820e8adb014c6e345458cc60d22295c7870621134615580a709a109863cd82608a3b147426f8e588a3b2284270884e89ab029c26a427584ea221a26ac56d08aa0c647d640f588aa0c642b680fd1f5a1352035c06b01e9135615580530da610dc2a283490cd6198c26a80fd1f5208d42ba854d0a3a38cc6c883970a5515d61c18cc88a8b03f422a8319086e1b4c029856d06923eb426a8fa9087a05cc6f385fb0cc2153428ec1fd0a3a04042a2876d02162d0a2a2c10b16a11476403876d178a03fc5c044d989b2043c21744d9885e04045ee44d581fa0aac268cc5d1b2211ba24cc0fd102a2062244c8ff085a2422227c383070a11b209fc13f089e1eec22487b6889f112c227881e88ab0aac0298344886f014c155831706890f6618c813c83470c5c0d190a4855b18fc454418b82ba062a11dc6671a3108d61c390c6846710dc0e2417f88aa0f6209fc827103611543dc40538ada0aac12b8053027e16ac68c83f307e2029c19e874d0cce197c21e80a3219a05fc70d82331f5203e607c83891bc508ce44588530c221364451417f80a604fc2d582571a321d3419e861104624334408413f82fe090c11c823500a615b412b80a3014e04fc119820f08de1f8c7d44233894212240c5413f9a8a095c2b68053046a05fc11980a704e63a7c09f85af07de10f41c8843b0b9618443a68608827f090c116820f07de10f46f585cb081e182419e813d0476233409f89a4847708ec26b88cb027e268a11dc907027e22ba119cfb500a508b626888fb09aa1384488420f914e3c84429417f8b3e08b4053878b0fea05fc28e820f04663ccc0298e1b0ada08ec11a84990da60ab228ec43d0a3a104c1aa843a855b3eb42a28fad07d23ea415684d70f5115161f48fa908d620e41ad449985121eb2119c4990f5a0a24265417f80a608b40bf859f046a2244029822d0b3e1fd43c5866106aa19642ac8557067a08ec11982350ada0fa415580dd014e10f470d80a3043a095c05685750a8a1f8e41d8e8d01f115d670d8575087a095c3f1886501f2066c41f8e8c90cb095c09e8d4b0336365c41fc035107e2b1c00a8a9c8fc710f47d687e3055915d62ba8811806a06a23fac59f047608d43fa88108f371e6c26a84e110a11fd6116805309321fd44328053045a05fc2cf823511221eb2432c2890add1fd60d384ca8f37212426b88888f17167c33587ad1e660c6c1f783e706b235141c183851a291dd61e385d90b0908b62cf822d04761f82369c5ad063642922cfc23300a608d4123822d030e20a22b7c0a32152132a28ac775099908ce10782350466145482487ce8a2b0c5c2d781a52149134647d89b309b22452107c20f0fcd122624c861109950986446885509b22292107c23500a60aac12b818704761adc2d786110996133428083af041d08d6029823d030a08fc414822d891208d42b6822d00a608f411f84a509a101ae130806b1331134605380a303820d7c1ae8383070a0fbc07c8249010223246b9813c8913129402982ab04ae12241af8383070e13442d784a1031608ec308820f0999134625280a70d6e08ec2528053091231746e8856d06be0e1472680f909a1122625282390486122435b84a11f99136e18c808289a33ea43cd42ad908211ac45a86d284eb212426e888c83ab075447b4053855609d42b5856d112a014c85241d583aa134426f84db122507560ea84d509b2243a0eac90b09c226ba07ac995135a13544d8406b89b626ca029c2ab04ea15bc1568f5f00d608fc11a81d500a6250426587f504c2136c4b6406b814e028c18c80f5055609d42b7859f055a3d7c26586b7048608ec03588dd1136219446b842f0a2a1e2a432c869099e219246bc4ab16ae2eac07f879c912b0aac05380a30b3e0ab47af856d0512065c30886b7048608ec03588dd0d6e08ec44a889b9136133c26e88de913725d443482db1261225611d87ad0cd6156421e842f09562fd45ab810d0c3520b645284d310a918460d0882c8adb0aac18a86110ada09d235bc6b7195a26c2416c1a71f99184618a82ab05c615d401a8610902b10b421588148fc71f8c26b87e69023225440884d909ae250a408c81109c220b244ac7d10f9a135446b461185560c543088fcc912308ec2ab84c70315218e247866c907f04ac41f8abc90c328740958a20907f179c435483b907628540878a009077)) (q (ReplayFast.packedGroup 6 0x1f6c3ce87e90fae1f9c0b0858b00961e0437983ca82c31fa414887e681f301dc13a40f5890e2572072c897055a229a05bc5130fa501de02482ef0556013c0728077030a02dc11e87e481c72af400a8a94816f08fc68f407781ca01ec02482ef05e20ba417982ab00ee1e7405b824310cd02de05b88591082216c435886906960c6c4368637025a17143b780f8816f0c5c118834a80ef01ec02482ef05e601dc471897509c20fbc4a2407780f6012417780f5016e25bc03b83e712ad01de03d804905de0aac07282e9126217040b082cf00ee0c64071834a80ef25dc45d80770dca111c0bf41619a5e038e12187e6816f03d402482ef05d20aac05b892f11a6038c49a8d2f04861f5a071c04905e60b3c31b85bd032d02de07a8591085a012417782e9059e0aac2e080b711c20584472863702d223e43be86e10f0e038a0b0cd2f04861ef205bc5c104a2168c2c8842d00920bbc16782a302c20c3c03b86e50dce1e14025863709c2067c36983e7032609dc05b83ef1279067e02482ef07de251a0b0c0e500920bbc17982cf055605840cf81a282c3039402482ef05560c6c0b0834b1172090c3d841a392e622f418c834b04861faa0cfc5c10c6e065e0cf88f881eb01ec02482ef05d20bcc16788d9129e24a415185c1039e254c31b81a301ea065c37241cf80920ba4177892904a201ec4a785a301ca0b3c36983e702c2064c4a488b3061e01dc05b86e28347012417482ef125201ec4a7858705e6012c0cfc781032f1b6407c416991a6075445641618636118431782c507b103d6081878881cb03d4072866b00920bbc179894d085a25c207cc2a307de16d42c5858709c2264207ac66b00920bbc178886681c71e2418880e3088a0f62072c04905de0bc42378491009209bc05183410556039406e81ce81cb0124137834105de0374046892b0f7901ee1f88049009e16ac03d849d1f9a00d40b4407b855601ec1e4804905e6067c17882ef07d60374051804f07e616842d582e904ae03e407290a50632020423781a281cb01ec05182ab006a109c072407b809e0fcc1f5804906c203d4177819f04ae16842d582b305d20d0419c8f9f214a091c01a83d7010e3f3403d8161086e0f646a585850832119c312810d02062d4400a8b4681eb0d8412b804905e6013c2d085ab01460fac178843d05d20aac07a8319214a083c01a807b1f9a058421b83d91a96161420c846707921894043813f002a2f7c5cf413f932e2e1a07ac19f06c2012417982ef009e168415980a307d60374178843d07e60ba41558fad06b20e0c1c2846901ea10ac6a381a3027e1b4c1e48197048d10ae02482f105de013c1f9826f05e610f41f5836105d23eb40cf835907060e14234838701ea16841598d670a9622d432a830281eb11bc07a4429863618ba0cfc5ab01460aac0cf41a387ae02320cfc3170346067a213c0dd00920bbc17883cc87af16ac19c8231214a00d4041838306b10d8612b804905e60ba4178804f0b420fcc1378360879b11bc046420f806a16ac10783d9075a03921b0c3eb056616ac167833b1116223c44b88a910fa224c2c882510b8216a41de83cd0e3e1c9439487650f06249424a85ed107a10dc28383d91ace1114451836107ad0f2618d865506950cee4478897084e22a2029c3ad00a50a4631f87de839f065c0e7404f809e0d72107cfad220e35641c4820e84c326ac21489a0847b013411e81d283ab170403b8f1f009505a6852833b1a3103e61c4838b0ee9013e1f9804905e20bcc1f7816902ee013c0b483e907de012415580a305de0bc419c82e905e60b3c12b8261052203e4215813d075a08ea0b4c049009e0ce411e824302d2429430886b682d316bc35b406b85de0bc417982b4809f0fbc02482ef05e20bcc15a804907920aac027827104de07541f483ef06d601ac17782f105d20bcc0b482890696115432c81d31256238222ac2910146095c79a8071070a0e1c01a877502c23f320b4c2ef0652097c3698455063211ac45a8b3502d2305222ac32904be42944f08a4d02d306c40b482268793012416782f305d20bbc1f783e905e205dc1e482618da61f743f487d70fbe115413087eb0efa112429543c980920bcc17883ef02ee0fa417782e9059e0aac144834b0c6a1f843ee87e90fb609841de858f0f021bcc1e4442b8fba1fa43eb87e70f3a1f6c3ef87b10b8218fc47c8fa71249075602482f307de01ac75682ef05e20aac2448499085600dc05182b514c630fc2558c5d03aa023449587ca89330fbc15a8be6891309bc024442b88560dac62e8d3d159e0bfc585442b9a7a2c1215ac61b08560ad44b0442b885a10ac4a54433891210cc21584271095122648189090852215a22ac63f0c7225da21bd107058a3902219c48910990ad6214895084c31fa43eb87e70b0e3eaa035c0dd00d507560cb90a506720742035c04904ea3ab4155825707de09bc1f8849100d60984024827505560fbc1f8825704de12440358339056a18440ea42b5a14a16bc0ea406b856a0ce411f8cb500d50ad6219834a84eb012417882f3087909862b18f1484770a446f1420f806a03920cdcacf03722d520bbc4990f450396144829101c903d65cd80ff17b503960cf807e80a700d403e40498556014c0248289068901de18780e480970b6c7d5404980a603d426880a70092) (ReplayFast.packedGroup 6 0x1c1a3b2c015194914a61cd81ef010e14a23adc32d0fed0b9e08782e71f911a2e1eb868b06dd1c3e0238ffd0e1d1d1e087810315c917a639a8103080e1c8c21885bf0eca1df480885e88e830dd4016803101b6343c22781c31cf119c6338880a8e1f3a8438747298a9a01e4227472589e224fc81b471f9a621c667638cc48e230dd4725470f808e39e421f46f382523c3a376c129087d1b9e77a871504b31d5c66a825887930af41e446e59c52152a35ec6bd1e091b8e1b6863881ab00b465380d4865f12ac0d9832e85c30e5417042799d7e0ebc761802d1c6e1d7c67e8287027a09fc05d82788dc3175c16546d9897a3732369c5e11f4219ba367c5af21750ce625e861306711ade31085448d5739e422d424783ce085404383af048d19c61c683528cdb103c76f46619dba04847398dd087a3154c1e8465f8242374449b858e885b0e4c713842d042a0ebc37a8959085617243b98eb5051e09f4144841d0c2119663458ef28cab04446c5430b8bce143414d909682e3143c1858170865f14440b582df044d0986130832f1af9190653d83b68c730edc38a8d31054503c610481b101e118de04b801c83c30be40f044c9833a1dca0d3c1a1034e0072116c22d09923c522e7c6d10b9e18ba1b7c36f118517b61cf85ed0e8518c682588288c3716641ae4611827a116a0bfc17f1d3117de73a84e08bdb35bc1b445cb84fe1aaa2b2c56503890d4608c83508b8b16ac757428185020a341a245c1984e130461c45bd8b1a0772132c27f1e79077614e826503b9016602c807e8b2b165413141b5869e06d214fc371053d16d61e68c1e841b00d410642438cb6090a2d1c0ff216116866608f6a8b3f00d46ea459b86e23f1a2c7c3910fa9161e230849284270c5c10943478226045408b83470b360c54804457f857a03a22bdc7671b0d15e61f184708adf06ac06680548adb0eb420c896480970e4c025429985320b4416f887e8a8f0e1c1ac4545834a1dcc2a34231862e08c46d9453383e211ba295c41b075a1bb228ec319062e020228ac5231ac5144e3328d1885df0a9c177834489c30dd402d44dd8cd63cb222dc75b0105090e22d8242834b151c0d2854c89af128400e44d5872a02143cb4481865a042c679406b890201ac70a433988ea10041d08215075e0ce422c8129010600941b48d6f1de50ce63a0833889a313ec1cb83af1e3613366a78958892b1254574449f9ba20bc46cb449d88261724220449581fa292c0858ae5137a26ec6e88d4507223a0c576849515c20bc46cb84b10bee12662098440892b0dac17f4489934a269c320898888ab2c4c1dc44479a9e10ea21bc37305fd10b62aa8efe85d70e44175442b898614ca214c11f1f11109e1bf850887e30dcc74a43d7873e0dbc75d43cd823207ac23743c9906e0b1c42d43c78e6a1c1c771843086c307bc6a3434b810e1b1219cc7191de50ca610e877712a90c460ad87c684974334125430f89da23f2181c36d21c10bce0f38ec485e302640918fe485d3145c09e42e192b2104c2088eb51c2d0b2626082b384123872156c4a514fd03c60788f94854713c43674291804643f213bc49f099509d669c806084c312041dd425985c2018202cc05900f9095e2f38e1e84a30eac2a98dc2848f01fc019824704924332121c31b0da108fe2c583bd059103260648f24847b0dcc77a420f800a01920eaccfb209a38020e7c0ab015e09bc09341b589ea0e9c38841a3818e0224063804713b2067c00f8047151e0dc4013867100c1067e0238a0b151e0e540438ec5002a3f5c716806d03d62acc523887901fa07143bc815b025243dc51882bd1e0a1afc34f8dcf0ad22a920cbc34f074e1d1a0c9c01f215505fe3a7870f0a6d05de45f868c82df1d3c6778f9482d3096412b88e705b223aa0aacd49202103e60238a8e81eb011c50540e59d9a1a52071d0190441031e0238a5c817b023403f40a38fa21f3426787ca80f7011c4ec40778ffa0b44402406b9b7a0ee2027c465064a031c0bf862e809712cc0da404980920bc417780dd00960f3402580f900ee012417882f30682090c051807b009e2b04086833a809f028c025824300920ce406e826f01f2013c25282ef05e201ac43380f501c501ae024807700d501ee051804b0462090c024833901ba09bc07c807700f6013c25282f105e602f407a80e5021a038e525801f04be03fc7a08bb0817b16bc2d68549017a043407140a38096090c024834101f201dc03d82ef05e20bcc05185ad08de28545128485067605dc130842d133d028e02482f305e20bbc03b82b5014503d6852804f0b4201241748257086e12743d240a380920d0407c82ef05e2028c2378ba081470124025824301f201dc03d82ef05e20bcc0b480a30c7e25c2051c04900ee03e402580dd04de090c02780f505e60bc4177807b02d2129419480cd04be05dc0518129010e2b5c5ae81550042056c35386b102dd03d617782f1070601c407a8b908147012419c90a5009608c4121834104de01dc02785a105de0bc405183e90326352c0cb862d0af218c20cbc2571bbe18442a5419380920d04214817f8af60f82051c0a30b42095c308817f071a17442a5862c82ff0f1c23483031bbe152a0bbc9a70c6e26a20b4c46f1722121c4af41619046209431b88268097012417782f100ee01ec17482f302ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a42a642078c1a22620edc40108ea01a47ad40c592360f6c06241ad865a2aa20abc743095629ea08ec1db044102461b682070afa02443628087040e011c0d68157012229ac6a28dd1023a08fe6fc86610962353c1f78d6a823b02440ab81ad1ba2129408e8bea840f08fc1034041830e01046cb423f8122087e1568dd0840f06b40ab80910d8a0e640188087161506b60488fa50122081c0d6866f0e2a34c410f41ad843a055c04881210732011c0d68429085e0cb46a28dd11bf2198425883ef087a111c6838a37050241a20d6c20702ae02440de8dd1094a3e1c0d68bb3183611f46cf87150e361c5c34e8d490d0a089c1938043028e3e0a0d6c36f0d0606b43444207873e081c1db87151a62024410fc39f069e13c470783ff19c9081e04881570732081c2148f9d085e0244576879d20c5081e04883991ba21294018815701222bf47c38b3b08fa0eec38a871b035b1ac46a4867b036d055e048812106c2399c0238157035a28f432f41ad8122011c0ab8207197e06b2103cf9d012106b609083611392197a0abc0910242399c3cf80471dba06b40de81571cd20a7c70b858f0cbe1e6c28f83891e3629420abc6890d0a352438b8f511e720eec0ab8b1c835b02440908e67008e0e6410f81ad1382197a0d6c0471dba0e7c1648e170b1e197c3cd851f07123c6c4f6415788e617ec21e40d38b421a02048c36d01a602240698091072a0d7c25282f3010e38b41034091811238fc7bd82f3010e005487b83291c0203f41cf8ebb0e2e1a1438986fd0e2a1a746988735090606b40ab8f031fa239a42d484bf0bd202445d9415795da1f1c59f40d3872a00c4069815710f60e541af84a5047e30fc76a8b06847f0e541af84a502ae21ec214823f14fe10ba11fc39506be1294069815710f610a453f8b37037a3d4436486cb1a921a7466a86850e361c1402183bb09b22f740a1857e82af1ddc0698157072a0d7c252820794fe305c08e8b3682af0e541af84a501a624ac023849b02ae2f9c08e8b0682af12940ab8f5117ea2c540ad802704b600843844157894a1b2c6a486850e621c6c84883bb08fa055c013825b149a30642158c1482af278459c842b16690476013825b0d061ac43c740d3873e04741ca842910f6034c4038ebb0e2a1c4c39a8d31035a055c04290f71772171c2d083af188906b6241842682af0e7c75d87130dfa1c541ca8429100e120c5348a6716163c0c7e884bf01221c145dc40918d3a1cd4087834f080e1c8c8158f7d20f210c427c8591077a024439540d3823a0e54018887b072a0d7c2528a7f072a10a405ac7430e3a1ab4241842f021e0cb40ab8f69016a1c6c6a48f511e3206f40d681bb040e27944f480d2823b04743bb8395073e0d7c252823f1d761c5469887b9198a2faa121cf51085d08fe3a1871b0cf6352438a86b11a6206dc66287430e2e1a1438d8d490e2a1a747918afd1ee6010c1138003019a05047a78c6d176506de0d98f5102d613a4113858d053a098c19a8698823b0e6c018804709360e6c1cf835f1d761c5434e824301fa044c1e28807023a28f45788ba91d6e2fb4215907917d10476403839f1d761c5c34287130dfa1c6c33d87150d3a1cd424184a5008e0d3c73489c3138e2b8c2038723205610c427585bf0b22178c096833b161a39848488db909e606dc11f811c8677201c1cd855306750f161cf8ebb0e3a1ab438d8d490e2a1a742418047069e0f1428d81bd1d6e15cc0018f5117f629045d5842b1d220d6a2f4c255144d146e57989c115c237143918afb09d60eb435143c5873e3aec389870d0e3619ec6a487150e6a120c2528507008e0d3c0d9868b1ea2424427289cf163627444e58ae5097e10ac203902b06b610c42c8845707aa17a2121c39f1d761c5c34287130dfa1c5434e839b06be12b4023849b1e16351c28d851f0486201c0878747004e096c75b8fd1147a2fb425e83af12b2152c2a285d10e9601d475a83c500391d1e023833b161a131c26088a2867727241d78959085615142e88b091d6a41e420e8ae284870e6c1af8d470a3e0e7c75d87170d0a1c6c6a481d309361d1c12181bd0086214c0a3822684870e6c1af8d470a46147c28d849b15e6416c087832d15fe0cec44183af12b2090c2a2474783661a2c42987050e8d1f1e1d785a08f771cd469884268f731c5438b8d310d0a39a46628b0a8f6f10ac1af456f843e03f42b747b18c2625aa114d09904511ade1d586b68edf1dbc38d47a9875a446a3b8c557196d1c867b2910b083604d473f458b840610fa2b7c71d0d5a1c6c6a483af0add015e3af8056884f43c421343cf8b161dc439083ce8ce70a04339476f9a92416a213c5e7084e1dba361c3bd0d8610c23d3c45909d64162074c69d19aa03a23d2c4fb1c6103161cc840f091640847e580c51b1d09e604282788f2b336c677871b0e9e3bd474c836b0f29075604481d48b1f04842c741d5810a07523d1c10111051e7623e90768eb71d6c0968331100d1e6e28d8e168f2f0e643c5c40f1d351e262f3810f0bf91e1e2ef8fa11f191e162528d3c8f07037404b81150155032e8408b5e81370f7c04d80ca8f03080c297477d86fe14322b7c085005a376c6d38203025208842b781508eeb0d3c8404059805a0162367c2150d9d1dbe2f38da48b4f169c2d483648edb005459f476789f2) (ReplayFast.packedGroup 6 0x2b5c1b6839f1d761c6c3b0809106562b742608015202a2b3a195c36d073e3aec38a8d3101220d3c1998adb09e21c8c56588c115be177c68641578446055c044809116da1d0c38d8761142a011c000839f207e2e7c1958473090e2e843108740865702441cf80010e2210145ce415784460cac1b6839f1d761c4c37e871b0ec21c541d680890122055c5b984c11cc2160427a853507a60ffc203861308e204d45a1415786da0e7c75d871501120004048834f06c60e7c0488001100e1b8c0ab436381ba02244fe8f6504de2d0c2038e0f168a2dc40f9840886570e7c1b68ebb0e361d840008091207e0d8c195839f01220004111836307a910267b1901d0e1d0f56044802d0e220dd450e8d0f01b6070c387436389061012111c36d01220e7c1a7836315b22e6c2418ebb0e2a1cd46988223174636b41ad84f10e461e0c5a64223812202245b7836d073e2e6c75d871d0d5a1c6c3b08d490906011c00080dd207e2e941ea835b1ed20cb4094858b04450f5627d83af143207cc054826f1ec6073c7b08b451e6e026480e87731eba0a5475086270aa10d8e1b68fb908fa02441cf871506c60f5456b84058f0a3d221eac39f0ee90d96204876686c71c4c38686fd0e3619ec048836d073e0ccc56d802d06ea0d8c1b383d301ba343c69e83fb035610d21b1c375012211f41b68001073e343c69e81ab094a32c4272809706c6410a199cfb500010cae3888ba6837706ec1998226844b13c41568ff5169506de1cb85530f49055e5b88711159d032e3c2909280d7101c8474029a1022e92000c157012200040358acd00521d0c1b687130dfa0e7c78183d3060212f475b8b630e361cf438a873501962d7c0db8b5d072214846e885011d563f2a0dbc3af16c2120c0db82150ee22d948818b41083604d47b284710f622d5a0dbcacd16aa074c04681bd0f921f3c2478562833711f4386840b025e1e9c7fa406b8122055c000802916c21d0c38a81b702ae000404880cb16be101401487430e2a0e7c1a78b6106ea066c0358b6483372d84460819a81970244000815700522d843a18715019606de38f8b5c8197055c000809100522d843a1844501961c520cdc6f11681032e1cf834f019500a604881570002066c5b1802916ba0e5c4fc89f5034b25642098411088d066e0cd80010122055c0148b5d072e27e44fa836d0a9e1c0438b835f096612b479c8d4f21a9066e048815700022b3401490e480570e4c3db402986da0e7c000809102ae3aec38a840500522d7c1d589f913ea0d3c1c981b70b9a2d02014c405012200040ab836d073e3bcc38986fd00523a045668f47037a12f40cd402982ae0004048802906da3bcc38b86850e261bf438d867b088a108c1cf802b159a3c0c02183d3019a0e4c1af84a509d216cc24983f88057055c000809100522d941b68ef30e3a1ab4389870d0e3635242008475080a13ec1cf8089005a0ebc5aa8335044a080c6598129204a116408186131682154404b84d680530db477987130dfa10140488001073e00a401b8f47097a00ac0de819b8dea066a015c091073e0db477980290e261bf47a384bd006e10142a986f503a602343e74029880a154c27d8157000202445668029000202440ab8acd005a18741d781ab13f227d40d284bd0056152a0d2c0010122055c23a836d1de61c4c386839f08021c5430e83af0dfa1a744fc89f506d20024195812908b23d3c3098b410a8a06942a68d5900f216e4318432b959a0ebc01681ab13f227d4041802b842e17da014c4050aa60db477987130dfa1c6c33d8d490e2a13ec048800102ae27cc4fb839f069e02241d78b5505660ab427b822706560ccc01484bd0dc900a61b4836509ca139c015802907aa1624665440582ae00041b68091073e2d8c2608eb71dea2b3438d8761011240545aa4157997e055a19cd00919fd0ace2028766836f0e4c39184eb1caa130c1af4157800202440db89b9084e055c023836d073e0ce456c83ad056600542418ebb15ba1c6c27d82150aaa3fdc216873d0a9a2b7c0f6861312d62b42159c1b70122000419c8ad902ae0e4c4dc80470f6e0aca19cc1b7084e055c1b684f909b213ec1d782150dea155419c854c89b30db477987150802000404884d889f3109c23a8445036e0244000842302ae2b3c0e981b309f202343e487cf0aa6124a27cc001012206dc1b684271de61c5420084d98b022b721abceb506ad109e00081b701222b5c0ab8397084e256420884131372011c223ceb506bd109e0008091036e2b7400a82b3812206dc0008add09820e7c1598ace86c3129475641b79d02055e000809102ae2b6c044809100022dc43a1871b0cf6352438a86b106da34f425281b680032fcc2138bbf06c22be41c88bbf1382111c10e81a306da0e7c000874286c32efc2238dbf06c1111e21390e3177e111c1b6839f09b226fc4e08af90e860e44000cf751b6e1c54389800101fa1d5c69886fd1ba20d9c25283d309f22bf425984ad0be913e628885db203e3c3457044d986da0e7c1ba87431eea36dc389800101fa1bf42f68367097a0374055803107a60fec05981c90a8e0e0c1fb82b70a26152a223d0f515fd109e1cf8c54878b0c94478436f9f761a347cc436181122be219dc269015d0b263098e56855b110c7ef429d9b7e2b72128c4fb04a101ae788806a84c7)) (q (ReplayFast.packedGroup 6 0xd7c2528169085e043c1b882ab056705941ca835f00e21d440c38849108602cc2de83f310a90aae0008b2f037a0e541af84a502d210bc43c8ab102262f5415782ab192d0abe23c9076855715b445541e9986e10bc1968c91193e158c306834920d905a61ca80010852394c60740d5872a0ebc037852f1d86021426a821701aa07e203ac075011205a40f481ef0453000456a8b5b037239a401086830d62067e1b08e0882d300040cf40758452126c1cd89591f6a13ec1d78001038a200c0e9820d06be05a42a9861d1e36151431081cd0556148c157807502260acc7c840758a46126c1d784fb0a8a07341cd89590ba212b400081c50aca108431d858301321d2c00e80350ee6152c03a87c305aa1f02157c2ef1b660abc05942ab8c4217442a9849b0736351c79388d302261934327864b084223541e082d111a2149c15583f882d3071427d83af06921d6c46a851f0a4600a447a81690736256427d83af1e3631742a2842b0da108a67da800116d62d6c00083931d022b541af802706e21ed20afc15f0b3e42a40c68fcd014a08a2159c68f1d710abe07e8067055e18ea106c20d160a06cc57b42af8f7e0b643e0429d80022e52106c1bd03722f920cfc19f1d8a2e5437a85af085900a614487731a3900060148bf30001066e2488f28820f1d5c0838062800339440cd80290002018c07e80ff20a612547448d44800300041064273820e1252000c19b0052000407f8fe90929094e1e183e0839339b422d419b83360724000424f872239aa0e4c0fd01ba0dd405580911a7a06140e4421f85861762106c063005106a60d48e7483373e6c014409181ba02ca014c0910002066c106821f002a13c428388610052011c3a187150e2634c47428ba51a8a3b9445f83ef1cee2d42112c5f31cdd087e112819b01222dcc106850700520e44211800102ca36fc6a2829d011a0d7c2ae836b0cde205c25281bd0e360f2c3e78d490cf61c9c0c28f5109d219f412787f8841b00040cd80290122087c00a820c843f087c112c0290722066c00080911b7e02347da835f0aba1304263882a843f00a4000819b0122083671c8ba6840b36747988e9e835b0bac735419b800206b410e836d0052011c048839f069e0ebc0448215040a37e41c887430e2a1c4c34e86fd041a37446a28e6b096202b410f83011e0612f41e982231432066c4f842239a9e316c4c9421f95b241e4565420d80520e441d78047000237446a2812305e2249c24e83ef1b2e3c5c21d4117822e405a102c1ad011200041998029008e0244102852109d608342d88a1d140226e433686d3144908366fc8d4b123506b60488333035a0db4014839f069e0ebc1068b7116de3ee438a8d311c1e0ffc111420d835a08340148391075e1d0c38e86ad043e0e7c1b687430e2a34c4014834f04460ffc8464223932613ac7e0421f875e0ccc0148091085e2e8c23e8dc51d2e2d3a106c029075e087c01483910666011c0008091143a048c0efc49d093d06b601481df0666024477e84eb040a06b45b887431bee1c520d6c091066600a420781fd1dfa13ac7f1820d0cda12342d884390bb600a4023800101221d0c38a8d310dd63b945a781ad085d08362b1875b069224e2102c1df0ada00a41998047000202443a187151a62374424f84a5198a28720f9c40f091a17fc45841df872200a20ebc4b5095e13420abc605024607cc1378305060e0c5416640d1872e10544ac40b583e614b2014c157004e024401480b506062e7a05ac0911426283c50a836d008e00041cf834f016a2e6c1998b9d1f720c0438a871b0e2612f425f8d490dfa3c0c0688b7b0daa2db41068e0f09e20d941128453012e403c3698d9909522e846ac870b0aae231a068cfe9044902d61d78091142a011c0008333173a1d0c1808715097a33546a58ffd016a085410680cf1d16365c1c384a30aa2161431482730d56433449d40cf8c4a129a05ac3af142a00dc0468b6d0ebe15cc38780051b32005c842402982ae0db40008091073e0d3c1eb8eb70e2a1c4c37e8f471e06169c05a8fb5174e00a404884bf09060e7c1a783ad07a61a7439a82b30e4209545a840b582ae0e7c1b683d70e261bf47a384bf097a169c78187150002075c7da80b5069e0e7c04880010d3a1cd424182b304aa033c3718e0f08022d347f4835a819f083410a83af008e2e8c50e8b4f0886025c7f48e8d09d636646e685511ab2155c6898338816b00040ab81d71f6a0e7c1b683d70e261bf47a384bf0b4e3c0c38a869d0e6a120c048834f0566095405a8b6f21022dc205ac34f073e0f5c38a82b306da1c4c37e8f47097e169c38b868519aa34c401b81bd0ae6010c00280cf01a202d46628e0f09e2077c25482530806081205ac36d000202445a78fe90169075e1d7839f06da0f5c38986fd1e8e12f42d38f030e2a0ccc0eb82150ee20f4c25f87210d3a1cd42418091073e0d3c159825504462d4a12ac1032056101c12a86c284470e7c0488b4f09e21e1a0ebc3af07ae1c5434e803700020244046875f03ae27f43878d99002e023c04b807d1f0a2d0a0ebc091006e02343af833306da0e7c1eb87130dfa3c0c1e987170d0a120c023800102ca06f402180cd03ae158c625848f0b8a0fe42dc8e7883af204c41087cf07da075c15782a9105e20243fc83350b79055e048822302ae) (ReplayFast.packedGroup 6 0x24e213cc48f20dd098e1d7821904c507561c487fa819f0eac067408b83aa022c13c422588260892142c3ad0e4108ee142823a83af140c0eb42d38aae188a168c3750c350b3601587b284770a3c11d402b9f6a00aa164cb45016618dc093425387ee3d8412980ae8183026406041758222387a060cdc9015d02ee016807d0a2e09fc14980bb018205d470242c387860a6606483e084c30984243847f1a210a1e04687e484c3328c324418988fa30f2052c0a50311077641781dd0ff107be14c887110ee0b5443941d78832417a069c13311e101de28c807705aa0b7c3f740d1864a0c842a6407590a6227c453402b81a201d40698a91151e0b8401540d383ae034403a8c7101a2071403a8bff1d022c7c0dc802b0736256429481d303de2f1c370810901a507be74080d100ea00ac29481d3184e0e6c4ac83af038a2ffc58f81b9083631cc087832d08f20e6c27d82c31f22044c423884d06921374331865b0a8a17ba0f0c5690cbd075e24d802a81a70af40eb40d18056126c03a802b01a6078402381ef04c20344170879d14ed034606980d1008e00ac03a8a2f05c1098601580d3008e01d452d82e083df00ac0698287008e01d454c82e083c307bc76e40d38056126c03a80d318023a040158af506e62fc41cd84fb12b214a45f181d3037a098460485530c3a07842eb82e281d30cb423e8d7e81a700ac24d802b0736256406985cd0dc201d42948e8101d22c845888ae7057a042458181d30366075a074c2c900560e6c4ac80d30b9a1b8403a80470a523a0407481b105a62a543db42c980560e6c069804700ea29dc3db40e985a230a2069c02b0a520ebc740807509f6034c5918b0313aa2c44164804707360b32069c02b0a523a0403a80d301d20b5c5e48c290f3a31ea16bc39b12b203a4370852905a206c416942d1976a042415e81d30372075e42287c100ce234a074c529189a0d6c5de8807036203a2069c075008e00ac294839b075e13ec16881b103ae0cb41698a9518f6034c23e8caf06d635fa169c32d1b61075e015839b075e011c03a84fb14ee075a168c0470736296c166c0d318b90b263ce8ae683c31f3c47088ed00ce214c16b82d305b623a44798917054e0782161c1131a8d00ae01582c300ea2ffa161c02b1d0201d45c28075163e0e4c0d2c1b91be234ea015c075034a3a0457a802b16b203441438bad0e5a300a155c1bd0f9d06967408075034a2b4c4ea802b008e3bec3ab8715050e40041dc83d108f5069603a82ab005628241cb804703490aae1b982ab00560e5c023807512b20a1c20984111532111a155c3a100423dd2083ce450d6900ae7408107005601d457a402b820e00ac03a8c008057041c015807516b100ae083807500560a74601402b820e01d4522802a853b0e8433b42518742348c1da41919d6a3ab2083c107032201d47408b21152a011c1c982510f6e31ea128c3a104530dcc8764191820e3a0411481910457120c77d8d351b3d064603a8b031df61a546a481b3032240445944229808e0a72083c075170e3a04569810704522e2403a8a090057011c015422988ea3a0403a8ad316d206c41d781f51b3e009438d8d491c5202f2083c075170e011c1148b8909063fdc27d83af0aaa08542a6807514120e4c72a842b1c4e118c0f68081046e041a114c40108ea0e8410a855503ea0dcc0128ef31ef232cc155871283233bec3ab87151eb62c8c0c8825083eb096c1b9865882ab0ba403e411d89060552074c12f0742040c3018f8d0e2a1c6c0748d490239075e0698eac836f008c7c04167890e11f4643410780ea2ddc5c78331170e043c27d822b0472041c1d585cd0a9a049c22f8880820f2e3c1988b870bc6124c5c4898b11de0b9c2918167130d031e2f888b6816b041c38a40a3857a234a03ac075043a068c14e4075818e028c03a81f51db9028e051828700e9028e03a80a30002282c50680c709f60e5c0db80b5095e12d426641b7814600045c980c701a22d24205812f14162dac0e28233057a03b466086a5204a06dc5cc40c780ea0344051800103ae031c5b58a5f05c1075e05180011b7e08a40eb8a4714920b820ebc0a31b7e08a43cf8397000236fc051822912b2104c0e282cb03ae06c40908f2b03a60b0c51a82e085870af4080884483af27744ec82e0836f06dc2a981d68147028c6df8074833f349c83c40a38586000402e808d160a297c06384fb072601d477e8c35074a0f4471c812d06e22f940e9820d08fe067c3e287c90d020fb437e89591e8e104420984bd1d6a028a161c05d011a0b0c0b280750002074c10687bd0f9e147c6e842c380ea000471e8e3915ed0aae38683af025201e41648458853b0e4c14e419f800239a45824075833e068c1c98075053b0d7c2aa83af042a13ec78d83930dea10ac06980290ee60a3c13e861080eb00042838075033e3a047da8b0505222f920cfcfb51d02141c03a8001043a38f457b8efb0d2a335c57b8023041a067a0f4c61d075e152c16e808320ea135a0aac10d1f321a543498d491b460cd46e940d582aa1a52069ceb9071d01d600083af00ea035414e8c91072a021c822842f0002022459785d31f22303c5ea80d31cd103560008b95156221e46488c37072a0354597835f037a12940b481e90c6a0aac6128c0e85570004558887901aa2cbc61b81bd072a))) (q (q (ReplayFast.packedGroup 6 0xe840008c7d18aa2e2a004c16300de0244004800119160774248847d038507760ee8f97085e00046458b2508fa367c38e90290d5a087a004c1e902c601bc04883a1044a11f40e1800118fa2c946028f3f1f1a07d41f78715001231b434e9071179908961ca83a1085210bc23e800118fa2c947c6810f06e606f438e82b30d5a044c10fcdc5179907a60b1806f012207761d08001171600040df8b248387074c7918906837711bc7398c5c82c701bc04881bb02c5001e00382ac837711f41d08fc318b9058e048806f02c611f40b4c3a10809059e22a8715000e383a0b1c09100de058c0008b8f000202343c883a108fa3d644108715092242045c3416381220004046806f0742058c5948167003e11520b1c001074211f462a84551042007c2488b2081b712ac6b4409182c61ddc048806f193e058c0dd8c0f165e008463a81691922385c24884a51b8239a45ea8683024242b406d416998ea303c59781b1072a11e41af84a51cd21a1c6d18169038a1c146e28bd483770e5443c8ab1037632441128e170922365c2088d6a83770e5421481c50e0a0abc5ea416380de02440b181bb172a303c0d98785004632f400781590ace2f540168636837731d45978e3d172906060e987bc82c702445ca8c9f030231d40b1839110f22ac42488dd10962403407e8736830302445ca8c9118ea3d14597802d10f20dd4018835d070a0e1c04a41639b7e2cba0a4c11119d61952072c5710ffd036e0e2810120610246072809100de036c3628cfb072a058c16b8f8b038a0aac59584f11aad036e0728091072a01bc0c08f3f1c2e036c6fc84b11f2e0484330856907de10f46b58de70b92353c339860881b7074c10680db038637040dd8835029205340a1885311e622bc092861883770fa448284490896246445783251f2506060728091072a01bc0c0836b06be12940dd8479038610a40e290931aaa3d320e1c1d3041a036c48341bb872a0d7c2528c71165606f40dd8429038a1c14196856517a20acc09780671172238449c831904ca04f20ddcb2b037a074c60589011cd20f2c34186890e4e34c43588d490cfa05ac19781bb0b29036e48083e307de0fb4482883501b624520c0cf3f012103963bb809081bb0a9c7af40c181ca3e62048c06f01220234060839101ba2b540de87cf02c61f9206ec091011a1f9403780c10722058c3e780dd1bb1058e3a8835e81bb024404687e500de030471e8b33092242b40fe40c1811a030456a8b8517220dc423c8817102620841f183ef07da20743cc882f01b70ef41e782a48183023406087e5163e31c40de801f021a11e420087cf1c3e20840e98751030217940b2835d07da0772060ce3d165613c419c409186ea0d641c383851a7a36fc037900b005a024404ac4b90962343c06e80db038632c40c2817901820b0c04a825305920fec24985ab0cba194c2c2821f05290246016900b06ea0d641c383831a7a233c04880291e36151431781e9005a085c73a816300b6007415b82c307f50246016837506b20e0c1878d211a1e037404880ab05520744144819920ea36aa187cd3d005a0dd42528dbf01fa343c0d5830f06da2e5c69d8c1086db13b474c874f0eb20efc1b6430f98162e441878c9286db3eec5c2435b819a392219ccad506de2c7a199c01f1e850c1e1a783a506990c0e0078cbc840307ec4b7409380360b0a037c06f0126000461540ef80022e2417f8c02812701bc0008c8300de024c3bb80ef0402120c0008b2318f60dcc7cb835b00720ba662b86d484030e540008b231b3e1c6c6a486d508520d6a077c0011646032e6378c02812701bc04980011905024e03780010126032c1748b230b863212065c06f05d20ebc0378093011a000459181bd06e633dc75186b4812701bc6df8092817712448564093800231ec5c4808b89063e6462a86950eae0de4400406f8126326c0378c990116080461a835b041203bc7d28bd2811730d45c98c99041233dc6df8b2c80df024c61a8c9b019608040378c35181a06cc04581d303f22382037c35b07222aac6a2836b065a01bc59681bd044e1b2c3428043019a1982037c3af1c6e01bc0428ec30fe202ec09e4201824a066a065c093186a2e4c6df83328127032c6478c9704020c0c1ad8c350e5e1d64049905a8607325c61a8321181a12ac0b7c16f1d31080664b8c351726323c7cc86950ec2082429b8c7281970c0c64c8c8f186a325c18380cb181a34140d984ab121a259c0e983390401032e1ad8c8f192e032c5c98395075e0d962e483639be6183a19cc395075e01bc2e4851518b9032e19686c11f322cb434a8d3f01950c1e2ed8339181a12ac288874f0ea633bc3598c0d09560c1c1b1878f16590d8e27887811c250ce62ed832117263e6434a832b9a7e3432181c303192e323c1ad85e7021e22a44b881fd00ce20c2183c30718690c0e6478303186a0c845c9832b06672cb471e8c728657325c5c98f990d2a34fc3c28cc486430e542144307972612ac0d98305804607da181cc97181a12ac61a81b3060634ec5c94303992e30342558c3503661ddc596802103ed0c0655081e085e31dbc7a942ef841209646d742e980022e22173c635092609844ae42e380022da216dc20905b50b867ca8b5885bf000458142db89ea3e543b1853882eb178c0ba42d783a608343e742d58c7a) (ReplayFast.packedGroup 6 0x352c1b982ff076230042b68e8a83bb007c0308d770eae176c38a8f3b1161032e05680690056068c1d78253072200045048b8b03ba2d646fc8d4506be0dac25284b109e2353c4c980cb201e2e22065c02b00022e2c5048fcb012a176c5c7848701950776015800118de2e2a0d6c3910359070e6608cef070102b603481a303ba0974000827b1c7202b45508c071faa0dcc64681c31e7102b600083910346351411e87150eae1dfc08580ff015a3a0c8698a2e84f709ec14e800115423a1437d81be853b0004095823d0e2a1d5c3bf810b01fe10bc7f48bcc84f700042e18c89086e301a12ec1a303ba097471c800114122e345ac83a31faa2e3c1b984871dea1c4c38b870d0d0a0fc406686011cee2e2483e8b4684bb00045c5812b171907767f881bf170e00545cf41db87223a2c2e4843880d301a416f806903b60774000802b185a120c1b9825190de0eea0eec001054a2da20edc06904a2000461781db185a120c62e84a51241076e00081db176a101c52d8a59072a068c24181dd020630ac62e83ad096612dc2618e550ed602dc1618be283b7000412e8c2d03b63ef4615425d86a21c12128c001185e0e8c000867716d10656081840703290776097840108ea0e8c1b9823d04a21c5438986030c2e1cd434e870d09e60772065c0cb077508962ce835e80d70e4c27f835680d301a40358001072a021c03680fd1d8a07ac1948e3f164a13c42418f3f06d60c2a035c00100d506de2ed885c80d72b4c0db802b164a120c1128b1104ba2b9c03590011f321a4c6749103200e0adc594406b80d609760158b251f321a4c6748c5506ee4004859813508360d4c59442258056089459241b7964e2b4c241810d02562c9480181b680d701ac573425b80022c9a0dbc0011f6a06dc57a40b58eae1a748278ec080d702d41dc406980d601a20fac5d50539032e6de850880d70e8c0d1806b03ea3b141ca81eb019507d60d1812b00d5032e24189210dbe138a035c015074601ac76282f3010e38b40f58c05085e0b2487b8bcc80d70aac5c582ab1fc21c5c34280cb001a1c4c1c98a091d522e241af83ad00d5032e12d8fb516b101a60348001054a2e3417980871c5a301c6378c8880d7352c0254069854a097403480010906032c17c806b1d8a0e540f58f3f05aa02b2035c001168e2e2420386690e2a1cd4881806b08622e3c15b8b76819700040fa82f30b6a032a0fac001171219a438a8d311eca0a8c5bb40698742000403482f309e207d45a3812f0c0507d6179800107420aba034c4450056108c03481f505b63b141ca808718d607ac16380331e7e0d7c170813d07b202b413d8f5f00ed0b6e00082da85f303f408187ed168d01a6000848305f20c0c03482d5065101a65bb83730bce01a20fac001042a0ebc3bc808316b200940fa430381fa043c3f68b7685f30f3416dcc6f16b109761d7802b00020b6c64182a517163b14179808718d616d40f58c05004a2f3421785a104b90b6e015844505f20bcc635802505b50be61d08001005619dc5c542e19a0a317216dc001180a07d464142d7874206fa157cfe9055e2dda16ac4830cd21eec38a42c9880e13d48828cdb06fa1b72161c3a3047a1c5438b83c70d0a003412d419580d60af40ca42b78bb6164a159c3a318a90abe1b98638855b1c7435687150d3a040c6c18f4e85570e8c33b42a58bd63b5a14ec5d7071d0a6e20d910e84eb06cc255902e84cb000461442558ef634a2129c001170d08966ad837f0291087e30a82da83e3158c015856083d31c5466a82e080d30c2c14d837f00d20eca0c4c60d058a181a089c2d512e504161c889db1ba102561c682791bbd01be0008c7e801300240378091986e0004616406f81220024096806f012a044c00083a109223cfc6e0836b08fa2ed40828121112e0404403411398ba297c1ca81a3024202ec8358edd096207e204ac091001201bc089818900020e846148a590eee2c0c0ed8bb5025e3cfc1b58ebb0e2a1c4c04a86030e6a1a7438685dd09de077612a845683b700041ca8373012a179c403860b02c731bc5f14113801230cc048806f0eee2c140898bb7184e009c1d284011e7e0dac62e887518720ebc0b1846f023e43cc4034163984e058c0e281f106222f920b1c4a502060e9423c85e7204617f4275873f0a8a184c83d41139e7e044c29e8c6d18ba1c1423782f9030e0fbc3a8820d086504167cb8ed117c5025677987151a6236ec62e409180120414171806f020a0244004812d012a00040b180bb1851058e000829d1605025603780090122041401680011b7e30a41ba81a300621e0c6878385070e34f45da81ab094a04bc0b1809517c5070e69a8efa820b0244004812d00de2dac0e181050bfe0e445828a5f03463514175812306d62edc2ba849d081604bc07f86bb093e0832082c06f001204b404881c3184e2dac61984010209070e05d802d06ea30cc5b581a300621e0c6878385070e34f45db81ab094a04bc0b1809517c9058e1818ef6820b2c1400f834f074a09d2048c009025a01bc04881051b7e0b8c00083a1037e2c0a082c091184e2dac1c88105176e12443f94105874a0d3c08288068123058c048880716da043c0e188068123024440341c38bce076a0b1c80718662dac2008479029102460858f0900c500260048dbf00121ddc037809102c6)) (q (ReplayFast.packedGroup 6 0x360038dbf002601bc0068e81000d003600080070eee004c63e8ff1000e02246148b87001a0bbc10482fd029633d426f8450801b001c044800d1851004e0038e810002004c0038c8901161ddc5c640138002004c1d18007011202f462a848316d20bc45bb40bd8eee001a009c0010566001c065801301ee02f400340138746001c044848302360e540428e011f1604645f18c05175a3d4c20380128237001c044848316d22e2c006cf530e361d841d18209202a3d24269800c81ef02142d240cb82ca001c044877709062da40f48f52817b1c445ac40a38112001a034c6350011001e051800700d2141c0658001017a03dc01c900102362c840b38af5004603c20b3c3910ada27544e9849e8237120c065810d01ee0de40658697000d03de0b380f6817b02f41d1811a817b02f40b3c47301960004051848308fa2c845918391081e37ac07e835906d636da08dc0a304b503de0658007077203dc38a837f0eae34c4285850d00c6129421280010146374459040f7800e032c0b383b8815311b420b80a88197028c0008ad3072a032c08d8b2101ee028c4ea89d308fa121c59186f91651046e24180f7800e3cfc1b582508197028c00080f716422c9c0038f3f0196385a07bc483017b00040518b2720060ee438d8d490ec202f206dc55d001102f600380690412062c7a440a988323a2a051c0a300d208740de8373015206fc67b81e10d6902a61b980a30002001c05e8b8907420edc38a8d310e32000405180a9170d02f6051806900020dcc003821d0a0e0eb40548b870722103c2458fcb0876264c27580bd076e00e40f982fb03e20a1a05eca0514121c5406d8d311dca2d62054c37300d206f40518001000e120c33480bd1afe036c066832d02822d645bb80a904de0ab45a340f187220eb4207848b1f9637ac4c985db01fa13ac6a840a386e603c470b84a500d2001c28380a31f2e00e432040a3800e141c0788e17119e01a410e81d306e606f400080f7007207e41db811b01b62eb416580a317e103de0788e17094a000400384f118de403c8108c0281e303dc034800106e6001c28380f1064200e41748c4c81e30dcc1ca80f1000d03de1ca83730002001c07b80f1901e350a074c41704f1036e38b86850e2a1ac40de802101b502f67978d428027004c38a4007800e09ec0008fb5000e2bd40348007036600ac0ee8b26800f011c0348001000e2a7407880bd032a37e470b84b11a9e06f41b98f97085e000454e8047065a03a46bf8c8308e6121c0e083ad03b6322c13c8c88838306f46e5818f0d9600140058685179d06560348007017a03c470b84a500020dcc60281b10f1e335c35986890e361b2c0219073077502f60348001000e08745c58373037a065464483af19ee02f435a419586e61b9a078c0690002001c63e80f106e606f40ca83951a861c6c6a484290485065600081bd06e630140108d430e2a1c6c38b86b11a921a147a8842f023e0652078c001000e31f41528b8a800f0004015800703820c040e0800700d2087470b8fb50f3e06f40e98f4b224200043cb80f117e203a460141c1800e00ac0348001043a07045c68e3906e6301c11482a11c8e07861ce80bd8406009405e41c1800e01a471c81c0800f3ed403480010056001c63f81e1180e0dcc0d8802b0002350c38d8d491ea2126c62940079f6a01a4000822b04ba01a400080f118063d6c38987170d0a13d40038ea884570784034800104ba01a41d1800101e208f4115871284bb03c4600422b89363ef45f885c7175907867da802b0002078463f8c0704562e320f0c06903830e8c00081c101e22d620eec15b031d060610e81fb037a0602006ce5f1ea5001e003800d179d07061b982fc832f080c1664195836222141ad804283173a9480a416389e20652077c1c10315031607e81031bd22d1a056c401032d01a605682df015a068c077839503ba00ac034800114b630b40b18df91c2e13c4252900f185615b40624163805600040b18c2c83bb03bc0568069000230bc52d81e1081a30b2077c0ad00d203bc12e8df90056068c0008b6914b630b46a2836b1ba212c46a781dd037d097605680ef00560b8c0008be3086e30b20efc39103bd03be056800116d2170c6174069815a01a413240ad815a01a4077825d055600040d78b1100560e440908fa51dd23e1c14e42ab835e385c04382f31c7e0ca475f85050f2e0a7400a876d15fe2bbc48e8b3c853b2bd45928ae7123a2c8a12ec069015a03bc0d1829d000200ac5698d45035a0dac573825d01fe40046db429d80d202b4077900304b600540958ad3164a38e457a80231a8a0dac7ba427b80022c92077c001164102b603480ad01de09ec0158001069631f213dc34b00020bcc07bcc6f180103be0568069010e03bc3628e3f0eca31f2077c0870d8a021c76281eb05e6000460090f7000231fc6268bc90f2a4412065c36b094a28ea056c0ad019600040158069034603bc63e825d19061cb40d68bcc81df068c03480ad019600ac07b825d000206b40778a990e5a28ba077cd4506d637440d181bf074203bc6fc84b11a9e077212ec3af0916103c2908d710a020e447e58dd11d0a3aaa07bc00101ee0b5c63d40f784ba000410a81351182106c6598c81002e03dc07e877f0eae368212ec001152a04fc5e4877f0e5a1d5c63d87150002) (ReplayFast.packedGroup 6 0x356c0e241638ebe08543b88277101503a61d6808100fe04a473c8017067209a46bc40e381ee00ac0b582db02c607dc1dd802b058e13c40eb840705b609cc065818b069e0bc403d848f041e080c10b82191ffa39ec75085b907f203a409484fd0072038c67a833f011606ac13340e980560b1c0748621091e01ec1a9844f08320d7c18c84a501160004182420f85b609cc0eb802b058e0eb4178807b041e0c040e2808d087e1d7c03f813b1cf239ec00b833a841f081c3768dce840f1a8434f8cdb0d26083c78241f785b600ac46083ba82c705ac16d802b058e03dc10a810d02c6230441980e705763e6434a86ef21fe3d940e2416381ee075c01582c7042a0bc403d8163012a039c0f1c5df0656440a04ac3410aae202c6c285b70129058e07b81d7080e05ac16d810d00560b1c10a81c5024e179c0b183b508e612941038a7d101505ae01582c7075a0e540b580cb010e3b147eb82150b6a08ec0f5808b03ae0d7c3b981c509561dc41d181e282d700ac163821d01ee0efc045800105ee12ac24786211182075c20382c703160d3c66281f7069a1d3c3a98003007233043598f4f023e05ac0948f3f04be11ac1f480b2877f01ec178802b058e0e542b684f10806039c708875519d2440c1df81d688070e542b682f100f603a474542f7858e087400081d301ee07c407388e1066a177c47982f7122d06ce0d982ab011203da0d9c0f70eee0a841048375005a09643648e210441038e25581b301c6142a04ec09d19a50fb636d87070f1a1d741f643f1880e3acc88143dd87ba0c2a1f6c535099e191a1ebc49b0389055e1cb812302ae181424c43d58372004a192c32504a50f4617c8015056d0f3e16f812b05c10f2e04482c7025609421e3c2e1002a059a0c7c08904a200540c5400b84a600540ca4005837a002c002818e801708240de8221031e1b2c0058d32878706c401086850d663efc44243ab8756075a1e0c1c507460e821dfd1171d150ef608590fe87770b1c07b849701cd0ee67dd82a0876f0cb42f38274876b075c18084f106261d6428741e3857a078a103c1c5021e039c24285df040d0ece2a280290b9d0ec683f86e1071d0eae0f481dd0643179c19043a38bc2179c13d437f8bce01946a8869306fe33a432a432b86561ce21d0c4f11abd0e7e27885df1abd0e762ef850886fb1dec6ff41d58a8a18bc0ea82890ee50de607f81dc86ef3aac220437385f2094c00981c5123a07ca1b7c91d03ad0db61d5896286b712ac3c7435792c208e44c54351895633743c48682867319fc031432f8206043416b4329a1823b02192cf9501790c862558021037240ca18cc5b11d150c3e1d7872883ab0e340ea430d874e40fa11dc27d04750c2e20e8e0282bf15dc0af4303875a1aaa106c31f05350006000820c8603000418642ff8002170217ec0010ac908ce000823285f700043a242f980023272178c00113b90bbe0008a3485d3000455842e380022a9a0e2c00103890b860008b9685bf00045ca42db80022b5216bc00116910b560008b98859b000455b42cb80022ad2164c00115590b1e0008b2e8587000460742b7800231d2159c001192d0abe0008c9e855b000461c42ab800230ca152c00114bd0a860008b90853b0004648428780022a9213dc001192909e60008c8e84cb00045c9425d8002326a12dc0011659094e0008c9884a3000459842438002324a11ec001194108ae0008c34845300045ea41f380022f5a0f4c001175d07860008a3083bf00045e941dd80022f420edc00117b1075e0008ae8838300045e341bf80022eda0cbc00118ed06560008c728317000458f416980022ffa0b3c0011709052e0008c70827f0004613411d80022a4208dc00118f103de0008b2a81cf000459940cb80022c1205ec0011819028e0008be481370004609408b80022bda02bc0011815011e0008b5a80270004608400d80022daa003ca0d0003022c006802b008e001c00080131706320a003c08b090600340158047000e028c0098001185a2e2c64183950ade3d62023c0a300ae0004045800d0756004c00380470056120c6168a9d021a00b404d80bd0d2a1a34349875719b63304674871506ea0ee41bb8d890bb634f41ac8385023a322c4608279179a365c86482bb03ad02f602b8f990115026e003800d0056028c02b8001002600b4616808b075630140118efb023a1a543468c8b19ae33043108375091e23045e68d3d06b2129422781b3025234b202bc013000e011c006802b000200b48138b8b153a021402b408b8002032c009c0e7000e022c000801301ee026c0b48c7a8137001c073808b0002004c1ba8a95017a00b4023800d204e046c3d48135042e39d402d809b0395046e07b80e701160004009805d027e018c34a87571a7e1c541dc83791a2d03de00380e7011600040098375152a02f40168047001a11f407b8c7a817b039c04580bc8233048c0ef40e7800e1ddc0738007000213c408c8b890f0a403a08cc007000200341ba802d1412011c07bd0270cf2343a073c007000236fc129848316b212ac0738b8907423d22073c0070146039c000800d1b7e094c5ac84ab0366406c5c783750056151c241848f03f6236c4ad87250992065a073c0a305c502a622780a88197001c006802b1b7e31f205ec0010026039c600406f85a216ea009cdbf000d)))) (q (q (q (ReplayFast.packedGroup 6 0x30e00d815d1b320a52060c621061d02fe1d28254815b00840b282e103e60f5403284ab0d2a1a3466b8cc1213a05b204ec29f05c1022e23c8194810b047400a82ca8097108c044804b047a0974056811a80df1a542a08cd70f1e01ba03dc16705c224b4023406f817a05a400984010369013615e804c809f0f5c027887b1c7e05ac1cd877706be129471f887b000239f41b5802b07ae0cb403d806f002501ee1e186cb044d01be14f816880d3346c519402d8b7219d2014c0290059018e192822a805b00b4031804f038a012c0d783cb075e0b1c16d82f100f6048c6e882eb023212940eb808b01fe008c078806504b61a54346812f19ae33043a48e8e805b01a4016808d05b6012c02781c502460bac0eb81f101fe1eaa034c04f038a02ec025402d809e071402581250336018c62e804b009e07140928f9701160e4406582c701ce158c19a8069088208d42ba840f0826096c01681d504a101a60258f970116176c13a4063809e071424d804b072e013c0e2860518ca075c0c580cb05b603fc02583970c0a319401582511c5e055c045404f8052018c01582c700960e44178807b009e022c6fc835f0962353c6a283af059e39ac742822303ae0c0412d83e3020241e46b5820705b5018e02780290116012c1c880630ba638e41e540638052012c027808b1c7200a4065832d009e022c0258df907220bc403d82c706be12942588d4f00c61b2469885110bb6178421c80e7091a036a031c0cb1b960942027c063031600a402782db0216008c16380650d2a336c66b8d3f095605c2031c029009e0b6c011810b02ca032c032832d0d2a352401480690195013e0318029059e0484362831d1f0e021c0eb825b01960cb4027802901960594034c001044d018e014804a80b7042c08782a080ab155c10a83af1ef2020437b80330266092a027c101025e102c36486cd0d3a368c07587a1029d013627882a3080e082a008c01106f603aa018c1591d622d12017c08f012e0ae40df402d8752087a014c02d006200a404288c518ba33ec0be818301420152014c78500623ed46df802905420a7466287590a82018c786810b03ba3fa40e2402986ea01341d780311f6a00bc6df900b011200b41ac835d070e12e4258805b1e3617e4014806f039632cc27080e100d21b5c027858707e901a631a86b70011016e1ac838706ba01341d780311f6a00bc8058089005a07c402d806900de15442648d0e80df402c0168219042e072c2fb4069805a0f1432886570a7e150c0e581a907f9016e17480c1000d016623c826480a311e4159404d80623ed46df803703661ddc69e84a5009a0b8406082f8809b02246df80310eee34f4252803703663ed4026809100d20032026cfb500a20b7c026816680a33ed403482b704b207da026c20902fd00c66df8089005a00c402687771a7a0dd425283591cfa0e0c1c3805900a215445bc801d00b60a841558e6500ad016e252805b05860304023405b811e0224252812900b6003416f83b7198a07143a78cc10f063d3c16b405b894a022401180610d2a34fc81d8e6501210166044803703660164037802300c21a5469f805b055a3a64048406f8586004c034c10d08a101660068059008d016e66d8ecd1f2a0be202cc2e102de0b7a028c02d011201e410b8ccc809b00c42d6900b1a7a0dd41ac8e7d0706016402d804d01ca0144230898280a30dd473e802f1b7e01441f083f680b70dd485040518112124c32b8068806300b404480310eee34f41ba84a506b239f41c183850106014402d819909c201bc23483eb0aba08b2037c03106ea0d64028802d0706020c3bb8d3d094a39f402d819909c201bc144848f119e18b2037c38507060afc227405b81120e0c0168083070a422c10d8323089e11c41f2848f07ce157c27081ab00b6026c69d82d480b707ec089820080a302246df803106ea1ddc73e81fb0aba022404e40319a7a38dc044802b03f60dd401680312016016c0168cb3042e23c40158e750ad615dc25d4031805a32cc10b83af00fa00ac6df8089009a01441ae8e3501ca00c4037809d85ce0022037c3fb06b20e1c1ae83af07fa11742a2403186b20e14017808903e20d4c853402f805e0a3c13f8089005a03640e884e0805f402c01680891f6a00c42ae837501b2138401783f707f601bc31a848f001100c60188139013a0322017c0bf01860a4c145827f06ba32c401740c986ea03641ef83fa813b09fc16883df18961b5a018c0d900623ed413f802d011234f41ba82d109c21b5c0bc86350192002433283f6806300c41c2900b05260a2c13f8d3d06ea036404e83fb005e05e414c417189e2056c0b841b38366090a0c7c1f3002a07020b5c02b055a028c7b7813e81ef04ac0cb40e38256094a025c04b01ee038c0b582c7031700ac0c7416b84b6038c0c5816b05b5062e0438e3f1fae3dec37f82c701160dbc0e240e384b61004071802b058e083c16d8c5d094a0c1c0c5420f81c600ac163825b02d71004086818b069e0e941be40e384b609441d4840103160d3c07182c709da05ac06d84770c2a177c1f6416b8752415a071c18b04a23ed475681d30002131c26089110a3e237a025c2f100f603dc1d680e304a2063c6a5816b058e012c756416b8196062c1d3834f09da05ac0eb872303ef1d74186416b9f7a04d420d90c305b6) (ReplayFast.packedGroup 6 0x5cc1d9406580960b7c278805504ca00b416b812f02ce0e94205834f00ca0f4c04980ab00d641e40e28123052e0a82035c34f1c45019610e81a3005a0b5c02582df00aa0f1c13283af025e059c00380650722374403582d50766016c1c685010232048c1bb406b9ba20ebc00380bb092207141fc891d0b6e011c258822280cb012c16f84f104ca0e9401682d708160d3c01482a10772040c02c902307e21abc3999123038a0b541ad843105760d040db804680b708cc0e283310bc22aa40e186e880ab08740d18007078e015402d804b00ca15b47e5806b1b1e3742035c48b081e048c21d40658722015202dc48b02c6030437c4055878e0854025802d05ae001c10e81a30542040c02a82d502c619c404f8621012a123c0948597038a049c11c83c880ab012c16f82a1005a078c16b405384fe3a4a025c04f00dd00b602a824f043a068c01680550dfe014c015808500ca016c0e28029024a012c1e3800b0bc61004199406587260eb409a841b222e0a6c1c7831f029e15e4035405b88e6098429581350419014e02a86ff005a014c239814f04c1014e37f8055038a00b4014807300a609ec0bf82d480a700a40168055038a1bfc02980730746183410e81a30662016c00382a1079e08541ab8493222e1ea40b38025006a0dc40678351008e365c14283e306b9016e02a81c5005200b437f83310746016c00f80650d2a1a4c3778da3077a054c15d81290536124c1ab407380aa071437f805b005a00a416f82af053a007c07b805f08021a5415986ef020d014e02a802d0c1a071437f805b005201cc02982df055e0a7407b83310bc60ffc3d7880d089a0d1c15380cd012e02ba039c02d08e609841d680d880a700b402a86ff012e08740d18029025601cc24983ad026a106c02986b9019635d404081c91cf6085485e80af0ab60f540ff82a911c101ce0168055038a0e8c4914055879a01cc03e802b05be00a47f48054816f015416f407d80e60f341e34073835a01f410a802b005a08740d18f650926098405b80350066034c0398f65058a04cc3178115012e3c1c6ac856b0b560b340c4816081a7045404b90c31f5a3c5c1608f07052902de1628f6500fa085401680d30c5e04541d7863709423fa485c85510a9209c405b8a7c80fb0bac7f481251eca01740168029022202f40dc849304c201f40f687df12ba090446d4111880201740168029092609840c583330ab6176c0f681150569042e244810b0c8618fc4c6410b931e19144da4107822604d40e2829b0662178c83240f7803e044412b8175055d038e0ab829c813f0ebc30f85030a99020e07b83d080fb038c159402d805a01f42ff85f3040901f608b802c80df00ac1e3402d80fa042c03788c1013e00b4041802906e2059c0a58169021a06e40ac40fb86b6015a079c35b017900b6085806f005a0d741ac84b1070e373426584a1006a18da04fc02d021601bc10a802b075e066c03e821d034600a416f80f305860d741ac83871b9a153430f8d97013e069c3b940f383723c4469d402d821601bc460802b00fa00a41b5802d010603be16181b90191020e077802902ce011c01381b9010503be01480ef1b021a3437e81b9017a015c0b48fbb004e0e941b484eb0db103be0148d810d221a146c381690956041a064c2df053a0adc2bd8ed681071ad402ac1670622011a016c10b00de01ec10a83af033608740d1802d00aa020c1a181c70489020e6ac845a80ab08541d7821d034609f401a80ef02ba116c00e8355097203cc6a6402d805a00d40ae8636805b042c037819b043a068c02a823703ca01ec01580831b9a0e1c28183631d160f74185829507c600b2041c77302be132a03dc2890c3a0324169406f830601f403783cf0052007c005812507a23b042008479021a04ac12b8691032e07143428cf11fd20f52037c10b0336060c03e802907263ed40cc812501060e2c0d281910be21494252807b00de3b5a041c19b0726020c07d8191034b0c2c1f18358832308740d181908333042c7da818300fa002c092818b8052062c17081970522004a0c5c479005200540b38ed709ea1a343c98fb0824b090c00a814a81f717c420f84ff0249020e04185d11cb9020e7158393043a068c77386330422020c00b80fb1d720d7a085c10b03070eb409a848f0ed1042e2ac855700fa042c1e88157079e00a47f4812b021a004c1ea8158821715642ab807d038a0f3c1e8810b0052038c00f80650d2633a47a681578256090a03ec07d0aae16d40cc407d810e08740d1819b00fa060c3a6815703160a5406f8c6c82af021c0ec81e7070609240ab4199810e013c0148fd7079a002c1e881c50332090c19080128337047400a86cf0595066627680151aae052a0c5c08904220cf439d4183810e060c11d407d810e01f40c1c3831f21036609a8081042a03620bfc10f003e0dfa098c5e30bbe10ba03ec033026201f20bcc7ad015d05c620582548047008c184416f80ba00dc0c0416d8652153a0b5c32d094a40ba0a2c5df0efa05120acc023095632ec8754157a19a09320a7c1350a56073414d413b8b92337a092c1f50bb1031608680c4822703f46f4832e81e300a4027816707263ed40d2816881d7089430740e7881e246c458859d1ba10386265854881830e1c06040d985ea0c7c29540cb82764012064c5010995)) (q (ReplayFast.packedGroup 6 0x6fa019c00b068900c60058348805b002c0fe4023801607e200ec00b027d006e00581d28033002c051400d8016003200ac40700a500460de8ef10a9d003e18b831b0096084a005c0290066007c0168015001607cc01580190452077c278806103821a5469f80330052166c285400b802a00a4019801f01fe002c01581971f6a0c24009400b801e002c00c82b30022006c0e2826f025e0ba41d7803301fe00a410e81a3003e046414e805f00a202d434686a71982168a00dc0330052067c4994011801e0b0c014800f056e00cc07f8022801f002c01980ff0052007c02f868d1982006c00e812f0816004400780290066007c05f8168801f00cc07f8029003e017c00e8567001e1a5466b80290066007c673401d805200cc07f801f00be1a5466b801901e5006e014803301fe007c02f86910d0a1a5469f800b00320ebc10e81a3003a0b242788195004e0dc4678803d0356033400d8d451ba237e425882231a9e0f8c082401b806601740168279039e356c00d401d801600a4019801f025e03fc02f86931b461a34660869519b60ebc10e81a309e20e0445f81c5023a09bc08c85a308f2052a005c029006603fc00f801505f2017c3488685059608740d1805d01060d3c013801d1a8a0dac01f83d51d0a002c37d8170803b00a4019805d010603fc00f805f0d2633a4348868501c6101c00e803300ba038c0148027002a0be400f802d06e233c401e81ab07aa03340a181cf0caa006e00d90bf0389007600a82f90066017401480ff003e017c3498ce9220608f4203868d19821a5466d802d01da0aec1c081c506820e8405685db10ba020200ac0330a62017409583d1002a03c200cc01909160eb42078d71003a08740d185210a76119c1ed80e6803300742ab8019005600b417782e305d2078c1664019803a155c00c804d006600a400c801d0aae08740d1801f07823ff401881e504de01541769027018501567fe90bf00630eb412080cb21990066019802b003a155c014801f005a08a4157829d218a121476b840702ea1a440e28685003200c4161802900660adc1b88d87035642fa018c0291cd20ada00cc02b006600a476b86931b461a5466b821d0346085400f80191966409c094813902a2033406182c3037200c200ec01d0a02085402a8549099600d4281819b043a068c1c3802b075a352c1af85850276365c26b85991f96023c431804d056e00a4013834f006600b416190c5066d015600e85010a060e1c0cd821d034600ac1d6803300ba00a402a805b056e0dc46a5813b1b2e3f2c077405b803a140c0cd821d03460e1c02d8d4b1d15016e02a801d0a0218841c3802b1d563f2c026405594fa00766e6801d00b61dcc02a405b8942373202ac215033608740d18263003a0c0c02a81c704d6063202ac21505ba00ac019805d0052015415b82c306e206e429080c880ab1484026c0330052360434a8cd7005200cc00f835b01360e7c02b401d875a01343128dcd042a0b74131819b043a068c01580290066007c13e803503420674262845b0252118c6a5858500aa34642cc835d07e6264c00e818d011e02cc07e805f0d2a1a3466b8cc100b63c3c07d829c80b700b401481e906b608a202ac19b043a068c1d6804d042a09f4131845b08ca11841fa819b043a068c6e683ad009a085413e826308b60154232846108c606740d0803500660174016835513260fe4050807502260de202ac3ad071e118c026c2150a99012e28080e0806700b4044804b0066015402d808700ca0d2c0268f7b038a0bf403d85570ef20e8c094807307560af403e404d810e00b40f48057009a021203ec33100f9019604386c50586056c0168229010e0a7408184071ef607141e882bd075e155c5f082af0dd204c4867404d8212013202dc0550052012c05b4055809600cc179806505be01540e2855705aa085401682d7000e08740d1823300b60134094812f054232cc1328017091639c4073406580960bcc1e7405580aa012c01982f305be0f3c278855705aa0ebc0f2802d05ae0a8488187391a7e0e74252826f045d015602582f3079e0ebc003821d03460462019c04b00660152029c5e709e20af4189875921e2143a019c0871fae0254032819b010e08740d1802d01260f4411482c3075e1de4635875f02b6014c0198295049203440f584eb038a0af47b69078812702540328087005a024c67d81eb038a0dcc00a8096812701940cd8087043a068c0168089042a1de40498c6a812f070448e8168812b01940cd8087043a068c0168089001608543bc8c6b048e024e3af805300660a541ec873a80cb021c0328085a08a0712032c0871fae01941e8807b0103004c00a816880f70204014815b057a01ea040c02d031d01f617286e9198233bc782838102b607a2039c2af05f6026c0ed810102b63c1435f86c50d3e373c13d4065810e0eb411d819b043a068c10a824700ca07140b1802d005201cc15782fb0136056c03dc6bd06b501ce04383ad0476066c10e81a301961ae414a8215048e0194635801702c61de41ca80cf075a0db4075835f0ee603942a58fb71bbe1664136817902150196043808903d61a6a02ac065005a0b5c02a826500960b7c27883c7042a0ebc0978167074a0d3c003821d0346037c06b861100f60b541f8805b05420e446a28dd107de01be1d781230176) (ReplayFast.packedGroup 5 0x199c17680a707f20f4c1b38dfd0e05005e0038395075e00f4027836506be12c40e2870505fa00b41d88f3f00ce061c03b8087010a02bc00b809900560552016c3950e0a0ec4027806d00e2008c0c3817d06ca06ec0f780b90092020411884da8057001c0278395085200e40e28df3075e00f409b856d05fa00ac2c282e905c60054177402b850e07848798878800f00a4017809d005206f401b8073075e00ac3af802d008e0884101807b00fe005c094804504de00a40de8371007a00bc15080f5000e3fa40578d99065e033473c80590d51011e014802f037a00ac01e82a105be00b427883af0d921b1c3658d310d3a3eec3428cc51c22099419384a505aa3d94310800306be0b5c24783851d9e3d3a016c029006e01cc01681c4808b00bc0238028807b00a4017803d008a011e023803700e6025c170802b03010116017803d01ea001c6a2836b1ba212940148df909623a146a78265074a004417083af035a264c08c82d709d6071483c840b00d500f66a2836b1ba212940148011007a3b740908fa5009e3744014803700ea01140f9801300a206f47cb885302020712022cf8702423cac76e8fa51a8a37440228f970cc205f404881c501720fa41f7828d0b5a0b241778101027a20e2022c3af1ba200a401b8edd00ea3e1c01e86c51f4a013c6a2836b094a0e440f48023000202f405d83a5025e3bb402f88af097a01bc03c8fb6807b35141b58dd1094a00a401380210362024a017c0291c7a00bc00c8efb005e006487d8028805f00a4017803d005606b404d81a300a601940258e851b0213c40bb804c807b00bc014803700ba01cc6e88e39098e014471e8089105500be017803d0052007c0228193048500f6014801f00aa05b402d402f8052007c02e8027075e00ac03086950d1a1a443498d3f19821a14674809b034601540298065021a0dc40a2803d00fa0334017804d11821884247804b039e02a404786f2805f3d3401790470389026e71e8028812f0dc40068d2b05be0d8400840958042024e7048cc7110902461d78d451ba20e5425886611be60fa4111408587de0fa415880310102021404186350506147418d831508d60e0c1c483af1c9e02441af80c71d6901260248017016100b6196802d0fb2002c3de406981aa3602005c00b00d1018e0058062805f002c01740918016036a004c00b001100060058000811b002c3ad408980160bfa043c00b0b95021600582808107002c8094081801636ca03ec00b025901ee005843e80eb002c3a8407380160232032c00b0121017e00581f080b7002c156405580160aaa029c00b05490146005855c809b002c115404b8016))) (q (q (ReplayFast.packedGroup 4 0x179c1ca816b06bd000e0178003001a001c0e2800b00aa043c00787050095003e027806500aa00540e2400b801600bc001800d009e0e541af800700a6068c0908edd20d612c4011400b8006001c0e2802f001a013c032805f00fa023401885e1131e183418e81210f46012a003c02f00060034027839500ca00a421483110031000e0148027006e001c027839506be1294005842900023cfc1b580028017002c02f8007009e00f40e2860d011a00c400783a3131d003e306805f053a0abc098898e801700a401b8007072a0d7c252804f004e3cfc1b5800f001607141968007007a3cfc1b58029072a0d7c252804f037a004412182f90bce40ba005c029006e001c1ca835f094a013c0138f3f06d6002c007c4290002000e0078029006e0004003839506be129401e802709e2005c34186c9110a00fc021805700060334636850b044e07a43a781470282101c75e401789e205ec003400f812a0b0a005c007072a0ebc38283b1038a0cb4014803706be013c01e800b00360004682802311a6238c46a82d901ba2342005c007072a0ebc38283b1007a0714196802906be013c1b280170016247c0c281bd11a9002e00b803d000e00a401b839506be0ebc0e2870505fa00b4196804f00723cfc1b58027001602946cc803301060a2400788f10cd6) (ReplayFast.packedGroup 3 0x4001802902ce06f4034811b090202ec0e24001800e15a46e88edd07320484001811d000a0ebc24e804102d2000c00e80071f3a000c08e81211dba013c6e88569073200141d7849d008200046a2836b094a00a41e186cb2022002c00680090176017a006cf87000d002e7a881c4800b001c6a2836b0052002c006800f000a004a007c5691a8a3744001811d047d0036001801c8017013c02880071dba3e746e88075094a00a41cc8165004206e446785050f16382400486af0d6618d467786cb0c56018c80889190c2a016a003c04f00060adc003811f0a6600a40018c6f02d1001e0e28029000600740a582b7037a)) (q (ReplayFast.packedGroup 2 0xc08e8007075a007407c814b018a00a476b86c1006e007c67b81bd0d220cb403982030d0a071403f8025006a00ec0a680e8800f001c00480050002000c00e814b056e065404580291dae10040a480370d1a1a4c0e280731982368c0b7826f1fd2168c0e04009800600040b34007800603c2002c003003a) (ReplayFast.packedGroup 0 0x280090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27811 : (runProg 6 (evenMask 217) (s27811,get4 s27811 0) p27811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h52 h56 h71 h74 h80 h85 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u108 (R u98 (R u74 Z2158 74) 98) 108)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4838 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1147,Z6060,Z1147,Z1147⟩,⟨(R u37 Z2278 37),(R Z7533 u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3201⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z5141,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1382 91),Z6512,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2449,(R Z7786 u99 99),Z2449,Z2449⟩,Z3351⟩,⟨⟨(R u16 Z674 16),(R (R Z5386 u56 56) u106 106),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1549,Z6818,Z1549,Z1549⟩,(R u101 Z2738 101),Z3645⟩,⟨⟨Z920,Z5656,Z920,Z920⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6990,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2943 121),Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4885 u8 8) u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z6096,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨Z2325,Z7637,Z2325,Z2325⟩,Z3245⟩,⟨⟨(R u74 Z486 74),Z5180,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1402 27),(R Z6596 u99 99),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2529 121),(R Z7817 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3447⟩,⟨⟨(R u74 Z715 74),(R Z5432 u22 22),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1596 91),(R Z6850 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2794,Z3708⟩,⟨⟨(R u91 Z977 91),(R Z5814 u106 106),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1960 37),Z7026,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2981 121),(R Z4758 u8 8)⟩⟩,⟨⟨⟨Z165,(R Z5073 u22 22),Z165,Z165⟩,⟨Z1246,Z6360,Z1246,Z1246⟩,⟨(R Z2380 u106 106),Z7677,(R Z2380 u106 106),(R Z2380 u106 106)⟩,Z3277⟩,⟨⟨(R u91 Z550 91),(R Z5243 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1476,Z6672,Z1476,Z1476⟩,(R u52 Z2600 52),Z3524⟩,⟨⟨(R u16 Z783 16),(R (R Z5469 u22 22) u56 56),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1647,Z6918,Z1647,Z1647⟩,Z2840,Z3754⟩,⟨⟨Z1016,Z5976,Z1016,Z1016⟩,⟨(R u121 Z2102 121),Z7347,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3112 57),(R Z4787 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z5093 u22 22) u106 106),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1329,Z6470,Z1329,Z1329⟩,⟨Z2418,Z7718,Z2418,Z2418⟩,Z3305⟩,⟨⟨(R u108 Z611 108),(R (R Z5323 u22 22) u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1519,Z6765,Z1519,Z1519⟩,(R u52 Z2667 52),Z3589⟩,⟨⟨(R u65 Z872 65),(R Z5492 u22 22),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1773,Z6956,Z1773,Z1773⟩,(R (R Z2910 u104 104) u116 116),Z3824⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z6008,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R Z2222 u99 99),Z7501,(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3173,(R (R Z4807 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4855 u8 8) u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1152 21),(R Z6068 u99 99),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z2290 37),(R Z7538 u99 99),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3206⟩,⟨⟨(R u71 Z385 71),Z5152,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1387 91),Z6522,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2456 u44 44),(R Z7794 u99 99),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3357⟩,⟨⟨Z681,Z5401,Z681,Z681⟩,⟨Z1553,Z6824,Z1553,Z1553⟩,(R (R Z2774 u38 38) u56 56),Z3663⟩,⟨⟨(R Z930 u66 66),(R Z5734 u56 56),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1895 101),(R Z7004 u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2948 57),Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4890 u8 8) u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1228,Z6238,Z1228,Z1228⟩,⟨Z2342,(R Z7654 u99 99),Z2342,Z2342⟩,Z3257⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z5188 u56 56),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1422 91),(R Z6609 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2552 52),Z3472⟩,⟨⟨Z724,(R (R Z5445 u22 22) u106 106),Z724,Z724⟩,⟨Z1606,(R Z6855 u99 99),Z1606,Z1606⟩,Z2802,Z3716⟩,⟨⟨Z985,(R Z5849 u56 56),Z985,Z985⟩,⟨(R u37 Z1972 37),Z7308,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4763 u8 8)⟩⟩,⟨⟨⟨Z175,Z5078,Z175,Z175⟩,⟨Z1251,(R Z6372 u104 104),Z1251,Z1251⟩,⟨Z2388,Z7687,Z2388,Z2388⟩,(R Z3288 u56 56)⟩,⟨⟨(R u91 Z558 91),(R Z5294 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1495 u85 85),Z6710,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2642 u116 116),Z3546⟩,⟨⟨(R u16 Z790 16),(R (R Z5473 u22 22) u106 106),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1656 u80 80),(R Z6924 u104 104),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2854,Z3794⟩,⟨⟨Z1027,Z5984,Z1027,Z1027⟩,⟨(R (R Z2138 u34 34) u44 44),(R Z7364 u99 99),(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,(R u121 Z3136 121),(R Z4792 u8 8)⟩⟩,⟨⟨⟨Z289,(R Z5099 u22 22),Z289,Z289⟩,⟨(R u74 Z1345 74),Z6483,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2430,Z7725,Z2430,Z2430⟩,Z3309⟩,⟨⟨(R Z639 u5 5),(R Z5348 u56 56),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1527,(R Z6771 u104 104),Z1527,Z1527⟩,(R (R u52 Z2673 52) u56 56),Z3598⟩,⟨⟨(R Z904 u22 22),(R Z5496 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1788,(R Z6973 u99 99),Z1788,Z1788⟩,(R u57 Z2929 57),Z3840⟩,⟨⟨Z1134,Z6019,Z1134,Z1134⟩,⟨(R u108 Z2258 108),Z7507,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3180,(R (R Z4811 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4863 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1182 71),Z6078,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z2307 101),(R Z7544 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3210⟩,⟨⟨(R u1 Z417 1),Z5165,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1391 91),(R (R Z6572 u99 99) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2473 108),(R Z7805 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3375⟩,⟨⟨Z691,(R Z5408 u56 56),Z691,Z691⟩,⟨(R u27 Z1566 27),(R Z6830 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3670⟩,⟨⟨(R Z935 u66 66),(R Z5759 u106 106),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z7010 u104 104),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u57 Z2952 57),(R (R Z4035 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4899 u8 8) u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,(R Z6262 u104 104),Z1235,Z1235⟩,⟨(R Z2353 u38 38),(R Z7659 u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3262⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u106 106),(R Z5211 u22 22),(R (R u74 (R Z510 u66 66) 74) u106 106),(R (R u74 (R Z510 u66 66) 74) u106 106)⟩,⟨(R u91 Z1426 91),(R Z6620 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u98 Z2577 98),Z3489⟩,⟨⟨(R u71 Z761 71),(R Z5451 u22 22),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u16 Z1622 16),(R Z6861 u104 104),(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2806,Z3741⟩,⟨⟨Z1001,(R Z5857 u56 56),Z1001,Z1001⟩,⟨Z2016,Z7314,Z2016,Z2016⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4769 u8 8) u22 22)⟩⟩,⟨⟨⟨Z186,Z5083,Z186,Z186⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6396,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2394,(R Z7702 u99 99),Z2394,Z2394⟩,Z3295⟩,⟨⟨(R u16 Z582 16),(R Z5314 u22 22),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1501,Z6720,Z1501,Z1501⟩,(R u52 Z2650 52),Z3551⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z5479 u22 22) u106 106),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6930,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2858,Z3811⟩,⟨⟨(R Z1037 u116 116),Z5988,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z2143 u10 10) u34 34) u44 44),(R Z7371 u104 104),(R (R (R Z2143 u10 10) u34 34) u44 44),(R (R (R Z2143 u10 10) u34 34) u44 44)⟩,(R u121 Z3143 121),(R Z4796 u8 8)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5115,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u74 Z1352 74),Z6491,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2434,(R (R Z7770 u99 99) u104 104),Z2434,Z2434⟩,Z3314⟩,⟨⟨Z648,Z5367,Z648,Z648⟩,⟨Z1538,Z6794,Z1538,Z1538⟩,(R u37 (R u21 Z2710 21) 37),Z3604⟩,⟨⟨(R Z908 u22 22),(R (R Z5504 u22 22) u56 56),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u52 Z1828 52),Z6979,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 Z2933 121),Z3859⟩,⟨⟨Z1138,Z6040,Z1138,Z1138⟩,⟨(R u108 Z2268 108),(R Z7513 u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3186,(R Z4827 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4874 u8 8) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1194 71),Z6084,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z2316 101),Z7555,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3232⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5176,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1395 27),(R Z6584 u99 99),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2516 121),(R Z7810 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3432⟩,⟨⟨Z705,(R Z5414 u56 56),Z705,Z705⟩,⟨(R u91 Z1585 91),Z6836,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2784,Z3692⟩,⟨⟨(R u91 Z967 91),(R Z5779 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1940 101),(R Z7015 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2974 121),(R (R Z4747 u8 8) u56 56)⟩⟩,⟨⟨⟨Z161,Z5065,Z161,Z161⟩,⟨Z1241,Z6286,Z1241,Z1241⟩,⟨(R Z2376 u106 106),(R Z7665 u104 104),(R Z2376 u106 106),(R Z2376 u106 106)⟩,Z3267⟩,⟨⟨(R u91 Z541 91),(R (R Z5218 u22 22) u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1446,Z6654,Z1446,Z1446⟩,(R u98 Z2587 98),Z3517⟩,⟨⟨(R u71 Z768 71),(R (R Z5460 u22 22) u56 56),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1634,Z6872,Z1634,Z1634⟩,(R Z2830 u56 56),Z3747⟩,⟨⟨(R u52 Z1005 52),Z5956,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7340,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u108 Z3097 108),(R Z4777 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z5088 u22 22),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6459 u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2406,(R Z7707 u104 104),Z2406,Z2406⟩,Z3299⟩,⟨⟨(R u108 Z600 108),(R (R Z5318 u22 22) u106 106),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1507,Z6726,Z1507,Z1507⟩,(R u52 Z2657 52),Z3572⟩,⟨⟨Z830,(R Z5487 u22 22),Z830,Z830⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),(R Z6950 u99 99),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106)⟩,Z2900,Z3817⟩,⟨⟨(R Z1041 u116 116),(R Z5998 u104 104),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z2193 u44 44),(R Z7376 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3155,(R (R Z4802 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u71 Z334 71),Z5127,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1378 91),(R Z6501 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u16 Z2439 16),(R (R Z7775 u99 99) u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3319⟩,⟨⟨(R Z669 u69 69),Z5377,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1544,Z6800,Z1544,Z1544⟩,(R u37 (R u21 Z2720 21) 37),Z3619⟩,⟨⟨Z913,Z5591,Z913,Z913⟩,⟨(R u37 Z1880 37),(R Z6984 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2939 121),Z3866⟩,⟨⟨(R Z1143 u85 85),Z6048,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u108 (R Z2272 u106 106) 108),Z7519,(R u108 (R Z2272 u106 106) 108),(R u108 (R Z2272 u106 106) 108)⟩,Z3196,(R (R Z4834 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4842 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1148,(R Z6065 u99 99),Z1148,Z1148⟩,⟨(R u37 Z2281 37),(R Z7534 u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3203⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z5144 u56 56),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1383 91),Z6514,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u16 Z2450 16),(R Z7788 u99 99),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3352⟩,⟨⟨(R u16 Z675 16),(R Z5388 u106 106),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1550,(R Z6820 u99 99),Z1550,Z1550⟩,(R u101 Z2740 101),Z3649⟩,⟨⟨Z922,(R Z5659 u56 56),Z922,Z922⟩,⟨(R u101 Z1889 101),Z6991,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2944 121),Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4886 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z6098,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2329,Z7638,Z2329,Z2329⟩,Z3246⟩,⟨⟨(R u74 Z488 74),(R Z5183 u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1403 27),(R Z6598 u99 99),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2537 u97 97),Z7836,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3449⟩,⟨⟨(R u74 Z716 74),(R Z5436 u22 22),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1597 91),(R Z6851 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2797,Z3710⟩,⟨⟨(R u91 Z979 91),(R Z5843 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1961 37),Z7028,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4759 u8 8) u106 106)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5075,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1247,(R Z6366 u99 99),Z1247,Z1247⟩,⟨(R Z2381 u106 106),Z7681,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3280⟩,⟨⟨(R u91 Z554 91),Z5251,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1477,Z6682,Z1477,Z1477⟩,(R u52 Z2604 52),Z3525⟩,⟨⟨(R u16 Z784 16),(R Z5470 u22 22),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1650,Z6920,Z1650,Z1650⟩,Z2841,Z3756⟩,⟨⟨Z1018,Z5981,Z1018,Z1018⟩,⟨(R u121 Z2106 121),Z7350,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3117 57),(R Z4788 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z5095 u22 22),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1330 u10 10),Z6472,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2424,Z7720,Z2424,Z2424⟩,Z3306⟩,⟨⟨Z618,(R Z5325 u22 22),Z618,Z618⟩,⟨(R Z1522 u22 22),Z6767,(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R (R u52 Z2668 52) u56 56),Z3591⟩,⟨⟨(R Z878 u85 85),(R Z5493 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1785,Z6957,Z1785,Z1785⟩,(R (R Z2911 u104 104) u116 116),Z3825⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z6010,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u108 Z2254 108),(R Z7503 u99 99),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3174,(R (R Z4808 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4856 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1173 u7 7),(R Z6070 u104 104),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 Z2291 37),(R Z7540 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3207⟩,⟨⟨Z391,(R Z5153 u56 56),Z391,Z391⟩,⟨(R u91 Z1388 91),Z6523,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2462 108),(R Z7795 u99 99),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3359⟩,⟨⟨(R u16 Z685 16),Z5403,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1554 27),Z6826,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3665⟩,⟨⟨(R Z932 u66 66),Z5736,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 Z1896 101),(R Z7006 u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2949 57),Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4894 u8 8) u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1230,Z6246,Z1230,Z1230⟩,⟨Z2345,(R Z7655 u99 99),Z2345,Z2345⟩,Z3258⟩,⟨⟨(R (R u74 (R Z507 u66 66) 74) u106 106),(R Z5189 u56 56),(R (R u74 (R Z507 u66 66) 74) u106 106),(R (R u74 (R Z507 u66 66) 74) u106 106)⟩,⟨(R u91 Z1423 91),(R Z6610 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2554 52),Z3473⟩,⟨⟨(R u16 Z725 16),(R Z5447 u22 22),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u16 Z1614 16),(R Z6857 u104 104),(R u16 Z1614 16),(R u16 Z1614 16)⟩,Z2803,Z3718⟩,⟨⟨Z989,Z5850,Z989,Z989⟩,⟨(R u101 Z1998 101),Z7309,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4764 u8 8) u56 56)⟩⟩,⟨⟨⟨Z176,(R Z5079 u106 106),Z176,Z176⟩,⟨Z1252,Z6378,Z1252,Z1252⟩,⟨Z2389,(R (R Z7697 u99 99) u104 104),Z2389,Z2389⟩,Z3291⟩,⟨⟨Z560,(R Z5303 u56 56),Z560,Z560⟩,⟨(R Z1498 u85 85),Z6715,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R (R Z2644 u99 99) u116 116),Z3547⟩,⟨⟨(R u16 Z793 16),(R (R Z5474 u22 22) u106 106),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1657 u80 80),Z6926,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2855,Z3795⟩,⟨⟨Z1029,Z5985,Z1029,Z1029⟩,⟨(R (R (R Z2139 u10 10) u34 34) u44 44),(R Z7365 u99 99),(R (R (R Z2139 u10 10) u34 34) u44 44),(R (R (R Z2139 u10 10) u34 34) u44 44)⟩,(R u121 Z3137 121),(R Z4793 u8 8)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z5100 u22 22),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u74 Z1347 74),Z6484,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2431,Z7726,Z2431,Z2431⟩,Z3310⟩,⟨⟨(R Z640 u5 5),Z5352,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1533,Z6773,Z1533,Z1533⟩,Z2700,Z3599⟩,⟨⟨(R Z905 u22 22),(R (R Z5499 u22 22) u56 56),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1818,(R Z6974 u104 104),Z1818,Z1818⟩,(R u121 Z2930 121),Z3841⟩,⟨⟨Z1135,Z6022,Z1135,Z1135⟩,⟨(R u108 Z2259 108),Z7509,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3181,(R (R Z4812 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4864 u8 8) u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1183,Z6079,Z1183,Z1183⟩,⟨(R u101 Z2310 101),(R Z7545 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3211⟩,⟨⟨(R u1 Z424 1),(R Z5168 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1392 91),(R Z6578 u99 99),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7806 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3376⟩,⟨⟨(R u74 Z702 74),Z5409,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1571 27),(R Z6831 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2780,Z3689⟩,⟨⟨Z936,Z5774,Z936,Z936⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z7011 u104 104),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R u57 Z2953 57),(R Z4659 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4906 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1236,(R Z6263 u104 104),Z1236,Z1236⟩,⟨(R Z2354 u38 38),(R Z7661 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3263⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u106 106),(R (R Z5213 u22 22) u106 106),(R (R u74 (R Z511 u66 66) 74) u106 106),(R (R u74 (R Z511 u66 66) 74) u106 106)⟩,⟨(R u91 Z1427 91),(R Z6622 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u98 Z2584 98),Z3491⟩,⟨⟨(R u71 Z764 71),(R Z5452 u22 22),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u16 Z1623 16),(R Z6862 u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2817,Z3742⟩,⟨⟨(R u52 Z1002 52),(R Z5863 u56 56),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R Z2032 u38 38) u56 56),Z7317,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,Z3052,(R Z4771 u8 8)⟩⟩,⟨⟨⟨Z187,(R Z5084 u56 56),Z187,Z187⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6398,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2395,(R Z7703 u99 99),Z2395,Z2395⟩,Z3296⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z5315 u22 22),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1503,(R Z6722 u99 99),Z1503,Z1503⟩,(R u52 Z2651 52),Z3564⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R (R Z5480 u22 22) u106 106),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6931,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2887,Z3813⟩,⟨⟨(R Z1038 u116 116),(R Z5994 u99 99),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2170,(R Z7372 u104 104),Z2170,Z2170⟩,(R u121 Z3144 121),(R Z4797 u8 8)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5116,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u74 Z1353 74),Z6492,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2435,(R (R Z7771 u99 99) u104 104),Z2435,Z2435⟩,Z3315⟩,⟨⟨Z657,(R Z5369 u56 56),Z657,Z657⟩,⟨Z1539,Z6795,Z1539,Z1539⟩,(R u37 Z2712 37),Z3613⟩,⟨⟨(R Z909 u22 22),(R (R Z5505 u22 22) u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u52 Z1837 52),Z6980,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 Z2934 121),Z3860⟩,⟨⟨Z1139,Z6045,Z1139,Z1139⟩,⟨(R u108 Z2269 108),(R Z7514 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3187,(R Z4828 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4876 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1196 u85 85),Z6090,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2317 101),Z7558,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3233⟩,⟨⟨(R u65 Z443 65),Z5177,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1396 27),(R Z6590 u99 99),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2519 121),(R Z7811 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3441⟩,⟨⟨Z706,(R Z5424 u22 22),Z706,Z706⟩,⟨(R u91 Z1586 91),Z6837,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2786,Z3694⟩,⟨⟨(R u91 Z970 91),Z5780,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1941 101),Z7022,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2976 121),(R Z4752 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5066,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1242,Z6288,Z1242,Z1242⟩,⟨(R Z2377 u106 106),(R Z7666 u104 104),(R Z2377 u106 106),(R Z2377 u106 106)⟩,Z3270⟩,⟨⟨(R u91 Z544 91),(R Z5219 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1447,Z6666,Z1447,Z1447⟩,(R Z2589 u116 116),Z3519⟩,⟨⟨(R u71 Z770 71),(R Z5462 u22 22),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1636,Z6875,Z1636,Z1636⟩,Z2834,Z3749⟩,⟨⟨(R u52 Z1007 52),Z5966,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7342,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R Z3100 u116 116),(R Z4783 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5090 u22 22),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6460 u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2411,(R Z7709 u104 104),Z2411,Z2411⟩,Z3300⟩,⟨⟨(R u74 Z605 74),(R Z5320 u22 22),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1510,Z6728,Z1510,Z1510⟩,(R u52 Z2661 52),Z3574⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5488 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R Z6951 u104 104),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,(R (R Z2906 u104 104) u116 116),Z3818⟩,⟨⟨(R u21 Z1057 21),(R Z5999 u104 104),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u108 Z2197 108),Z7383,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3158,(R (R (R Z4804 u8 8) u22 22) u106 106)⟩⟩,⟨⟨⟨(R u71 Z335 71),Z5131,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u91 Z1379 91),(R Z6502 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2443,(R Z7782 u99 99),Z2443,Z2443⟩,Z3326⟩,⟨⟨(R Z670 u69 69),(R Z5378 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1546,Z6801,Z1546,Z1546⟩,(R u101 Z2729 101),Z3620⟩,⟨⟨Z914,Z5601,Z914,Z914⟩,⟨(R u37 Z1882 37),Z6986,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2940 121),Z3868⟩,⟨⟨(R Z1144 u85 85),Z6054,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 (R Z2273 u106 106) 108),Z7520,(R u108 (R Z2273 u106 106) 108),(R u108 (R Z2273 u106 106) 108)⟩,Z3198,(R Z4835 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4847 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1149 21),(R Z6066 u99 99),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z2284 37),(R Z7536 u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3204⟩,⟨⟨(R u71 Z380 71),Z5146,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u91 Z1384 91),Z6516,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u16 Z2451 16),(R Z7789 u99 99),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3353⟩,⟨⟨Z679,(R Z5393 u56 56),Z679,Z679⟩,⟨Z1551,(R Z6821 u104 104),Z1551,Z1551⟩,(R Z2748 u85 85),Z3651⟩,⟨⟨Z924,Z5691,Z924,Z924⟩,⟨(R u101 Z1891 101),(R (R Z7001 u99 99) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2945 121),Z3879⟩⟩,⟨⟨⟨Z88,(R Z4887 u8 8),Z88,Z88⟩,⟨(R (R Z1226 u8 8) u56 56),Z6100,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2339,Z7640,Z2339,Z2339⟩,Z3251⟩,⟨⟨(R u74 Z491 74),Z5184,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1404 27),(R Z6606 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2541,Z7840,Z2541,Z2541⟩,Z3469⟩,⟨⟨Z717,(R Z5441 u22 22),Z717,Z717⟩,⟨(R u91 Z1598 91),(R Z6853 u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2800,Z3713⟩,⟨⟨(R u91 Z980 91),(R Z5847 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1969 37),Z7029,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4761 u8 8)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5076,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1249,(R Z6368 u99 99),Z1249,Z1249⟩,⟨Z2382,Z7685,Z2382,Z2382⟩,Z3283⟩,⟨⟨(R u91 Z555 91),(R Z5264 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1483,Z6702,Z1483,Z1483⟩,Z2633,Z3539⟩,⟨⟨(R u16 Z787 16),(R Z5471 u22 22),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1653 u80 80),Z6921,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2847,Z3760⟩,⟨⟨Z1021,Z5982,Z1021,Z1021⟩,⟨(R u121 Z2109 121),Z7351,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z3118 57),(R Z4789 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z5097 u22 22),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R Z1331 u10 10),Z6474,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2427,Z7722,Z2427,Z2427⟩,Z3307⟩,⟨⟨Z621,(R Z5326 u22 22),Z621,Z621⟩,⟨(R Z1524 u22 22),Z6768,(R Z1524 u22 22),(R Z1524 u22 22)⟩,(R (R u52 Z2670 52) u56 56),Z3593⟩,⟨⟨Z883,(R Z5494 u22 22),Z883,Z883⟩,⟨Z1786,Z6958,Z1786,Z1786⟩,(R u57 Z2914 57),Z3833⟩,⟨⟨Z1132,Z6017,Z1132,Z1132⟩,⟨(R u108 Z2255 108),(R Z7504 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3175,(R (R (R Z4809 u8 8) u22 22) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4857 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z1180 71),(R Z6072 u104 104),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2299,(R Z7541 u104 104),Z2299,Z2299⟩,Z3208⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z5154,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1389 91),Z6526,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2464,(R Z7796 u99 99),Z2464,Z2464⟩,Z3372⟩,⟨⟨(R u16 Z686 16),(R Z5404 u56 56),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1564 27),Z6827,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3666⟩,⟨⟨(R Z933 u66 66),(R Z5747 u56 56),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1901 101),(R Z7007 u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2950 57),Z3887⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4895 u8 8),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1232,(R Z6258 u99 99),Z1232,Z1232⟩,⟨Z2348,(R Z7657 u99 99),Z2348,Z2348⟩,Z3259⟩,⟨⟨(R (R u74 Z508 74) u106 106),(R Z5193 u22 22),(R (R u74 Z508 74) u106 106),(R (R u74 Z508 74) u106 106)⟩,⟨(R u91 Z1424 91),(R Z6612 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u98 Z2573 98),Z3475⟩,⟨⟨(R u16 Z727 16),(R Z5449 u22 22),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u16 Z1620 16),(R Z6858 u104 104),(R u16 Z1620 16),(R u16 Z1620 16)⟩,Z2804,Z3719⟩,⟨⟨(R u52 Z996 52),(R Z5853 u56 56),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z7311 u99 99),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4765 u8 8)⟩⟩,⟨⟨⟨Z184,Z5081,Z184,Z184⟩,⟨Z1253,Z6380,Z1253,Z1253⟩,⟨Z2390,(R Z7699 u99 99),Z2390,Z2390⟩,Z3293⟩,⟨⟨Z565,(R Z5307 u56 56),Z565,Z565⟩,⟨(R Z1499 u85 85),Z6717,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R (R Z2645 u99 99) u116 116),Z3548⟩,⟨⟨(R u16 Z796 16),(R (R (R Z5477 u22 22) u56 56) u106 106),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1658 u80 80),Z6927,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2856,Z3799⟩,⟨⟨Z1032,Z5986,Z1032,Z1032⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z7367 u99 99),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z3138 121),(R Z4794 u8 8)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5101 u22 22),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u74 Z1349 74),Z6489,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2432,Z7731,Z2432,Z2432⟩,Z3311⟩,⟨⟨(R Z642 u5 5),(R Z5359 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1535,Z6776,Z1535,Z1535⟩,(R u37 Z2703 37),Z3602⟩,⟨⟨(R Z906 u22 22),(R Z5500 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u52 Z1824 52),Z6976,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z2931 121),Z3854⟩,⟨⟨Z1136,Z6024,Z1136,Z1136⟩,⟨(R u108 Z2266 108),Z7510,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3183,(R (R Z4822 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4869 u8 8) u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u71 Z1184 71),Z6080,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z2311 101),Z7552,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3219⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5171,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1393 91),(R Z6580 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2488,(R Z7807 u104 104),Z2488,Z2488⟩,Z3378⟩,⟨⟨(R u74 Z703 74),(R Z5412 u56 56),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1580 91),Z6833,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2781,Z3690⟩,⟨⟨(R u27 Z941 27),(R Z5775 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z7013 u104 104),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u57 Z2956 57),(R Z4735 u8 8)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4948 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1238,(R Z6264 u104 104),Z1238,Z1238⟩,⟨Z2370,(R Z7662 u104 104),Z2370,Z2370⟩,Z3264⟩,⟨⟨(R u27 Z518 27),(R Z5214 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),(R Z6624 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2585,Z3495⟩,⟨⟨(R u71 Z765 71),(R Z5453 u22 22),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u16 Z1626 16),Z6869,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R Z2827 u56 56),Z3743⟩,⟨⟨Z1003,(R Z5869 u56 56),Z1003,Z1003⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z7334 u99 99),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R Z3075 u44 44),(R (R Z4775 u8 8) u106 106)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5085,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6450,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2401,(R Z7704 u99 99),Z2401,Z2401⟩,Z3297⟩,⟨⟨(R u74 Z593 74),(R Z5316 u22 22),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1504,(R Z6723 u104 104),Z1504,Z1504⟩,(R u52 Z2655 52),Z3566⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5481 u22 22),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u98 Z1750 98),Z6947,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2889,Z3814⟩,⟨⟨(R Z1039 u116 116),(R Z5996 u99 99),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2181,(R Z7374 u104 104),Z2181,Z2181⟩,(R u121 Z3149 121),(R (R Z4800 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5120,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1355,(R Z6498 u99 99),Z1355,Z1355⟩,⟨Z2437,(R (R Z7773 u99 99) u104 104),Z2437,Z2437⟩,Z3316⟩,⟨⟨(R Z665 u69 69),Z5371,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1540,(R Z6797 u99 99),Z1540,Z1540⟩,(R u37 (R u21 Z2716 21) 37),Z3615⟩,⟨⟨Z910,(R Z5506 u22 22),Z910,Z910⟩,⟨(R u108 (R u98 Z1859 98) 108),Z6981,(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,(R u121 Z2935 121),Z3861⟩,⟨⟨Z1140,Z6046,Z1140,Z1140⟩,⟨(R u108 (R Z2270 u106 106) 108),Z7516,(R u108 (R Z2270 u106 106) 108),(R u108 (R Z2270 u106 106) 108)⟩,Z3192,(R (R Z4829 u8 8) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R Z4879 u8 8) u56 56),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1201,Z6092,Z1201,Z1201⟩,⟨(R u101 Z2320 101),(R Z7634 u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3234⟩,⟨⟨(R u65 Z447 65),Z5178,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1398 27),(R Z6592 u99 99),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2523 121),(R Z7815 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3443⟩,⟨⟨Z707,(R (R Z5427 u22 22) u56 56),Z707,Z707⟩,⟨(R u91 Z1591 91),Z6838,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2790,Z3696⟩,⟨⟨(R u91 Z971 91),(R Z5783 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1958,Z7024,Z1958,Z1958⟩,(R u121 Z2977 121),(R (R Z4753 u8 8) u22 22)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5069 u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1244,Z6356,Z1244,Z1244⟩,⟨(R Z2378 u106 106),Z7673,(R Z2378 u106 106),(R Z2378 u106 106)⟩,Z3271⟩,⟨⟨(R u91 Z546 91),(R Z5221 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u21 Z1455 21),Z6668,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2594,Z3521⟩,⟨⟨(R Z773 u80 80),(R Z5465 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1641,Z6876,Z1641,Z1641⟩,Z2836,Z3750⟩,⟨⟨(R u52 Z1008 52),Z5968,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u57 Z2067 57),(R Z7344 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3106 57),(R (R Z4784 u8 8) u22 22)⟩⟩,⟨⟨⟨Z247,(R Z5091 u22 22),Z247,Z247⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6462 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2414,(R Z7710 u104 104),Z2414,Z2414⟩,Z3302⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z5321 u22 22),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1512,Z6729,Z1512,Z1512⟩,(R u52 Z2662 52),Z3575⟩,⟨⟨(R u65 Z859 65),(R (R Z5490 u22 22) u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),Z6953,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106)⟩,(R (R Z2908 u104 104) u116 116),Z3820⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z6000 u104 104),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u108 Z2200 108),Z7385,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3166,(R (R Z4805 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),(R Z5134 u56 56),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u91 Z1380 91),(R Z6503 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u16 Z2444 16),(R Z7784 u99 99),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3339⟩,⟨⟨Z671,Z5379,Z671,Z671⟩,⟨Z1547,Z6803,Z1547,Z1547⟩,(R u101 Z2732 101),Z3642⟩,⟨⟨Z916,Z5606,Z916,Z916⟩,⟨(R u37 Z1883 37),Z6987,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2941 121),Z3873⟩,⟨⟨(R Z1145 u85 85),Z6056,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 (R Z2275 u106 106) 108),Z7521,(R u108 (R Z2275 u106 106) 108),(R u108 (R Z2275 u106 106) 108)⟩,Z3199,(R Z4836 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4852 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1150 21),(R Z6067 u99 99),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z2285 37),(R Z7537 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3205⟩,⟨⟨(R u71 Z382 71),Z5151,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1385 91),Z6521,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u16 Z2455 16),(R Z7790 u99 99),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3355⟩,⟨⟨Z680,(R Z5399 u56 56),Z680,Z680⟩,⟨Z1552,Z6823,Z1552,Z1552⟩,Z2753,Z3661⟩,⟨⟨Z927,Z5732,Z927,Z927⟩,⟨(R u101 Z1892 101),(R Z7003 u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2947 57),Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4888 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z6237,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨Z2341,(R (R Z7652 u99 99) u104 104),Z2341,Z2341⟩,Z3252⟩,⟨⟨(R u74 Z497 74),(R Z5187 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1421 91),(R Z6608 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 Z2542 52),Z3470⟩,⟨⟨(R Z721 u80 80),(R Z5443 u22 22),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1603,(R Z6854 u99 99),Z1603,Z1603⟩,Z2801,Z3715⟩,⟨⟨(R u91 Z982 91),(R Z5848 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1970 37),Z7034,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4762 u8 8)⟩⟩,⟨⟨⟨Z174,Z5077,Z174,Z174⟩,⟨Z1250,(R Z6370 u104 104),Z1250,Z1250⟩,⟨Z2387,Z7686,Z2387,Z2387⟩,(R Z3285 u56 56)⟩,⟨⟨(R u91 Z557 91),(R (R Z5281 u56 56) u106 106),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1494 u85 85),Z6704,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R Z2641 u99 99) u116 116),Z3545⟩,⟨⟨(R u16 Z789 16),(R Z5472 u22 22),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1655 u80 80),(R Z6923 u99 99),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2853,Z3763⟩,⟨⟨Z1026,Z5983,Z1026,Z1026⟩,⟨(R (R Z2112 u97 97) u106 106),(R (R Z7362 u99 99) u104 104),(R (R Z2112 u97 97) u106 106),(R (R Z2112 u97 97) u106 106)⟩,(R u121 Z3132 121),(R (R Z4790 u8 8) u106 106)⟩⟩,⟨⟨⟨Z287,(R (R Z5098 u22 22) u56 56),Z287,Z287⟩,⟨Z1344,Z6481,Z1344,Z1344⟩,⟨Z2429,Z7724,Z2429,Z2429⟩,Z3308⟩,⟨⟨Z628,Z5341,Z628,Z628⟩,⟨(R Z1526 u22 22),(R Z6770 u99 99),(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R (R u52 Z2672 52) u56 56),Z3596⟩,⟨⟨Z898,(R (R Z5495 u22 22) u56 56),Z898,Z898⟩,⟨Z1787,Z6971,Z1787,Z1787⟩,(R u57 Z2917 57),Z3835⟩,⟨⟨Z1133,Z6018,Z1133,Z1133⟩,⟨(R u108 Z2256 108),Z7506,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3178,(R (R Z4810 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4858 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1181,Z6077,Z1181,Z1181⟩,⟨(R u101 Z2304 101),(R Z7543 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3209⟩,⟨⟨Z406,(R (R Z5161 u56 56) u106 106),Z406,Z406⟩,⟨(R u91 Z1390 91),(R (R Z6570 u99 99) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2467 108),(R Z7803 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3373⟩,⟨⟨(R u16 Z687 16),Z5405,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1565 27),Z6828,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2778 u22 22) u38 38),Z3668⟩,⟨⟨(R Z934 u66 66),(R Z5748 u56 56),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z7008 u99 99),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u57 Z2951 57),Z3891⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4898 u8 8) u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1234,(R Z6260 u99 99),Z1234,Z1234⟩,⟨(R Z2351 u38 38),(R Z7658 u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3260⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),(R Z5204 u56 56),(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,⟨(R u91 Z1425 91),(R Z6618 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2574,Z3488⟩,⟨⟨(R u16 Z728 16),(R (R Z5450 u22 22) u56 56),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1621,(R Z6860 u104 104),Z1621,Z1621⟩,Z2805,Z3724⟩,⟨⟨(R u52 Z999 52),Z5854,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z7312 u104 104),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4766 u8 8)⟩⟩,⟨⟨⟨Z185,Z5082,Z185,Z185⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6382,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2392,(R Z7700 u99 99),Z2392,Z2392⟩,Z3294⟩,⟨⟨(R u16 Z570 16),(R Z5308 u56 56),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1500,Z6719,Z1500,Z1500⟩,(R u52 Z2649 52),Z3550⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z5478 u22 22) u106 106),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6929,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2857,Z3810⟩,⟨⟨Z1036,Z5987,Z1036,Z1036⟩,⟨(R (R (R Z2141 u10 10) u34 34) u44 44),(R Z7369 u99 99),(R (R (R Z2141 u10 10) u34 34) u44 44),(R (R (R Z2141 u10 10) u34 34) u44 44)⟩,(R u121 Z3142 121),(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5111 u56 56),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u74 Z1350 74),Z6490,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2433,Z7732,Z2433,Z2433⟩,Z3313⟩,⟨⟨(R Z643 u5 5),Z5366,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1537,Z6777,Z1537,Z1537⟩,(R u37 Z2706 37),Z3603⟩,⟨⟨Z907,(R (R Z5503 u22 22) u56 56),Z907,Z907⟩,⟨Z1825,Z6977,Z1825,Z1825⟩,(R u121 Z2932 121),Z3858⟩,⟨⟨Z1137,Z6038,Z1137,Z1137⟩,⟨(R u108 Z2267 108),Z7511,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3184,(R Z4826 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4872 u8 8) u56 56) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1193 71),Z6082,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z2313 101),Z7554,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3225⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5174 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1394,(R Z6582 u99 99),Z1394,Z1394⟩,⟨(R u57 Z2499 57),(R Z7809 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3380⟩,⟨⟨(R u74 Z704 74),(R Z5413 u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1584 91),Z6834,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2783,Z3691⟩,⟨⟨(R u91 Z964 91),Z5776,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1939 101),(R Z7014 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2973 121),(R Z4738 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z5058 u22 22),Z141,Z141⟩,⟨Z1239,Z6284,Z1239,Z1239⟩,⟨Z2371,(R Z7664 u104 104),Z2371,Z2371⟩,Z3265⟩,⟨⟨(R u27 Z531 27),(R Z5215 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),(R Z6628 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u98 Z2586 98),Z3496⟩,⟨⟨Z766,(R Z5457 u22 22),Z766,Z766⟩,⟨Z1628,Z6871,Z1628,Z1628⟩,(R Z2829 u56 56),Z3746⟩,⟨⟨(R u52 Z1004 52),Z5954,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z7335 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u108 Z3090 108),(R Z4776 u8 8)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5086,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6458 u99 99),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2404,(R Z7706 u104 104),Z2404,Z2404⟩,Z3298⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z5317 u22 22),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1506,Z6725,Z1506,Z1506⟩,(R u52 Z2656 52),Z3570⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z5485 u22 22),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z6948,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,Z2894,Z3816⟩,⟨⟨(R Z1040 u116 116),(R Z5997 u104 104),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z2191 u44 44),(R Z7375 u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u121 Z3150 121),(R (R Z4801 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u71 Z333 71),Z5125,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u27 Z1377 27),(R Z6500 u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2438,(R (R Z7774 u99 99) u104 104),Z2438,Z2438⟩,Z3317⟩,⟨⟨(R Z666 u69 69),Z5376,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1541,(R Z6798 u104 104),Z1541,Z1541⟩,(R u37 (R u21 Z2719 21) 37),Z3616⟩,⟨⟨Z911,(R Z5507 u22 22),Z911,Z911⟩,⟨(R u37 Z1879 37),(R Z6983 u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2936 121),Z3864⟩,⟨⟨Z1141,Z6047,Z1141,Z1141⟩,⟨(R u108 (R Z2271 u106 106) 108),Z7517,(R u108 (R Z2271 u106 106) 108),(R u108 (R Z2271 u106 106) 108)⟩,Z3194,(R Z4831 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4882 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1206,Z6094,Z1206,Z1206⟩,⟨(R u101 Z2322 101),(R Z7635 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3239⟩,⟨⟨(R u65 Z450 65),(R Z5179 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),(R Z6594 u99 99),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2525 121),(R Z7816 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3446⟩,⟨⟨(R u74 Z714 74),(R Z5431 u22 22),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1592 91),(R (R Z6848 u99 99) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2792,Z3707⟩,⟨⟨(R u91 Z973 91),(R Z5799 u106 106),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1959 37),Z7025,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2979 121),(R Z4755 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5072,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1245,Z6358,Z1245,Z1245⟩,⟨Z2379,Z7675,Z2379,Z2379⟩,Z3276⟩,⟨⟨(R u91 Z548 91),Z5228,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1470,Z6670,Z1470,Z1470⟩,(R u52 Z2597 52),Z3522⟩,⟨⟨(R u16 Z781 16),(R Z5467 u22 22),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1645,Z6881,Z1645,Z1645⟩,Z2837,Z3752⟩,⟨⟨(R u52 Z1009 52),Z5974,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u57 Z2076 57),(R Z7345 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z3110 57),(R Z4786 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z5092 u22 22),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1307,(R Z6464 u104 104),Z1307,Z1307⟩,⟨Z2416,(R Z7711 u104 104),Z2416,Z2416⟩,Z3303⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z5322 u22 22),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1513,Z6730,Z1513,Z1513⟩,(R u52 Z2663 52),Z3579⟩,⟨⟨(R u65 Z866 65),(R Z5491 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),Z6954,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106)⟩,(R Z2909 u104 104),Z3823⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z6006,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u108 Z2203 108),Z7386,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3172,(R (R Z4806 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),Z5136,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u91 Z1381 91),(R Z6504 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u16 Z2445 16),(R Z7785 u99 99),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3341⟩,⟨⟨(R u16 Z673 16),(R Z5383 u106 106),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1548,Z6804,Z1548,Z1548⟩,(R u101 Z2734 101),Z3644⟩,⟨⟨Z918,Z5636,Z918,Z918⟩,⟨(R u37 Z1885 37),Z6989,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2942 121),Z3875⟩,⟨⟨(R Z1146 u85 85),Z6058,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2276,(R (R Z7531 u99 99) u104 104),Z2276,Z2276⟩,Z3200,(R Z4837 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27811 ok27811)
