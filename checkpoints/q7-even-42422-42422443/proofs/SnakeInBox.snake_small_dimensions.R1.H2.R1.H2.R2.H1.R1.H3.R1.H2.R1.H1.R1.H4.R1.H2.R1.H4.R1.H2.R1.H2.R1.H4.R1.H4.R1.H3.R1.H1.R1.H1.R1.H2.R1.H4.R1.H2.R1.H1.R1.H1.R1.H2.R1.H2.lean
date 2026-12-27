import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s33011 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 999889283538616356) (lf 57349)) (node (lf 15503515783) (lf 131953476067380) (lf 15503515783) (lf 15503515783)) (node (lf 6376005711) (lf 9150341751067296202780) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735787) (lf 122057803939910) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 92919001325703) (lf 3424633) (lf 92919001325703) (lf 92919001325703)) (node (lf 11363716797751741530148) (lf 963886877818667092) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101239449) (lf 1080981569588084776) (lf 15101239449) (lf 15101239449)) (node (lf 2023655) (lf 1062924286098538504) (lf 2023655) (lf 2023655))) (node (node (lf 14429659287) (lf 900827138058944536) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311925) (lf 1135043458626453624) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451415) (lf 1135039062526099552) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089087) (lf 129751902421006) (lf 2089087) (lf 2089087))) (node (node (lf 122606218076303) (lf 1035935127282958366) (lf 122606218076303) (lf 122606218076303)) (node (lf 680003) (lf 131953878761530) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 12617441340) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 120959433146436) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204359) (lf 3342667) (lf 990899676335702084) (lf 1204359)) (node (lf 101166412497032) (lf 1026927929907249210) (lf 101166412497032) (lf 101166412497032)) (node (lf 184724396580936) (lf 1080969474154692636) (lf 184724396580936) (lf 184724396580936)) (node (lf 17181843694) (lf 1153042462899437660) (lf 17181843694) (lf 17181843694))) (node (node (lf 7379454317793767399556) (lf 3539327) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1564839) (lf 1008923977362178134) (lf 1564839) (lf 1564839)) (node (lf 6241869907) (lf 8412580084404233699374) (lf 6241869907) (lf 6241869907)) (node (lf 8523833403) (lf 107761535320076) (lf 8523833403) (lf 8523833403))) (node (node (lf 32437539397651) (lf 1143997877564981272) (lf 32437539397651) (lf 32437539397651)) (node (lf 139101174472885) (lf 837755302262030364) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194654) (lf 16577003528) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099734106302) (lf 8117414147233648443406) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 4362313753) (lf 900827139132686376) (lf 4362313753) (lf 4362313753)) (node (lf 8412670172895966150788) (lf 1117002668415320136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912811049) (lf 15973376110) (lf 6912811049) (lf 6912811049)) (node (lf 3211535) (lf 122060555403356) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9463472261) (lf 3178845) (lf 1062970465587003462) (lf 9463472261)) (node (lf 1433647) (lf 1008913531800387648) (lf 1433647) (lf 1433647)) (node (lf 1531287650685304900) (lf 9150611967044938924060) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056371) (lf 107761266884616) (lf 2056371) (lf 2056371))) (node (node (lf 1216014782356905990) (lf 105562781081664) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 8120639513) (lf 131956428857440) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 9298059835337991585850) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 846753700457709580) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1286173) (lf 954870333855924252) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 1008893187614048286) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490653) (lf 16577036300) (lf 141302345490653) (lf 141302345490653)) (node (lf 14167680482238152835136) (lf 1152999578523009038) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 55528894275589) (lf 1134999474403246120) (lf 55528894275589) (lf 55528894275589)) (node (lf 4899512329) (lf 131956831551590) (lf 4899512329) (lf 4899512329)) (node (lf 1007723) (lf 98417297113124) (lf 1007723) (lf 1007723)) (node (lf 3293473) (lf 8191201130125690634266) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 1071986461069115472) (lf 9597689991)) (node (lf 167130062766120) (lf 963880284506996808) (lf 167130062766120) (lf 167130062766120)) (node (lf 14967038163) (lf 6862999535715749363752) (lf 14967038163) (lf 14967038163)) (node (lf 16712114405) (lf 8707601867903835865096) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731948684) (lf 136352529252472) (lf 9731948684) (lf 9731948684)) (node (lf 94905178124558541550665754) (lf 1144039659006836836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 9371909869724328706120) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067049149) (lf 1062926485121794060) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 120956816408716) (lf 878297595452440606) (lf 120956816408716) (lf 120956816408716)) (node (lf 8657575999) (lf 864786795630952494) (lf 8657575999) (lf 8657575999)) (node (lf 6778560549) (lf 806234502782550030) (lf 6778560549) (lf 6778560549)) (node (lf 141304224555201) (lf 11006509092) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15369412773) (lf 1135014320159031342) (lf 15369412773) (lf 15369412773)) (node (lf 1925327) (lf 1117024659184746520) (lf 1925327) (lf 1925327)) (node (lf 15906726117) (lf 107764152582212) (lf 15906726117) (lf 15906726117)) (node (lf 3326257) (lf 7231970443788607258660) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 9445723847825856102436) (lf 155655)) (node (lf 2751782921) (lf 1135006071473012788) (lf 2751782921) (lf 2751782921)) (node (lf 7449731143) (lf 1080959578549895196) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735759) (lf 130853897093190) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (node (lf 1098979476296319140) (lf 1026937272601968724) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950537) (lf 8486529186987256873000) (lf 16711950537) (lf 16711950537)) (node (lf 8658034745) (lf 9445732839631948070920) (lf 8658034745) (lf 8658034745))) (node (node (lf 14429708439) (lf 963877532842246168) (lf 14429708439) (lf 14429708439)) (node (lf 11658900736126696767516) (lf 1144052856904466556) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 105784551419033653416149022) (lf 9372081019704308629600) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457138711704186634616894) (lf 693632412638461966) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 855771350710796430) (lf 1116999920575774750) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 963875883037933632) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 16577495108) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 140750642741316) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3260753) (lf 1153029265336959044) (lf 1335435)) (node (lf 163834346553390) (lf 131954483085370) (lf 163834346553390) (lf 163834346553390)) (node (lf 6107619411) (lf 8412616103305648078876) (lf 6107619411) (lf 6107619411)) (node (lf 1007699) (lf 76974940848136) (lf 1007699) (lf 1007699))) (node (node (lf 1155085) (lf 83572548526104) (lf 1155085) (lf 1155085)) (node (lf 2023591) (lf 1035945575126450262) (lf 2023591) (lf 2023591)) (node (lf 6376087579) (lf 1080987067548958766) (lf 6376087579) (lf 6376087579)) (node (lf 16980599003) (lf 122055186694156) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404369013426366930962) (lf 756690508633669660) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12685058205) (lf 1008892088102420508) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 882803942382665736) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 8781532962685419290638) (lf 2105473) (lf 2105473))) (node (node (lf 1297071879068287000) (lf 963877533915988008) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 98530627489893313900199942) (lf 131955623592020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8120770601) (lf 846775146571595802) (lf 8120770601) (lf 8120770601)) (node (lf 3375385) (lf 129757271130206) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3342685) (lf 1071978764487606342) (lf 13221601413)) (node (lf 909359) (lf 1035935129564659776) (lf 909359) (lf 909359)) (node (lf 121510330785989) (lf 1135039057962696732) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056518695862450) (lf 122054918258696) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87420906365063) (lf 116561319952468) (lf 87420906365063) (lf 87420906365063)) (node (lf 16711622837) (lf 1117015865977405536) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057749) (lf 9371846814931498893376) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 8191237151226128269324) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025421) (lf 1026927927893983260) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575599) (lf 810740301567524904) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 76973800472588) (lf 6913040483) (lf 6913040483)) (node (lf 141304359002305) (lf 103364428267546) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10773348927599102173188) (lf 878300895061114926) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 647235) (lf 1135043455203901560) (lf 647235) (lf 647235)) (node (lf 16040943843) (lf 990882084149420068) (lf 16040943843) (lf 16040943843)) (node (lf 3309861) (lf 8191237158922709663770) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3260783) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 1026930679290298440) (lf 1466419) (lf 1466419)) (node (lf 15101255893) (lf 7379535391378320605224) (lf 15101255893) (lf 15101255893)) (node (lf 16980549845) (lf 846751501434454024) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403111059) (lf 139651064135806) (lf 10403111059) (lf 10403111059)) (node (lf 1126004373065261234) (lf 1117019164512288870) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218653) (lf 8486529204579442917448) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653533) (lf 8781641047976964751372) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 120958896808076) (lf 864777999202385950) (lf 120958896808076) (lf 120958896808076)) (node (lf 8657575993) (lf 131953073455150) (lf 8657575993) (lf 8657575993)) (node (lf 130307497681061) (lf 135799216062478) (lf 130307497681061) (lf 130307497681061)) (node (lf 141303419248833) (lf 130852890460196) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 2751782947) (lf 878307492533633076) (lf 2751782947) (lf 2751782947)) (node (lf 1925339) (lf 7379409283991684235292) (lf 1925339) (lf 1925339)) (node (lf 16175177957) (lf 990899676335603763) (lf 16175177957) (lf 16175177957)) (node (lf 3506485) (lf 882795692287361060) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 990895278289109052) (lf 548883)) (node (lf 466985) (lf 878307492936286266) (lf 466985) (lf 466985)) (node (lf 7449731087) (lf 1080962877084827676) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017710) (lf 122057803939920) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515699) (lf 131955623551060) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227720) (lf 9150620980841263448104) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17249018041) (lf 639588118269378572) (lf 17249018041) (lf 17249018041))) (node (node (lf 1677910025) (lf 1026927927625547800) (lf 1677910025) (lf 1677910025)) (node (lf 106115557187741) (lf 1008889889079164952) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862871) (lf 1117024664419237990) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358985919) (lf 6936714440123032567822) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 999903581552427150) (lf 1144021518340046878) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11953940559313576148996) (lf 131954281414720) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135255434215590) (lf 974928) (lf 135255434215590) (lf 135255434215590)) (node (lf 3326217) (lf 15838576710) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3391829) (lf 8781650085962545086532) (lf 1597603)) (node (lf 15906349221) (lf 1144021520219095098) (lf 15906349221) (lf 15906349221)) (node (lf 14698569875) (lf 9371846795140289593372) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 9445363544462503018504) (lf 2007267) (lf 2007267))) (node (node (lf 147336437276676) (lf 107212853870620) (lf 147336437276676) (lf 147336437276676)) (node (lf 4362543157) (lf 1135024763170685014) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 8264979113515059462196) (lf 14967087323) (lf 14967087323)) (node (lf 17114816699) (lf 6936669403027247153164) (lf 17114816699) (lf 17114816699))) (node (node (lf 120407194837147) (lf 878300893853155356) (lf 120407194837147) (lf 120407194837147)) (node (lf 9298023808194401697948) (lf 1116978479159509020) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010329681) (lf 135798813491208) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808609) (lf 999877188910628878) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1297089473536032792) (lf 1026927928699289640) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 44535120453701) (lf 1144031962760986710) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 84667764465690) (lf 1925227) (lf 1925227)) (node (lf 3162395) (lf 738675005982015514) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1153052355081388102) (lf 1543577607)) (node (lf 131404458745999) (lf 1116999922857476160) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206597) (lf 1080956280149180446) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 7231817306008113594376) (lf 8121131093) (lf 8121131093))) (node (node (lf 6420178585566483398790) (lf 125353990381668) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416524441) (lf 1144037463741677664) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861204) (lf 9150593972437638709312) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672121417788) (lf 76971183226892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6241361933) (lf 1116978478823964700) (lf 6241361933) (lf 6241361933)) (node (lf 12819325087) (lf 1026913083681701928) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 1112518859728715788) (lf 15504007331) (lf 15504007331)) (node (lf 141304358904033) (lf 120956614574106) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12148056227) (lf 1008901983371526190) (lf 12148056227) (lf 12148056227)) (node (lf 1486246157188972610) (lf 1080956279746527256) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 68726792478821) (lf 1062947929356861476) (lf 68726792478821) (lf 68726792478821)) (node (lf 3244331) (lf 990876586591436826) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061028098481635332) (lf 3359091) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 417811) (lf 131954817695811) (lf 417811) (lf 417811)) (node (lf 15101255881) (lf 1080969474959999016) (lf 15101255881) (lf 15101255881)) (node (lf 16443416757) (lf 9445615746041636225032) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 756688309610414104) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1144040762276560998) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 1080990367828721736) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664395965) (lf 84671925010446) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6375596059) (lf 954849991749959710) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231151800) (lf 837768496401563700) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307497435301) (lf 1062947927880466446) (lf 130307497435301) (lf 130307497435301)) (node (lf 9482770506746634698944) (lf 12617121852) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 6912598055) (lf 963869285632622644) (lf 6912598055) (lf 6912598055)) (node (lf 14832738501) (lf 6641584557038233780252) (lf 14832738501) (lf 14832738501)) (node (lf 15906676941) (lf 1112511166905303108) (lf 15906676941) (lf 15906676941)) (node (lf 3424567) (lf 9445615761434799013924) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 990899676335620164) (lf 1138821)) (node (lf 828755251310133384) (lf 963872584167505978) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1513262256791076936) (lf 1080966175619760156) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372022478413690945710) (lf 135805658841168) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2023609) (lf 1135023667417153620) (lf 2023609) (lf 2023609)) (node (lf 1117015867253129368) (lf 1080962878292787246) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389615723) (lf 9445372553860781031436) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416393353) (lf 131954482806808) (lf 12416393353) (lf 12416393353)) (node (lf 16980091067) (lf 711654512695427100) (lf 16980091067) (lf 16980091067)) (node (lf 140202699579551) (lf 129754385539180) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824415) (lf 8707601871202370748430) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6509813789) (lf 837761898996252712) (lf 6509813789) (lf 6509813789)) (node (lf 8412670172896167502018) (lf 1008916277358231624) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040457) (lf 16577691740) (lf 6913040457) (lf 6913040457)) (node (lf 3260685) (lf 14898937936) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 129749620490310) (lf 4630585349)) (node (lf 15839232164) (lf 954870336271843392) (lf 15839232164) (lf 15839232164)) (node (lf 64327672045637) (lf 9298167905236374257692) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023651) (lf 639585919246123016) (lf 2023651) (lf 2023651))) (node (node (lf 13758603405) (lf 107213659177000) (lf 13758603405) (lf 13758603405)) (node (lf 4362543145) (lf 1026943869671735392) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 9371846808334429126708) (lf 14967070931) (lf 14967070931)) (node (lf 2072701) (lf 6936714439023520940044) (lf 2072701) (lf 2072701))) (node (node (lf 8043492070650799079562) (lf 878307490923020316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523358271) (lf 783713206245113886) (lf 8523358271) (lf 8523358271)) (node (lf 6510321745) (lf 639588120886624268) (lf 6510321745) (lf 6510321745)) (node (lf 70926889590849) (lf 990869989521752078) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15235063971) (lf 131952670171176) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 1135030261064368224) (lf 44535120453641) (lf 44535120453641)) (node (lf 893035) (lf 1062947928685772826) (lf 893035) (lf 893035)) (node (lf 3293467) (lf 8781388854094412939290) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 1153042459476590672) (lf 2617368583)) (node (lf 130854635823246) (lf 1144021520621748288) (lf 130854635823246) (lf 130854635823246)) (node (lf 52232641372183) (lf 1080969474288910366) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 738665110377365512) (lf 8389566517) (lf 8389566517))) (node (node (lf 7600842271574514024582) (lf 16107307075) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1531963) (lf 131956697751652) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441811996) (lf 1117024661869101120) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224768221) (lf 1071933684510670860) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121506572230797) (lf 1144000076588236828) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 1134999474738790440) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 1152998479011143692) (lf 7852630117) (lf 7852630117)) (node (lf 141304224751841) (lf 140747824168986) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15369314469) (lf 1035935128356700206) (lf 15369314469) (lf 15369314469)) (node (lf 1925325) (lf 1080973871932833816) (lf 1925325) (lf 1925325)) (node (lf 1639378441399517284) (lf 103366106071100) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211569) (lf 999883785980477466) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205152083657170948) (lf 3539315) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1466515) (lf 1135017070347386952) (lf 1466515) (lf 1466515)) (node (lf 14430052505) (lf 9150485872852442087464) (lf 14430052505) (lf 14430052505)) (node (lf 974951) (lf 1062924286098456584) (lf 974951) (lf 974951))) (node (node (lf 5838725143) (lf 878304192119652376) (lf 5838725143) (lf 5838725143)) (node (lf 33539064504349) (lf 138554572365948) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1144046260170244168) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 9530032142) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6375858207) (lf 1008893187278503966) (lf 6375858207) (lf 6375858207)) (node (lf 140750441906360) (lf 1116991673299042356) (lf 140750441906360) (lf 140750441906360)) (node (lf 1062975421309026468) (lf 12013830180) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195139) (lf 130854501072956) (lf 3195139) (lf 3195139))) (node (node (lf 15503532199) (lf 1026919680415924276) (lf 15503532199) (lf 15503532199)) (node (lf 14832738445) (lf 8264898035527627112476) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291503) (lf 12013142086) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391803) (lf 1062939679261245476) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3309885) (lf 1062939679261327396) (lf 155653)) (node (lf 8486285992611741450374) (lf 131954483036212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449747535) (lf 9297915703657241051164) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090799) (lf 135804584968262) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 846777897163571364) (lf 963886881576763476) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711852233) (lf 1080987067146305576) (lf 16711852233) (lf 16711852233)) (node (lf 2023639) (lf 1152996279988125704) (lf 2023639) (lf 2023639))) (node (node (lf 10671546515) (lf 954846693215076376) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311901) (lf 1144050654123114616) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364451359) (lf 1144046261780856928) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023726687) (lf 130851414065166) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122608365592731) (lf 131951999672350) (lf 122608365592731) (lf 122608365592731)) (node (lf 1614019) (lf 1135009370343440442) (lf 1614019) (lf 1614019)) (node (lf 7449927779) (lf 13153894451) (lf 7449927779) (lf 7449927779)) (node (lf 3514795) (lf 122058944790596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3178833) (lf 999906875724660804) (lf 1335431)) (node (lf 7181131823) (lf 1035930178205564986) (lf 7181131823) (lf 7181131823)) (node (lf 5839167571) (lf 9150449837458353291292) (lf 5839167571) (lf 5839167571)) (node (lf 17181843692) (lf 1071978769118249054) (lf 17181843692) (lf 17181843692))) (node (node (lf 1155211) (lf 3211649) (lf 1155211) (lf 1155211)) (node (lf 1564823) (lf 1026938372113596502) (lf 1564823) (lf 1564823)) (node (lf 8255152219) (lf 1080969475362652206) (lf 8255152219) (lf 8255152219)) (node (lf 8255266875) (lf 9395814412) (lf 8255266875) (lf 8255266875))) (node (node (lf 10404224882845128286226) (lf 1144021517937393688) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953559197) (lf 864776900026302492) (lf 12953559197) (lf 12953559197)) (node (lf 9371954918371161129118) (lf 806229004821676040) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881521099733975230) (lf 882783596988366862) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6509797401) (lf 954855489308098600) (lf 6509797401) (lf 6509797401)) (node (lf 56630687899719) (lf 1135017066924834888) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121000009) (lf 17181335680) (lf 8121000009) (lf 8121000009)) (node (lf 3244303) (lf 129757136912476) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3195229) (lf 1071977664975962182) (lf 11074084997)) (node (lf 385063) (lf 1026926277485690944) (lf 385063) (lf 385063)) (node (lf 1531287651155091524) (lf 9371972895929856196636) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1859795) (lf 9127378952) (lf 1859795) (lf 1859795))) (node (node (lf 1216014783430647814) (lf 107215269789760) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12953526453) (lf 131956428505155) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 9371846811632964010042) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492541) (lf 8117414146134136815628) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1946378253) (lf 963877533110681628) (lf 1946378253) (lf 1946378253)) (node (lf 8523341871) (lf 131951999713310) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 882782497342382092) (lf 17248821471) (lf 17248821471)) (node (lf 14167680481138641207360) (lf 8191345238716696985614) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 10773348927599102173218) (lf 1135014319756378152) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5436416009) (lf 136355549151352) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 135800692457508) (lf 16040960235) (lf 16040960235)) (node (lf 3326241) (lf 882790194058133530) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10134560903) (lf 3162479) (lf 1153051255569743952) (lf 10134560903)) (node (lf 20401471528) (lf 1008916277022687304) (lf 20401471528) (lf 20401471528)) (node (lf 14430134423) (lf 7084360464600666636328) (lf 14430134423) (lf 14430134423)) (node (lf 16712114389) (lf 8781388844198808289288) (lf 16712114389) (lf 16712114389))) (node (node (lf 9731948680) (lf 138548129915004) (lf 9731948680) (lf 9731948680)) (node (lf 105016045559963) (lf 1144039662764933220) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218709) (lf 8486511190180933402696) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719085) (lf 1071933684510752780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 120958896808090) (lf 810734803673841694) (lf 120958896808090) (lf 120958896808090)) (node (lf 532541) (lf 1008901983707070510) (lf 532541) (lf 532541)) (node (lf 59930162274341) (lf 846775145766289422) (lf 59930162274341) (lf 59930162274341)) (node (lf 141303956250849) (lf 120957285662756) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15369281669) (lf 1144021519413788718) (lf 15369281669) (lf 15369281669)) (node (lf 1695883) (lf 1144046256949018648) (lf 1695883) (lf 1695883)) (node (lf 16980484331) (lf 135802839941188) (lf 16980484331) (lf 16980484331)) (node (lf 3375413) (lf 846766894597242916) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286727) (lf 3227973) (lf 882808885755805756) (lf 286727)) (node (lf 2751766537) (lf 1144013270727770164) (lf 2751766537) (lf 2751766537)) (node (lf 5302181903) (lf 6862999529118679597084) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735727) (lf 140749501890630) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (node (lf 1098981675319574692) (lf 1026937276360065108) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101141145) (lf 1080989266169593896) (lf 15101141145) (lf 15101141145)) (node (lf 13872528070710259515448) (lf 78074720927756) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 1008889888743620632) (lf 14429642887) (lf 14429642887)) (node (lf 11658900736126696718364) (lf 702645114417414168) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 105785658228184424664121374) (lf 1080990369707769956) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711701987074490430) (lf 693632413309550606) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 999886538786652302) (lf 1134993976845107230) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 55531042054213) (lf 1008911879311720512) (lf 55531042054213) (lf 55531042054213)) (node (lf 6912794663) (lf 1466438) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 655430) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3293521) (lf 8191345268403510935620) (lf 1597579)) (node (lf 163834346553378) (lf 1116994971498381370) (lf 163834346553378) (lf 163834346553378)) (node (lf 14430150867) (lf 1080973872201269276) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 630578719320277000) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 147336437276676) (lf 107212585435160) (lf 147336437276676) (lf 147336437276676)) (node (lf 2023575) (lf 131955757768790) (lf 2023575) (lf 2023575)) (node (lf 6107586587) (lf 1135039059170656302) (lf 6107586587) (lf 6107586587)) (node (lf 16980598971) (lf 129751768203276) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404369013426501148690) (lf 878294296783290396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16980091061) (lf 1026906486611935260) (lf 16980091061) (lf 16980091061)) (node (lf 53332690051153) (lf 98415418064904) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841401) (lf 9445615749340171108366) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1297089471254331416) (lf 1008898684836642856) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 98531217785703672605851654) (lf 1135023663994601556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621351947657871400) (lf 882803943590625306) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3408153) (lf 130856782774366) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3162463) (lf 1153043558988234822) (lf 13221798021)) (node (lf 7449468943) (lf 131954281373760) (lf 7449468943) (lf 7449468943)) (node (lf 14832804037) (lf 9298275991627431346204) (lf 14832804037) (lf 14832804037)) (node (lf 2007157) (lf 129751499767816) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387271) (lf 117660831580246) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953526441) (lf 1135030260728823904) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767837) (lf 8412724209487914467392) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 8707745985290935238668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237069837) (lf 1035935127148740636) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575583) (lf 837761899331797032) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 135799081844748) (lf 7181475939) (lf 7181475939)) (node (lf 141304358969585) (lf 107762474844186) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11342749859) (lf 878307492130979886) (lf 11342749859) (lf 11342749859)) (node (lf 745551) (lf 1144050654458658936) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 990890335318802468) (lf 16846282987) (lf 16846282987)) (node (lf 3326245) (lf 8707745992987516633114) (lf 3326245) (lf 3326245)))) (node (node (node (lf 747680011046158471) (lf 3285391) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 434227) (lf 1035937874786959432) (lf 434227) (lf 434227)) (node (lf 14430150857) (lf 7379562412976084877352) (lf 14430150857) (lf 14430150857)) (node (lf 16980549813) (lf 882780298453483528) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 702645114081869848) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 1135033559263707238) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 1080989268317077576) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653501) (lf 8781650055176219508748) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302559) (lf 878307491057238046) (lf 1302559) (lf 1302559)) (node (lf 1056833) (lf 1116988374764159022) (lf 1056833) (lf 1056833)) (node (lf 125909316706469) (lf 98415820800014) (lf 125909316706469) (lf 125909316706469)) (node (lf 9482770506747171700960) (lf 140748495257636) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 3154452519) (lf 900818890849321012) (lf 3154452519) (lf 3154452519)) (node (lf 1794187) (lf 8412426952121298173980) (lf 1794187) (lf 1794187)) (node (lf 16980517101) (lf 990899682174271556) (lf 16980517101) (lf 16980517101)) (node (lf 3522869) (lf 8117450188125295378468) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548899) (lf 3227975) (lf 1071960072789737532) (lf 548899)) (node (lf 335881) (lf 900822189384204346) (lf 335881) (lf 335881)) (node (lf 16040845519) (lf 9297969746852769595420) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 122053777408080) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (node (lf 1564857) (lf 131955624009812) (lf 1564857) (lf 1564857)) (node (lf 1008923978503880856) (lf 1117024660258488360) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1153058410315284664) (lf 8190993956846249820172) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3825410057) (lf 1035911486507892760) (lf 3825410057) (lf 3825410057)) (node (lf 139101174472891) (lf 131951597060120) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025162911) (lf 1135043461646352504) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358887647) (lf 7231862345302922264590) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8191210140077751713934) (lf 783718703467708456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565910645915652) (lf 1116998270368809024) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135255904018598) (lf 2023504) (lf 135255904018598) (lf 135255904018598)) (node (lf 3178765) (lf 15972810822) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 9445795923012080205892) (lf 7158066364012550996100)) (node (lf 15906152589) (lf 900825487919087680) (lf 15906152589) (lf 15906152589)) (node (lf 8043744303020015894674) (lf 8412724189696705167388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 78074452492296) (lf 2007251) (lf 2007251))) (node (node (lf 9731940485) (lf 86871083409438) (lf 9731940485) (lf 9731940485)) (node (lf 3825639465) (lf 1135024766928781398) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 8265006135112823734324) (lf 14832853203) (lf 14832853203)) (node (lf 16846250171) (lf 693631313126834188) (lf 16846250171) (lf 16846250171))) (node (node (lf 102815008776339) (lf 837755301926486044) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362592315) (lf 1134992877669023772) (lf 4362592315) (lf 4362592315)) (node (lf 6510338129) (lf 1062947927477813256) (lf 6510338129) (lf 6510338129)) (node (lf 70927023808577) (lf 1062927584633339918) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1335331) (lf 1035920282600914984) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 1026943870007279712) (lf 4899528773) (lf 4899528773)) (node (lf 7449976939) (lf 98416626106394) (lf 7449976939) (lf 7449976939)) (node (lf 3195163) (lf 738675006653104154) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2617319431) (lf 3539301) (lf 999920069864292432) (lf 2617319431)) (node (lf 104465350049934) (lf 1135012668542779456) (lf 104465350049934) (lf 104465350049934)) (node (lf 1098999269653364932) (lf 6862972508620426952734) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131061) (lf 693629114103578632) (lf 8121131061) (lf 8121131061))) (node (node (lf 7600770206283894702214) (lf 125357412974692) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622825) (lf 1035953271707844708) (lf 16711622825) (lf 16711622825)) (node (lf 12839366271999406669852) (lf 9298167925027583557696) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852565098911132447113276) (lf 990868890010042380) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6241624093) (lf 1116999920441557020) (lf 6241624093) (lf 6241624093)) (node (lf 17114325179) (lf 1035920282936459304) (lf 17114325179) (lf 17114325179)) (node (lf 8634112179769926238370) (lf 1071933684510515212) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358904001) (lf 122056126218266) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15369281699) (lf 1008913530592428078) (lf 15369281699) (lf 15369281699)) (node (lf 1695949) (lf 1080959578281459736) (lf 1695949) (lf 1695949)) (node (lf 1639378441399517284) (lf 1153019921904435236) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309867) (lf 999883785980395546) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205143286557491204) (lf 3391859) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1482931) (lf 131954818703432) (lf 1482931) (lf 1482931)) (node (lf 16711950551) (lf 8412616109902717845544) (lf 16711950551) (lf 16711950551)) (node (lf 9298276040562678857908) (lf 74772159971336) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2080579607) (lf 878294296514854936) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026805) (lf 136355549110392) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811278492) (lf 9150620998433449492552) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104127525053) (lf 90169483231246) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2080563215) (lf 954870333990141982) (lf 2080563215) (lf 2080563215)) (node (lf 1153027620231151800) (lf 864790094165835828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 134705543946405) (lf 1071955127135223822) (lf 134705543946405) (lf 134705543946405)) (node (lf 9482770504547611443392) (lf 120958896275516) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 11342766243) (lf 963877534721294388) (lf 11342766243) (lf 11342766243)) (node (lf 15906480325) (lf 6862945485923151052828) (lf 15906480325) (lf 15906480325)) (node (lf 16980484301) (lf 1062957276212330564) (lf 16980484301) (lf 16980484301)) (node (lf 3506487) (lf 90165322760228) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 999906875724578884) (lf 1204357)) (node (lf 101166412513444) (lf 963877535123947578) (lf 101166412513444) (lf 101166412513444)) (node (lf 1513262256791076936) (lf 9297996768450533867548) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303419363565) (lf 140754065293392) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1564851) (lf 1144030862913814612) (lf 1564851) (lf 1564851)) (node (lf 1117015867118911640) (lf 7084387489496965791790) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389615707) (lf 84671790792716) (lf 8389615707) (lf 8389615707))) (node (node (lf 101165338640520) (lf 1116999920173121560) (lf 101165338640520) (lf 101165338640520)) (node (lf 139100906021021) (lf 756690508969213980) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699514015) (lf 806222407751811080) (lf 140202699514015) (lf 140202699514015)) (node (lf 140204578824383) (lf 8781388847497343172622) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 4362330137) (lf 864783496760524840) (lf 4362330137) (lf 4362330137)) (node (lf 7822338331541218279556) (lf 1026930675867746376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040425) (lf 15839158380) (lf 6913040425) (lf 6913040425)) (node (lf 3293453) (lf 15838576720) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 130849266335814) (lf 2483134469)) (node (lf 15839035532) (lf 963875882702389312) (lf 15839035532) (lf 15839035532)) (node (lf 12544308438262509879364) (lf 9371954881531346681884) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023603) (lf 84671522357256) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 107214061830190) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362543129) (lf 1026943873429831776) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 9298167918430513791028) (lf 16846151899) (lf 16846151899)) (node (lf 70926889607261) (lf 738667309400621068) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 8043618172539944263818) (lf 900805696709787676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341807) (lf 837756401773658142) (lf 4228341807) (lf 4228341807)) (node (lf 8657838173) (lf 1112467182681440268) (lf 8657838173) (lf 8657838173)) (node (lf 70926889394241) (lf 999877188910710798) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1017911383462019235) (lf 131954482937896) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4899528713) (lf 1144037460319125600) (lf 4899528713) (lf 4899528713)) (node (lf 8255299691) (lf 846775147242684452) (lf 8255299691) (lf 8255299691)) (node (lf 3326235) (lf 7231970438291049119770) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 1062971565098647632) (lf 4764852231)) (node (lf 1071961176664227982) (lf 954873081494143048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 9371846796239801221150) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852564565) (lf 738665111048454152) (lf 7852564565) (lf 7852564565))) (node (node (lf 79724190736521) (lf 16107724944) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124059) (lf 1117018065000661092) (lf 4094124059) (lf 4094124059)) (node (lf 139103322218715) (lf 1135039060378615872) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224768189) (lf 1152998479011299340) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121508719730843) (lf 1144021518205829148) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581121) (lf 1144006673993547816) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1153019920293822476) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751809) (lf 103365099356196) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125906229469349) (lf 131953073414190) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679499) (lf 9371846792941266337816) (lf 1679499) (lf 1679499)) (node (lf 200119438647396) (lf 135802303070268) (lf 200119438647396) (lf 200119438647396)) (node (lf 3244337) (lf 1062934181703188506) (lf 3244337) (lf 3244337)))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (node (lf 1482805) (lf 1144024265844047944) (lf 1482805) (lf 1482805)) (node (lf 16711868569) (lf 9298059825442386935848) (lf 16711868569) (lf 16711868569)) (node (lf 974935) (lf 1071931485487415304) (lf 974935) (lf 974935))) (node (node (lf 10268893331) (lf 864774700667502616) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860085) (lf 138554572824700) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 9372081006510169096264) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513899808129212) (lf 9530114062) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52228882915343) (lf 1008913529518686238) (lf 52228882915343) (lf 52228882915343)) (node (lf 1597507) (lf 1135006071808557108) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 16577232932) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227907) (lf 140750105870396) (lf 3227907) (lf 3227907))) (node (node (lf 11745419427) (lf 1026927929504596020) (lf 11745419427) (lf 11745419427)) (node (lf 15906480269) (lf 8412471988117571960860) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538450182222) (lf 16576544838) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3440955) (lf 1071946878650204196) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 1071946878650286116) (lf 286725)) (node (lf 1384489) (lf 1116991672963498036) (lf 1384489) (lf 1384489)) (node (lf 5436465167) (lf 7084333436405832597532) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735783) (lf 129754385449030) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 110512261111943) (lf 3506553) (lf 110512261111943) (lf 110512261111943)) (node (lf 9002857885867424759972) (lf 1008922874092453972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295834777) (lf 9298167911833444024360) (lf 14295834777) (lf 14295834777)) (node (lf 2039929) (lf 8191345235418162102280) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 954870333587488792) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 1144050657881211000) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 9298276029010826690656) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634747998) (lf 6051225688587089690638) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 122606218043535) (lf 131954482855966) (lf 122606218043535) (lf 122606218043535)) (node (lf 1728707) (lf 900825488254632000) (lf 1728707) (lf 1728707)) (node (lf 6913024071) (lf 13154803780) (lf 6913024071) (lf 6913024071)) (node (lf 3547567) (lf 129755526299716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3211601) (lf 1062957271447371844) (lf 1597575)) (node (lf 163831125229602) (lf 1035935129162006586) (lf 163831125229602) (lf 163831125229602)) (node (lf 6107603027) (lf 9298023790048298139676) (lf 6107603027) (lf 6107603027)) (node (lf 1007733) (lf 1153051258992459884) (lf 1007733) (lf 1007733))) (node (node (lf 1171595) (lf 3277185) (lf 1171595) (lf 1171595)) (node (lf 2023615) (lf 1026938375871692886) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 9371846805035894243374) (lf 6241869851) (lf 6241869851)) (node (lf 17114833147) (lf 9395896332) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404368998033204142098) (lf 711654512359882780) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16980123837) (lf 900805697045331996) (lf 16980123837) (lf 16980123837)) (node (lf 9371954918370892693662) (lf 806234502379896840) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881518900173848766) (lf 882783597659455502) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6510092317) (lf 954870334661230632) (lf 6510092317) (lf 6510092317)) (node (lf 56630687883271) (lf 1144024266179592264) (lf 56630687883271) (lf 56630687883271)) (node (lf 8120999977) (lf 738675004706947098) (lf 8120999977) (lf 8120999977)) (node (lf 3293455) (lf 130856648556636) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3277149) (lf 1153042459476590662) (lf 13221568645)) (node (lf 516143) (lf 1026927930309902400) (lf 516143) (lf 516143)) (node (lf 14832804051) (lf 9150620974244193681436) (lf 14832804051) (lf 14832804051)) (node (lf 1859763) (lf 9127460872) (lf 1859763) (lf 1859763))) (node (node (lf 1216014783430770703) (lf 109960827592776) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622761) (lf 131956429316192) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 9298167921729048674362) (lf 1810525) (lf 1810525)) (node (lf 70926889361469) (lf 882782497476739084) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 4093878299) (lf 1008892087766876188) (lf 4093878299) (lf 4093878299)) (node (lf 8523341855) (lf 1144001176435408926) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 882782500765073420) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002361) (lf 8781713106670514438158) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10773348921001831055364) (lf 1144006673658003496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490495625) (lf 138554572406908) (lf 13490495625) (lf 13490495625)) (node (lf 15906726115) (lf 90165322604580) (lf 15906726115) (lf 15906726115)) (node (lf 3195173) (lf 882790194729222170) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3211631) (lf 8781650099156684619868) (lf 11208302727)) (node (lf 20401618990) (lf 1008916280780783688) (lf 20401618990) (lf 20401618990)) (node (lf 14967038103) (lf 7379508369780556333096) (lf 14967038103) (lf 14967038103)) (node (lf 16712114357) (lf 9445471630853560107016) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731932296) (lf 138551552508028) (lf 9731932296) (lf 9731932296)) (node (lf 138001394393243) (lf 131956831510630) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890928797) (lf 1080987069293789256) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719069) (lf 1152998479011381260) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990895282651873420) (lf 837756401438113822) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8657575997) (lf 1026916382216585262) (lf 8657575997) (lf 8657575997)) (node (lf 107598678076771388835266596) (lf 882803942785318926) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141303956250817) (lf 122056797306916) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 8412526037914533249156) (lf 878304193998700596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794243) (lf 6420178592157042720796) (lf 1794243) (lf 1794243)) (node (lf 139104396091621) (lf 107764152664132) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391797) (lf 8117414159328276348964) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3293509) (lf 8117450201319434911804) (lf 548871)) (node (lf 335909) (lf 1144021519816441908) (lf 335909) (lf 335909)) (node (lf 7449862223) (lf 7084360458003596869660) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 140754065293382) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 92919001325701) (lf 3375485) (lf 92919001325701) (lf 92919001325701)) (node (lf 516119) (lf 1035944471856726100) (lf 516119) (lf 516119)) (node (lf 16711950489) (lf 9150611973642008690728) (lf 16711950489) (lf 16711950489)) (node (lf 17249018101) (lf 7231763265011608305676) (lf 17249018101) (lf 17249018101))) (node (node (lf 7895918115861830975622) (lf 1008913529116033048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557187765) (lf 837753103238774808) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862875) (lf 9150621013826612281444) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358985967) (lf 8707556835206096961550) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 999903581552459926) (lf 1135014319085289502) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953940565910847266882) (lf 1026926277821235264) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 135255904018658) (lf 655411) (lf 135255904018658) (lf 135255904018658)) (node (lf 3227913) (lf 14764703814) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3342673) (lf 8707854102468317904964) (lf 1335443)) (node (lf 1342130966965370914) (lf 1116999922454822970) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14295916691) (lf 9150485866255372320796) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 630578719991365640) (lf 2023669) (lf 2023669))) (node (node (lf 17985282052) (lf 85771571781660) (lf 17985282052) (lf 17985282052)) (node (lf 9076653869361316282518) (lf 131955758227542) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255135771) (lf 1144046258425413678) (lf 8255135771) (lf 8255135771)) (node (lf 17114816747) (lf 130851279847436) (lf 17114816747) (lf 17114816747))) (node (node (lf 87421711769747) (lf 783712106397941788) (lf 87421711769747) (lf 87421711769747)) (node (lf 139100905971869) (lf 1035913685866692636) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329693) (lf 135798813409288) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841377) (lf 78070694854670) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1297089473536049180) (lf 1008913530189774888) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 98531217821732469624815622) (lf 1008923973939626070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621361843396739112) (lf 98416626024474) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3490073) (lf 130857722298476) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3211615) (lf 1071986461069115462) (lf 1105927)) (node (lf 7449468943) (lf 131954483134528) (lf 7449468943) (lf 7449468943)) (node (lf 16443482325) (lf 9372062967922403770396) (lf 16443482325) (lf 16443482325)) (node (lf 8389599349) (lf 130851011411976) (lf 8389599349) (lf 8389599349))) (node (node (lf 96217938927759) (lf 123154967126112) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953526425) (lf 1135030264486920288) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057693) (lf 8486511185782886891584) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 8781532961585907662860) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569883) (lf 131951865454620) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114341567) (lf 864783497096069160) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 98415686582284) (lf 15504023779) (lf 15504023779)) (node (lf 141304358969569) (lf 10335338522) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 99517145063587) (lf 900827139535339566) (lf 99517145063587) (lf 99517145063587)) (node (lf 876623) (lf 1144052853481914492) (lf 876623) (lf 876623)) (node (lf 1126030764565946594) (lf 999897534573559844) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3162411) (lf 8781532969282489057306) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 483379) (lf 1035937878545055816) (lf 483379) (lf 483379)) (node (lf 16711868629) (lf 8265006128515753967656) (lf 16711868629) (lf 16711868629)) (node (lf 16443547861) (lf 882780299124572168) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161240211) (lf 878287699444989976) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486450842) (lf 1135033563021803622) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811344076) (lf 9150611991234194735176) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224522429) (lf 8781713105571002810380) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2080595991) (lf 900806796221415454) (lf 2080595991) (lf 2080595991)) (node (lf 141300197728441) (lf 1135002773273673774) (lf 141300197728441) (lf 141300197728441)) (node (lf 134706081079493) (lf 990890333842407438) (lf 134706081079493) (lf 134706081079493)) (node (lf 9482770506747171700928) (lf 107764756545596) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 6912548903) (lf 900827139937992756) (lf 6912548903) (lf 6912548903)) (node (lf 1925259) (lf 1080950782456741916) (lf 1925259) (lf 1925259)) (node (lf 16175177933) (lf 1112510067393658948) (lf 16175177933) (lf 16175177933)) (node (lf 3359031) (lf 8191237164420267802660) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 9518817198302440767492) (lf 3293511) (lf 8781641074365243818044) (lf 9518817198302440767492)) (node (lf 92919941079177) (lf 900827140340645946) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972559) (lf 7084387479601361141788) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762365821102) (lf 135804584968272) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515687) (lf 1117009268907638868) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227672) (lf 1144046258022760488) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2056315) (lf 8707502790911056789516) (lf 2056315) (lf 2056315))) (node (node (lf 1261038683667218440) (lf 1035935126880305176) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12685107381) (lf 1116976280136253464) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862815) (lf 1144050660901109880) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887615) (lf 738668408912248846) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2080612377) (lf 810740301231980584) (lf 2080612377) (lf 2080612377)) (node (lf 125907840344261) (lf 1135012668878323776) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846502) (lf 14764703795) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195149) (lf 17180917830) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3539285) (lf 120952453726278) (lf 872488965)) (node (lf 15906349197) (lf 900827140743299136) (lf 15906349197) (lf 15906349197)) (node (lf 1744981) (lf 1080987066340999196) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 6051171642093026263048) (lf 2007219) (lf 2007219))) (node (node (lf 10537279629) (lf 107212988088350) (lf 10537279629) (lf 10537279629)) (node (lf 3825639449) (lf 1144031962425442390) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 1080969475765305396) (lf 16846135515) (lf 16846135515)) (node (lf 16846119099) (lf 693631313797922828) (lf 16846119099) (lf 16846119099))) (node (node (lf 120409073901723) (lf 878304192388087836) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592303) (lf 1144000076923781148) (lf 4362592303) (lf 4362592303)) (node (lf 8657838175) (lf 639588116323221516) (lf 8657838175) (lf 8657838175)) (node (lf 70927023611969) (lf 1071934784022298638) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 303139) (lf 1035935127954047016) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 131956428898400) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742819) (lf 84670381948954) (lf 7315742819) (lf 7315742819)) (node (lf 3244315) (lf 8191093043734633545754) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 1062970465587003472) (lf 4764803079)) (node (lf 130854635823270) (lf 1135014321366990912) (lf 130854635823270) (lf 130854635823270)) (node (lf 1761367) (lf 7084360459103108497438) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 693629114774667272) (lf 8389566565) (lf 8389566565))) (node (node (lf 7600842263877932630150) (lf 126456924602470) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622809) (lf 131956697292900) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861148) (lf 9371954901322555981888) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792886373586534460) (lf 999876089399001100) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569869) (lf 1134992877333479452) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819226783) (lf 131952670801960) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1071933685114978316) (lf 1876069) (lf 1876069)) (node (lf 141304358772929) (lf 129752707727386) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12148088997) (lf 1026927929101942830) (lf 12148088997) (lf 12148088997)) (node (lf 1679555) (lf 9150395792063801491480) (lf 1679555) (lf 1679555)) (node (lf 200118431989860) (lf 882808893070671932) (lf 200118431989860) (lf 200118431989860)) (node (lf 3326251) (lf 1062934181703106586) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740205152082650513412) (lf 3424627) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1532083) (lf 1117002671837872200) (lf 1532083) (lf 1532083)) (node (lf 15101255833) (lf 8486403086197690269736) (lf 15101255833) (lf 15101255833)) (node (lf 991351) (lf 990866690986786824) (lf 991351) (lf 991351))) (node (node (lf 5838675991) (lf 878297595049787416) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 136355548954691) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298154428528259072156) (lf 9371981927318366765128) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345131228) (lf 103363622961166) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4228112399) (lf 963857191004717086) (lf 4228112399) (lf 4228112399)) (node (lf 140750441922748) (lf 900818891184865332) (lf 140750441922748) (lf 140750441922748)) (node (lf 1099008066820260036) (lf 1153019920428040206) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482761497348356702400) (lf 122058407919676) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 11745435815) (lf 1008905281906409524) (lf 11745435815) (lf 11745435815)) (node (lf 13758931085) (lf 7084306414808068325404) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368016167116) (lf 1071964470836232243) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522871) (lf 990882084149575716) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1071964470836248644) (lf 1597573)) (node (lf 92919873962120) (lf 1008908580441292858) (lf 92919873962120) (lf 92919873962120)) (node (lf 184723389923400) (lf 7379562406379015110684) (lf 184723389923400) (lf 184723389923400)) (node (lf 16175186156) (lf 999920075568562268) (lf 16175186156) (lf 16175186156))) (node (node (lf 7379454317793297612932) (lf 3441023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466535) (lf 1144030866671910996) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 1080966176827719726) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 90169349013516) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1134990678310223896) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 783712106733486108) (lf 12953559221) (lf 12953559221)) (node (lf 9371954918371161194702) (lf 12013600776) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140203773386943) (lf 7231970431693979353102) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6509813785) (lf 878307491728326696) (lf 6509813785) (lf 6509813785)) (node (lf 8412634141899923931268) (lf 1035937875122503752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016393) (lf 15838666860) (lf 8121016393) (lf 8121016393)) (node (lf 3326221) (lf 15972810832) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3539287) (lf 140746078945350) (lf 4630618117)) (node (lf 15839232140) (lf 963877535526600768) (lf 15839232140) (lf 15839232140)) (node (lf 1531274456545771588) (lf 8486529180390187106332) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2056419) (lf 90169080578056) (lf 2056419) (lf 2056419))) (node (node (lf 1171471) (lf 107214464483380) (lf 1171471) (lf 1171471)) (node (lf 8120705081) (lf 1035951068926492768) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 8265006138411358617658) (lf 14967070875) (lf 14967070875)) (node (lf 70926889607229) (lf 738667310071709708) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 8043618171440365453450) (lf 900827138327379996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341791) (lf 864777999537930270) (lf 4228341791) (lf 4228341791)) (node (lf 8657838161) (lf 9395658764) (lf 8657838161) (lf 8657838161)) (node (lf 70926620958785) (lf 1062927584633421838) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1351717) (lf 1116985075893731368) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 131956697333860) (lf 5436416069) (lf 5436416069)) (node (lf 909419) (lf 882803944261713956) (lf 909419) (lf 909419)) (node (lf 3211553) (lf 846761397039104026) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4764917767) (lf 3260781) (lf 1071978764487606352) (lf 4764917767)) (node (lf 1071961176664227982) (lf 954873085252239432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104419007622332438) (lf 1080987066475216926) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852433461) (lf 8117306057544056471560) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724123619464) (lf 136349106659448) (lf 79724123619464) (lf 79724123619464)) (node (lf 4228341787) (lf 1135032459752079460) (lf 4228341787) (lf 4228341787)) (node (lf 123709890977949) (lf 1144046259633373248) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067180253) (lf 990868890010124300) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730829) (lf 756691608145297438) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592317) (lf 810743600102408238) (lf 4362592317) (lf 4362592317)) (node (lf 7315693605) (lf 1152998479011700748) (lf 7315693605) (lf 7315693605)) (node (lf 141304224686305) (lf 107763145932836) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 125905424130181) (lf 131954482987054) (lf 125905424130181) (lf 125905424130181)) (node (lf 1695939) (lf 1080987066072563736) (lf 1695939) (lf 1695939)) (node (lf 139104396091627) (lf 990895278289027123) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260721) (lf 1071941381092147226) (lf 3260721) (lf 3260721)))) (node (node (node (lf 92918464454791) (lf 3375481) (lf 92918464454791) (lf 92918464454791)) (node (lf 93091568025198314593337380) (lf 1144024264971190339) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101239497) (lf 9371846801737359360040) (lf 15101239497) (lf 15101239497)) (node (lf 2040055) (lf 1152996279988043784) (lf 2040055) (lf 2040055))) (node (node (lf 10671562903) (lf 878307490654584856) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860061) (lf 139654083993726) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 9150621006130030886998) (lf 53332690001951) (lf 53332690001951)) (node (lf 9335178535360133824700) (lf 120955809267726) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 87421577519247) (lf 1026927928028200990) (lf 87421577519247) (lf 87421577519247)) (node (lf 565315) (lf 864793392700719162) (lf 565315) (lf 565315)) (node (lf 9003074083391570215076) (lf 12616958003) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3252619) (lf 13153910852) (lf 3252619) (lf 3252619))) (node (node (lf 15503515811) (lf 1035926879670681652) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 8486258964412544385052) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 120958292295750) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3522875) (lf 1153011673150832676) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 1153011673150914596) (lf 548869)) (node (lf 2751782921) (lf 1116999922052169780) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 7895990175650529263644) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 135805524607046) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84122371432581) (lf 3539321) (lf 84122371432581) (lf 84122371432581)) (node (lf 1098981675520925874) (lf 1008922877850550356) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711852185) (lf 9371954888128416448552) (lf 16711852185) (lf 16711852185)) (node (lf 8658034805) (lf 9445723832432693313544) (lf 8658034805) (lf 8658034805))) (node (node (lf 10671546503) (lf 963853892469833752) (lf 10671546503) (lf 10671546503)) (node (lf 11658630518499585720348) (lf 1144052853146370172) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 105785658228184424664186958) (lf 9372063005305799114848) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634747966) (lf 7231817309306648477710) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122608365592719) (lf 1116979578335592478) (lf 122608365592719) (lf 122608365592719)) (node (lf 1859779) (lf 954868683783176256) (lf 1859779) (lf 1859779)) (node (lf 7449927751) (lf 13154312260) (lf 7449927751) (lf 7449927751)) (node (lf 3383707) (lf 130855037943876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1071964470836330564) (lf 1204363)) (node (lf 163834346455074) (lf 131953878720570) (lf 163834346455074) (lf 163834346455074)) (node (lf 5704933395) (lf 9371810766343270563868) (lf 5704933395) (lf 5704933395)) (node (lf 958547) (lf 1153052358504087662) (lf 958547) (lf 958547))) (node (node (lf 1269899) (lf 3309953) (lf 1269899) (lf 1269899)) (node (lf 1368215) (lf 1035945571368353878) (lf 1368215) (lf 1368215)) (node (lf 8255168603) (lf 1080980470479093806) (lf 8255168603) (lf 8255168603)) (node (lf 16980599019) (lf 120955675049996) (lf 16980599019) (lf 16980599019))) (node (node (lf 10404369013426501156891) (lf 878288799225069596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139101174472861) (lf 954848892573876252) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371950412022486253726) (lf 846775145363636232) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9408965512754617893054) (lf 8707745986390446866446) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092313) (lf 963862688562855976) (lf 6510092313) (lf 6510092313)) (node (lf 98531217821735768226848834) (lf 1008922874427998292) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778593321) (lf 806234503587856410) (lf 6778593321) (lf 6778593321)) (node (lf 3326223) (lf 140752253354076) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3293533) (lf 1062971565098647622) (lf 11074117765)) (node (lf 385039) (lf 1035933476740448320) (lf 385039) (lf 385039)) (node (lf 14295916741) (lf 1117024659453181980) (lf 14295916741) (lf 14295916741)) (node (lf 1728691) (lf 120955406614536) (lf 1728691) (lf 1728691))) (node (node (lf 9961593105864873598982) (lf 109964250185800) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12416622745) (lf 1117015862219309152) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605909) (lf 1080973874617188416) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 882782498147827724) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6241361947) (lf 1008913529384468508) (lf 6241361947) (lf 6241361947)) (node (lf 12953575611) (lf 783718703803252776) (lf 12953575611) (lf 12953575611)) (node (lf 140752589668572) (lf 76970511982604) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002353) (lf 90170288537626) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10773348927598900822020) (lf 1144021519011135528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490487432) (lf 139654084034686) (lf 13490487432) (lf 13490487432)) (node (lf 16846266603) (lf 90167940087844) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 8117450182627737239578) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3244399) (lf 9445732885811436437596) (lf 10134610055)) (node (lf 20401618984) (lf 1026930675532202056) (lf 20401618984) (lf 20401618984)) (node (lf 1108007568553951382) (lf 7084387486198430908456) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 7231970428395444469768) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 139647641542782) (lf 1204243) (lf 1204243)) (node (lf 855787295844221082) (lf 131956831969382) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103322218701) (lf 9371954905720602493000) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224719037) (lf 8191345237617185357836) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990895282651873420) (lf 878304192522305566) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 532537) (lf 1035923581471342638) (lf 532537) (lf 532537)) (node (lf 130307497681093) (lf 98415820718094) (lf 130307497681093) (lf 130307497681093)) (node (lf 141303956119745) (lf 129753378816036) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1368103) (lf 864790093830291508) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 7084261378811794538524) (lf 1925315) (lf 1925315)) (node (lf 132507057823949) (lf 135802840023108) (lf 132507057823949) (lf 132507057823949)) (node (lf 3424565) (lf 882795691616272420) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 8781532987974186729532) (lf 286739)) (node (lf 2751766537) (lf 864793392365174842) (lf 2751766537) (lf 2751766537)) (node (lf 6375989263) (lf 7379508363183486566428) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017742) (lf 135804450734160) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (node (lf 93696104730989123072213014) (lf 1035944475614822484) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711753881) (lf 1080990365681238056) (lf 16711753881) (lf 16711753881)) (node (lf 16712114361) (lf 639588117598289932) (lf 16712114361) (lf 16712114361))) (node (node (lf 1253401) (lf 1026904287253135384) (lf 1253401) (lf 1253401)) (node (lf 12953559227) (lf 864774701003046936) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195679) (lf 1117024664285020260) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358985951) (lf 8781343811501069385742) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 999903581552459918) (lf 1144001176099864606) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953868501719538221060) (lf 1035933477075992640) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365720846502) (lf 1466448) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293449) (lf 14898937926) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3375445) (lf 8781641078763290329156) (lf 1597587)) (node (lf 12684927117) (lf 1135014320964337722) (lf 12684927117) (lf 12684927117)) (node (lf 14430134419) (lf 9298059818845317169180) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 8781280757807751200776) (lf 2056437) (lf 2056437))) (node (node (lf 17985404941) (lf 85771571191836) (lf 17985404941) (lf 17985404941)) (node (lf 1515577) (lf 1117010368419266646) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 7379535397975390371892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114816731) (lf 140746884644876) (lf 17114816731) (lf 17114816731))) (node (node (lf 102815008792731) (lf 810733704162213916) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091037) (lf 131951865495580) (lf 16980091037) (lf 16980091037)) (node (lf 6510338141) (lf 98415418146824) (lf 6510338141) (lf 6510338141)) (node (lf 70927023841345) (lf 990869989521670158) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1297089473536049176) (lf 1026913083346157608) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1646665) (lf 131955757809750) (lf 1646665) (lf 1646665)) (node (lf 1621361843262521384) (lf 135800021368858) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3522841) (lf 6936714446720102334490) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1153051255569743942) (lf 1006706695)) (node (lf 131403384938639) (lf 1116998270033264704) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416773) (lf 9372080982320913285148) (lf 16443416773) (lf 16443416773)) (node (lf 8121131109) (lf 6051225685288554807304) (lf 8121131109) (lf 8121131109))) (node (node (lf 96217938911367) (lf 123158389719136) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711688377) (lf 1144037459983581280) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 1080987068756918336) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 9445615748240659480588) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4093878285) (lf 131954482839580) (lf 4093878285) (lf 4093878285)) (node (lf 12819325103) (lf 900812294115098664) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 135799081926668) (lf 15369789603) (lf 15369789603)) (node (lf 141304358969537) (lf 10335420442) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 125905424130211) (lf 963865987097739310) (lf 125905424130211) (lf 125905424130211)) (node (lf 876635) (lf 7084252369413516525592) (lf 876635) (lf 876635)) (node (lf 1941613) (lf 1112511164757819428) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 84667764621338) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926082057) (lf 3342703) (lf 40134926082057) (lf 40134926082057)) (node (lf 417827) (lf 131954818244680) (lf 417827) (lf 417827)) (node (lf 14430150809) (lf 8412580081105698816040) (lf 14430150809) (lf 14430150809)) (node (lf 16443547829) (lf 8707745983091911983112) (lf 16443547829) (lf 16443547829))) (node (node (lf 945853788618670227) (lf 878288798956634136) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1126004372998078618) (lf 1144040758518464614) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8265136760400524181660) (lf 9371972920119112007752) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104664527069) (lf 9445804899425009385484) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2080595983) (lf 900827138461597726) (lf 2080595983) (lf 2080595983)) (node (lf 106115624304824) (lf 1144009972528431150) (lf 106115624304824) (lf 106115624304824)) (node (lf 134706081079461) (lf 999897533097164814) (lf 134706081079461) (lf 134706081079461)) (node (lf 9482770506747171569856) (lf 12617039932) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 3154436131) (lf 954870335466537012) (lf 3154436131) (lf 3154436131)) (node (lf 8634058124478226382986) (lf 9150296715071022415900) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16980484325) (lf 999906881429028932) (lf 16980484325) (lf 16980484325)) (node (lf 3408183) (lf 8707745998485074772004) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 107757508804676) (lf 1106053)) (node (lf 101716168319113) (lf 954870335869190202) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714383) (lf 7379535384781250838556) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762097385646) (lf 135805524607056) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1515671) (lf 1135023663659057236) (lf 1515671) (lf 1515671)) (node (lf 1117010369560772760) (lf 7084360467899201519662) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8523849851) (lf 8781289767206029213708) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893321) (lf 131951597019160) (lf 10268893321) (lf 10268893321)) (node (lf 12685107357) (lf 1134990678645768216) (lf 12685107357) (lf 12685107357)) (node (lf 140202699612319) (lf 1144052859924365436) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358756543) (lf 738668409583337486) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 4362330141) (lf 878300894658461736) (lf 4362330141) (lf 4362330141)) (node (lf 125908377215173) (lf 1144019868133081152) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121016421) (lf 14764925020) (lf 8121016421) (lf 8121016421)) (node (lf 3244301) (lf 14764703824) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 122052099571782) (lf 2483101701)) (node (lf 12617810060) (lf 954868683447631936) (lf 12617810060) (lf 12617810060)) (node (lf 51132995625029) (lf 9150593952646429409308) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056439) (lf 639585918575034376) (lf 2056439) (lf 2056439))) (node (node (lf 13758505101) (lf 92368641548328) (lf 13758505101) (lf 13758505101)) (node (lf 8120639541) (lf 1144031966183538774) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 9298059832039456702516) (lf 14832853147) (lf 14832853147)) (node (lf 9372081034554964132026) (lf 8117261023746805940236) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6862900449933387776138) (lf 864776899690758172) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592287) (lf 756691608480841758) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313297) (lf 806222408020246540) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590881) (lf 1152999578522927118) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11208532131) (lf 131952670761000) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 1117015862554853472) (lf 5436416071) (lf 5436416071)) (node (lf 8255283307) (lf 135800021450778) (lf 8255283307) (lf 8255283307)) (node (lf 3277083) (lf 8707601877799440515098) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1543626759) (lf 3178861) (lf 1071977664975962192) (lf 1543626759)) (node (lf 130853629116558) (lf 1144019867797536832) (lf 130853629116558) (lf 130853629116558)) (node (lf 52232641470535) (lf 7084387480700872769566) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566549) (lf 7231862342004387381256) (lf 8389566549) (lf 8389566549))) (node (node (lf 7600842271574581174410) (lf 16107307147) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 9150449853405299277976) (lf 131956696973379) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492372788973043740) (lf 1080989267780206656) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768237) (lf 1062926485121712140) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 103914386186381) (lf 1135014318951071772) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325167) (lf 1116985076229275688) (lf 17114325167) (lf 17114325167)) (node (lf 6778806341) (lf 1112519959240359948) (lf 6778806341) (lf 6778806341)) (node (lf 141304224751857) (lf 130852219371546) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11342749829) (lf 1035923581135798318) (lf 11342749829) (lf 11342749829)) (node (lf 1794253) (lf 8265006119719660945432) (lf 1794253) (lf 1794253)) (node (lf 200119438647402) (lf 1112496872717058108) (lf 200119438647402) (lf 200119438647402)) (node (lf 3178801) (lf 990876586591518746) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205152083657170950) (lf 3506547) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1466531) (lf 1135017066589290568) (lf 1466531) (lf 1466531)) (node (lf 16711868617) (lf 1080973873006575656) (lf 16711868617) (lf 16711868617)) (node (lf 1040503) (lf 999873890375745544) (lf 1040503) (lf 1040503))) (node (node (lf 5838659603) (lf 810731505138958360) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311931) (lf 136355549569144) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976408625308) (lf 1117024662405972040) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513900345131196) (lf 107761669537806) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6375596047) (lf 963877533244899358) (lf 6375596047) (lf 6375596047)) (node (lf 140750441922744) (lf 131953476108340) (lf 140750441922744) (lf 140750441922744)) (node (lf 1099008066820260004) (lf 11006271524) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162371) (lf 129754989428796) (lf 3162371) (lf 3162371))) (node (node (lf 11342766215) (lf 1008913530995081268) (lf 11342766215) (lf 11342766215)) (node (lf 15906611405) (lf 7379454319987958022172) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 1071964475467087940) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 999889283538534436) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1153029265336877124) (lf 1138823)) (node (lf 101166412513416) (lf 1008913531397734458) (lf 101166412513416) (lf 101166412513416)) (node (lf 184724396580942) (lf 8265006121918684200988) (lf 184724396580942) (lf 184724396580942)) (node (lf 140753663541484) (lf 1071977669606621276) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7379454317793767399558) (lf 3506559) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1466519) (lf 1008923973604081750) (lf 1466519) (lf 1466519)) (node (lf 6376104027) (lf 9150422825756193669166) (lf 6376104027) (lf 6376104027)) (node (lf 8523833435) (lf 103363488743436) (lf 8523833435) (lf 8523833435))) (node (node (lf 32437673631771) (lf 1135014318682636312) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557138589) (lf 810733704497758236) (lf 106115557138589) (lf 106115557138589)) (node (lf 8265145767599913156766) (lf 9127780360) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099734106334) (lf 846754799969337358) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6510092319) (lf 900812293779554344) (lf 6510092319) (lf 6510092319)) (node (lf 8412670170696942895236) (lf 131954818285640) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121016361) (lf 16577822828) (lf 8121016361) (lf 8121016361)) (node (lf 3162383) (lf 17180917840) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 999920069864292422) (lf 4630814725)) (node (lf 129754989887628) (lf 1008911878976176192) (lf 129754989887628) (lf 129754989887628)) (node (lf 1531287651155091538) (lf 1080989265364287516) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2056403) (lf 103363220307976) (lf 2056403) (lf 2056403))) (node (node (lf 1215997190170861574) (lf 107214867136570) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8120639529) (lf 1035951072684589152) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 1080969476167958586) (lf 14698569883) (lf 14698569883)) (node (lf 68727732019293) (lf 7231970430594467725324) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8043618172539877081226) (lf 954848892238331932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341883) (lf 963857191340261406) (lf 8523341883) (lf 8523341883)) (node (lf 15101321437) (lf 12013633548) (lf 15101321437) (lf 15101321437)) (node (lf 14167680482238421270592) (lf 1071934784022380558) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 55528894308389) (lf 1116999921246863400) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 1135032460087623780) (lf 44535120437257) (lf 44535120437257)) (node (lf 876643) (lf 90164651515940) (lf 876643) (lf 876643)) (node (lf 3277089) (lf 8117414153830718210074) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 1153043558988234832) (lf 4765048839)) (node (lf 4362461225) (lf 963880280748900424) (lf 4362461225) (lf 4362461225)) (node (lf 12618104422856248573974) (lf 1080989265498505246) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980582645) (lf 8191093033839028895752) (lf 16980582645) (lf 16980582645))) (node (node (lf 79724123619464) (lf 136349106503747) (lf 79724123619464) (lf 79724123619464)) (node (lf 8254873627) (lf 1135032463510175844) (lf 8254873627) (lf 8254873627)) (node (lf 139103053766869) (lf 9371900862525073948744) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067180221) (lf 999876089399083020) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103364630364300) (lf 878294296917508126) (lf 103364630364300) (lf 103364630364300)) (node (lf 532543) (lf 837765197866680366) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 806229005224329230) (lf 7852564549) (lf 7852564549)) (node (lf 141304224686273) (lf 11006427172) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 12148056197) (lf 1116999921649516590) (lf 12148056197) (lf 12148056197)) (node (lf 1794255) (lf 1080990364607496216) (lf 1794255) (lf 1794255)) (node (lf 16175177963) (lf 107756837699635) (lf 16175177963) (lf 16175177963)) (node (lf 3309873) (lf 1153006175592775706) (lf 3309873) (lf 3309873)))) (node (node (node (lf 110510650499207) (lf 3408249) (lf 110510650499207) (lf 110510650499207)) (node (lf 11363716799950966136882) (lf 1144024269602144328) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711950549) (lf 1080980470076440616) (lf 16711950549) (lf 16711950549)) (node (lf 2089207) (lf 990866690986868744) (lf 2089207) (lf 2089207))) (node (node (lf 10268893319) (lf 900803497686532120) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977629) (lf 139654084452478) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701855) (lf 1117024664016584800) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872510601273245884) (lf 122055320911886) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 105014032031887) (lf 1035914785042776094) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 900822189719748666) (lf 581699) (lf 581699)) (node (lf 1099008066820014244) (lf 12617932860) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3318163) (lf 13153992772) (lf 3318163) (lf 3318163))) (node (node (lf 15503581351) (lf 1035935128759353396) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 1080956280014962716) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538449985582) (lf 135804450734150) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3195197) (lf 990882084149657636) (lf 3195197) (lf 3195197)))))))
set_option maxRecDepth 524288 in
private def p33011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f44ca83db0056007c00c82590d260b540c9847f08e612241cd890714be097604e9112832719f412c869305aa0b3c0c9847711ed064e33e82590d26097416a82cf0526265400f8019013a064c2368a3b153e297c39d873515622aac55a86a50e4218142d08aa6832719f434982d507b600ac00c839b0326242c8898a62832719f434982d509260b3c14b8293032600641ed802b073619f434982d5059e25b447d9113146525b600c83db00560e6c33e869305261cd44b682d51c92168447f496d81e625b48898a7a92db1a9439087230a3225b44c185a10c0a25fa0c9c3eb07b6029c05290ef09da03cc4f88a1314a6262c39a81930a322c1a509c73b0992286451949f1952e1cec51b490394121cec4f34259932a1984332825913e227e423b85a713d509660148665003219840f286630cbe26541f583db003e240c23b847308f60274276825914262a242d38a5a9427284c0df890f15ba299c2648a1980de391a509ca13121e169c47f4a139ec638f4264806f14ed273e490872d123926f6014801f0e421c8c305860508ca43fa481c6610cbe18bc33e899515462ac44818a9f0e761cb451d8aab156a0d342cd87210c0a2a9a481c661154606fc01486650032079400f848d0912241c04e8a5f00de38f212ec2cf05aa0974236847f11ef28ec48381a7153d097647b82d5059e09744818a81146e11cc0d38a8491ef0b2416a82cf11ee279c4f88473034e27d212ec01905aa0b3c4ca801f04ba19e472489bd08ee02741098d1e937b0a5c14980a7014a28ec0cd818912e909761678295052626540528a1314d628ec50c89bd03d6273c12e8607155529ae4ca8a1300321a3c16783db005611dc1cd8a6b1466169c5258a4321e3153484bc5e90ae929ae4ca8a13052a19f484b863d0b21284e50982d5052e0a4c05380a521e2064c535509785260a4405382ef08e626545098e49052a02940d38a1d137a2b040f589d10c0e0972724c2d5059e0a4c33e88fb1226241c239890b21de1cd448b89210d4a18143904a1383da425c4de8a1314330a4c14880a714320bbc35886ab156a1cbc5584a6b803e00644898aa712fe11dc04e8a6b00de3922878c01905aa0f6c015801f21e2244c5538477013a0e6c535911380de39041d98e42a1e307b484b89bd14260a5c149829107d60f8c05380a514320bbc35881890a4d284e1498291014e11dc23985a114c6284c39a82ef0d6229ea84bc2cf147611dc2d08a32937b197413582af06660bcc4d7c28f0fda1e1c3f1827e932b26f433e9113135626544cd90f10cbe1a4c16a81a711e1265688989ab136e19f40538029003e0b3c349862f0c6a192c330865f0cc619944d789c113462654396826b138a0d34391872105de13e43058605133226cc101869d0cf2152415680f108ca269c211909720f5444e00f8019222544560ff86070b25444e2468489116e027488451118cbe1a4a887c34d0d4a435686a8722a21b0c9c0b2510b8d4a1922884c0a50146037286ac3eb07c6029c052802b0052007c00c851f21aa0622883c0dd1151441605380a302c1392605380a51c6639240bd8e3a84b30f6c00c802b073a242c5428ab913ea298c1c581bf04b1440e1d88d2aa203062428f410d821a0ab287fc203055943f60a88e9aa1f7050c0a38ea6a1f3029c0518e3b028638a23d6c7830f5943de28c8192a0ef09d483b50f584ea19fc3588648a1e70cbc0b3428584e60a12144c273051143c64e0899b0e7626aa877c90b123a1cec47d50778d6241da876c0a501460382875c899106d43a6352872084b301bc72b425784ae0a8412c4c67836e080a631c4b702710a0e13982828dff1bfc31786fa97eb2fd463182f918cd439e13a86ab05d9345615e82b718c515fe13a82e68af319a437e43798af218c42bf437586f20a4c1ba4d1399b2344c3978d14a1cb19b42ba50e38eaa0d34391485585a2087a3bfc77f10a9438685e90bf21bf216c86ec87b1015436e165821f21b30a841b8445f8cf6117a839c04920e5293e5818ac70e6a293a86bc279020641e2110c1f90b25087610e82950441435607e80fb0a3e0fac01950d3814a0352868c59d0b5226ca867c1ff0a9a163a866c99f0b3e29aa865c03b219302b4863c263218b1e5444587d8a1870eec85145138a260632860c8890f9942fe1be855b00720e423bec0ad0f2e1df44058390a17b156c2ea50bb85860dca85cc799216f21ac42250b586fa158c01f83908fa71dfc3e950b38b860fba858c84f101942be40687c9909e1f22856c4b90c9142ae44587cea153092c0615085a10a1f3a853c4bd07dd420601d90810159429601f820b076a428e02a8074a14316f41248226a13f00fc106856103894276168821aa1370b341bb509988b6425e3158839212b2244439481191122042849c5b90ba9424614787e311321fb2847c7cd11121e4a846c05b0185422e06183cd044d42263c9879f91121e7a843c8890f61421644587a0a107217c427879aa10307143cb87c790f61f1a83fc55d0ba941f626486570d9d41ee211845aa0f31a040fc82aca0ef0d4c1775075882e03620eec1cf03ba00ca839c3f5073916560ff8594a0e334442cd8c92a0df166467b506d88ce040424d506b816a05a2834c0b5047d33f633c867b19f9327e1998335193d075e0e581d700652f5615882bb17a9) (ReplayFast.packedGroup 6 0xa541b846fb81461bec11e48f7857e23dc33a8a2704da0cec14787ed0f0e1f8c57c8a010c9a0bec13f46fb814600a400c85e903ca08da37ac193014600a400c8a5f147626ac48582bf14c625e437a8a3315220d3454d89d103d61bec11e823706e217a416181e48df72b2c3268a330cea0bc418e830f14122874135833b135d1bd653189ab005200643528ac10bd61bec37a832b065e199c4fa894503ca2ae40df8a8894c72ac45678a3f1a3e2b0251dca5f03261cdc3988a3b15aa2a14551832514c52b564e08d1f136d2a160c9873714be2a1448e80a70146068c0b08954950b28ec52f80a7014600a400c86a51c920c9447b86ff0df2059c51385ef0cd625340f28ad514020be40df8a849c9328ec52f8d1f864a2b962f586fe95bb132c08f8f509477064c39e873114be28cc5258a570bd61a9437d832f14752ad652b873d159d220644188809487266c33f859f0b4a291c5218a9f8c0a15342c782a10e4125e607a80f3153e164c4bc4ab195462b3c3958aca95471cdc3988b06953702945354a978052007c302860b04052a46560873715f127f62cf89fc9513029c0518f631e8e052c74e4a85814e028c7f28faf02963ae252fca5f07b60fac27684ef014e028c197815e95031eb4442428b84e60a2a52fc1930896113452f4a3f8e621ccc51f4a6b8c16095a47bc0a704ea23da531c0a314c62bf2533c27305860a1a505ca671415298e2f5823c94bf0fac1ed80a70146297c0af84f321ce298c535837514cd29ae05380a302be27d44a28a1d05f23a7c0a18f4894c7029c051815f04e60a1c1618a6314cf1cc439e8a5714961a942f586f694c7242c531894494bf27e42758a5f121625141928a63834228fa52fc73d064a28ee47d81a3126d27e64fc89ab0e6e2702504c9f50e6e282251bca1310fd28ce5058acb0e7228fa505c7370e7a294a4fcc59f0b4a27e439b8ab9158243c455e49f995f22b748788aea93e3029c051815e831f0d2c0c4418b83160a8c0c749eb8cfe443a4f3c88b0f79164e1ac8592939f19ac37c41938326029405180e111b926564e780a7014626524e7c0a7014643ec87e4995a1f63d42487c019003e43b404d49038a9a15d247bc34705cd164e05380a5021243da1f6c2c30ce2082613982868327265433e820906c2064c241866308fe27ac34989f5052a0b3c2d089e713fa1cd42c98a010c0a282a0c9c3610412064c22a867d132a0fac1f180a7014a23dc4fa83ed0cc21a4c1498297059e279c481873513e2282a1f6c36113ea1154015802707d610cc33e83ed005227e4487869305220a4c16789e712061cd45008a0b0d4a192439086050aa5243e33e862f0cbe240c504872d1402282c1a687210c0a166c4fe48f786c212244f585a113fa1aec2d389f88d7719f43308a5b052a1a4a1b0c67d0cca0b2434942098cfa26541ed802b0052007c00c827b11ee1a4c330866307420794104848d091202741b0890f2226299a1b0c1bf042638f2104c02904f6006433e88f70d2619840f286630cbe192c3178995032608241b086bb152e2a243968a9115360d3439086050b362a3235dc995032619f447b86930c96198432f8663005209ec00c81e506c2082431786bb15ba1cb457088ff869a0dda35dc3db07d613b422a867d0b4e1aec2478a770e5a29ec1a690d48d7706fc15986bb139e0d3439089170b36181448946bb84d619ec07a82811ec61f8c296878714650d861ed83eb09da00ac00c83a1056609ac33d8a8515722b2c21181bf05023d8c7ae87e30d76155c4384209856609ac33d88ff146e2ae456581bf060209f43f287810f56169c531848f21de03d408a8361041128de47f873b15ba069c877848f0b4e29da483c8910f5523fe1ed83eb09da28dc51f8a4314a606fc2648f6291ef26540c9867b08aa19f41f583e3014e02941488293052e0b3c34782d511ee122424188ff120e28dc51f88fb0cba03d451d8a0f14be295c4f88a370cba28fc1f583db014e13b452984c91ea20b741044a5f8cf60cfc1044a3b814e0bbc35586b114a61cb452b490788aa00ac01383eb08660a5c14982910cf6241c07a81a7150a197452f863d1476287435590f515961cbc5674a3b8cba19ec51d4a5f814e0bbc50e8a3b86660822438c78710e218aa519c83720f5286687587a8920f0fac1f180a7014a286247fc19308aa0fac47b848309120b54167829705262654159867d07c6029c05288ff120e2866877890b0e6a24844f8c6a522021c8a483c2930566241c07a826b0cf6029c211865d022a1ea43d587870f0220dc3f2883120f609fc21f82f105e614b42bf8a1c91ff19ec51b8a3f11f6108c32e80f5022a1ea43d587870f0220dc418907b0a5a10fa47bc2d5059e0a54149867d132a23dc23f88ff13e2168450c8a4714b6169c5214a19852a28cc50c8a3b14b62af439a8aee94b715342c84a3b8b4e2b8439a8ab894672b942c8854d0b4e2b5250cc2951432069c55e4a198c0a164a4f8ca33034e298a47fc8fb21de242c47f8735122e248435287210c0a168448948f7803e006416a809d132a23dc4f84a1391221f924f8c0a50146441a4b8c2970526029c052818891ef00641ed802b073623da4b6c6b10e45241e14b8293014e02940cd818912e123de889910911890826159826b041e0824848828084b31e1c3f6828e8327)) (q (ReplayFast.packedGroup 6 0x21622c9c7290b25258e33188ea92bb0d343a9837692b30a541bb42e184da047c170495584da0b824a6c2970526062244cc899112d25161518376927f24a405649378156000c092480991162022499d0df072124be8438792925b02ac1c789298f3a20144074925902621ec3d148b39096222441147f78816016c057908901811f9e44187e68fdb22643fb469386aa094a2c9c5930d26029c05280a3124a14fc274818b01c222cc3f688ac91670dd437986228fdb1fb44594925a1da4414492491383f216422c9c6930b26292c05380a5125214fc274818b12262532494c0a7014624b2489c1971305164e489894d014e02944ca853f0316164c4c1491d86922472492c9951159248675081431e951e063c087e504fd1bee33f85110e460a8c233469381e2242c34988f70df524760fa8252922f19f4888490f8bca188a485c5eb0c4523fe22286488d270c94349478388a61242349c0f10d2609cc16287828d2703c434988f78cfa0b4c88848e786ae184a37dcac115e61cf452546f585420a4c10f469381e21bd441b869307d60f6c4f884ef132a251449b873d12a11bd61ba88e7149d1a4e05380a30d2613ac0b246938cd2029c87380f10dea1bec35286f70d2617ac57946938cfe1a4a37dc0f10df6293c475c67d0d270b4c34946fb81e20b2c37d88c18cfa1a4a37dc2cb07d60f8c0538ac7145628144a88b0305f20dc41a589870a4613fc08f8fc08deb19a437d86f90dfe1a9437a46fb81461bec36e823c8df719a437d86f711821bd637a87310bd62bf2460c0f1106f0b2c3f5c34d06e11bee47386a50dee282c37ac5eb1581064e3c3883681e3064c37d873d0e621fac37a80f1014a028c47588ff11ee27142d4859f0b4a29ec5778ae10a9a199c2f28575078a037446048ff936e2bf44b1847913d523de16688fe91d723ac47346fb8fd61bd447b8ac112160c9437d490b8fd60c8447bc1930dea26ac3f588e70d4a2b0433f859f0b4a2af454f8ab891e319ac14448eb94961a9452148e7947e2ad2460c8cd0e62239a3f5c7eb03261bd44608995128a1cdc4aa48c1a20a1fae0c986f507d60f6c276844b089a27e237ac0f10326122c48786f48f0b1e143f5427f84d609fa454c67f0d4a1c7a37ad1090dea22da3f6c19711811bd62d488c48b27029c05185931d52050c7a94593814e02940bb81711de1063e448883081e3064c37a859301e21fb4399872b14a627040c788a912aa0fac1ed84f5132922a605380a311511fb64e28b070e72295c47880a701461fb4454c32302bd1fb61f583db09ea26544ac44e3950204520c7c47d0b5229da078c0f1014a028c07088a881e323ac078806d0dea244c05380a50146063c271853f01ba062c0ca88b289c71bd4475891301e226540c7c06d014a028c06e88ac81e31bd447581930582138c48980a7014a045407880f30fda063c49247ed814e029400f8019132a43e429f809d031611c447b44e3832623ac37a87ab0f021f9427186510582244c19080a7014a1fb429f818b121624a23f6c7ed121709ac13f82f106e9138e47586f509c6242c489c4e91225242e05280a3003e006449f90f901c2025a190c27306420b0c3c1c66b050d138e3c1819311d61bd4271890b1227029c051910c921711f448585a91275242e27189948f0723ac37a80a70146268c271878302ca242a47dc68114b523c623e88f091d7164c37a88eb032523c62d48a7a91d723ac05380a302c223c44ca893691e3028c05381610e6624840d0895891d7029c052853f09d2062c47587331242066c4c748eb814e02940c5893711f606544b44783864e242a2c9c1930dea1e0c2c947ed932a24ba3c1c979122e24cc352867f0f0614fc274871f0c0a23ac48987ed0336065449b48eb923a23c23c1c7830c421c742a34783922e24cc352867f11d61c8439186050c1613e4288897f058223dc48e878304da283c0cd8964923b266c0cd895c922f24cc35286b90cfe438c29f8ad50cfe438c2888a9b069a23ac27c87210c0a25fc47b82c10f0609a41358917058627f23c1c6750b3e275c5118aa703d60cec14787f30f0620ec83d85a9151a11f48664787913221f22c9c67f0dea064c48e834d0b2623ac262853f1266438c392869512f22a6c30289750c9a1e1c4bfc8f11227167c48947878f0e25743f6c59f12fd1e1e3c389990b3e288a3c3c0f3058219d4136833d0f0e264c4d981f1051e1fbc3f987810f0621cc41d90d1133e11f423889a3134e108c315858508b91e1e1608675135e1e1c3f6828f03da07ac4eb49af905e16a42cf90cd08fa11c45468aa71317108c21f4979a1da235a48ec193123a2be439c8a4a923b1bd44bc891d14a6066c499898a92f3064c39c899b0b3e291c302862091c7238c39c88c092eb27042cf8aea925b058449649638b5229ba499c0a7014a14540c549178cfe009c00f87210e4626f454b8515021923ae05382750d620bba2c9c5930646245c4ca88ea922f164c1918193122e24b64ca894c922f0c74191830f05e20d3454d890b06ee25c448b892992c606544974917858219d41358653132a24b4499892503d60cec07989ae921726544944593869a245c2c9890b136d245e48b890ba1761bea2c9c193069a242c85d859291ef03d407989748b271bec4ed81eb11ee03d40798aab0b26260a485c0a504a6) (ReplayFast.packedGroup 6 0x904540816b030227e47ee477d807a156c3be50f194c620923e0c7c11edd43be42c888b1049419e12082649d730294513818720cd01e61f88eb880ef01e40008076a1db053c45150e785460dba870c2670f1b1e3443d87da926742f42ad89329d730e0c75c84eca17711442248fe4a163112c2764eb988a2112485d4a5b8ee21dac167836e90bf42f42ad885f21620e3252bc1f504a90ba613a82e8914702bc3cd884f10be0f3485e47c19f16228c2008a570f82296a548c2d50559296e81f86c9208d1f06451840514ae3ae411e83fd14b605ac0c090e120823f541b1853902a62a447248fc10f8239e4871c84f0fbe29ba870c6c91f193f0603080db21a5296e451840514ae3ae47e0823d01460ff454490e314b6410473c836304262a5e1e182671456269a52dc40307fa1b2482190451cea1c4c52d8fd1097a2a5a52dc3630806410c3898dff07fa0f3454880d9004a01a42a180170a4614841f4861914b60f0c8709019073a11ac1d050e387fa3f0420183d721c64134866904ea1c70f5c20183fd0d92410c82290cd8e262a5a52bca5721994356030804101b6026a868c54509e543362008f8ea19306c441687c3900a1f0a52bc23d07f2100c20288a30d720ff42588a571e663cd43618f370a822c1e513871309e613b428e8159021206241a58b0694af100c11e88a30d720f2c52b816b030e060486486c31faa14f40a28e490f7a222c3d989f8a1930fe405183fd1f26419c7ca50bb9fca0fba833c4b10a821c4c276851d0d0610ac236844d0ede0dbc1488fe507de0e1c324857f0d6d3f962e585c90c91295e258823d07f2228c35c8a5702b214fc2794a57914608f47f286c30a7a1ca41ba83650802028c1fe8fd51522035c06c8021004a295a7f2c3fd1fca289c7ca4fe588063e4a7e0c6c30d8a4102540c0a515013ae679986c91e5d39261b181ac9a3f0bdc1144ae1807a0f3457080ac960f11b43b74b03842639ca57ec383008a0f141ce4af982d606b2579caef2076103481b4aef8806100482449078302057a418c90710612bae124826495c31e6c427885f21792b5601783ee959f1c742914acb8e261852563c6ab05d12b061c38648957b091c1324ab9897a148a3ffc88b0ffd2ad6166836e956314b426a4aaba182215a553c2131c55228e4518f8a95472174184886b10012a6e16d8308948f20143ce48a39146101477c49fd889613ba451c8a31edd24de1e58143126d27ae29c84d4914710041fe88a3148e0d8c42c885f1116213c3ec879b04ca09044f58e7700c2434c06d8a4f1da927ae45184011536291a451caa711451efe43587be9147228c0b5818106c627ac551814513f92a8e05283fd079a3f5472985d700c2036c42c80d51116090454fc7d904c927f61b180a507fa0f344fe85d71cf2018406d80d51523090454882650f9b1f3444487d693d7228c0b589eb14a7053c0a28eb293d70f345298eb313d63f52529c3cd14a627f61e589fd10ad298e445884294a7175c7c848a3880a100c20083fd079a228c5298f351e663cc479b8f1f144e175c797885d10d621141e58aa294a73dbc20188a308020ff41e683cb14a62a245538e7914c6175c54f8e74954f0f347c885d715370d8c54d4aa38a722a1254fc53902a6217485b84d49537216444587d914dd2a5e2a1852295230f3412082db04512a36258852294a702941fe836314a6222c3ec826504822a0606b80d914f701840724a53879a21642eb8a5294c739dc73d8e7d144f12c438985410a45228e1e68f910bae10145318f1f06ca10142008f3110ba21ac42288591116228c1fe83cb0a7a1cfc3808a27150a3cba513c4b1144d298e53183cd1f22175c42e886b108a2164445872907fa29ec5448e6906ea2a02544c0a300c2036c0694a8181461f641fe83cb06ca099412080d701b2036c01080250a7a2a0473a8a8582a61352540c53d080239dc39483fd14af14fc52b4a7b879a3e442eb88591116209429e8a7787861082537c21304cd295e1fc80a3016a307c6318a57028a3f4a531c4051df20f347c885d710b2222c3ec83fd014a29bc0308a6301b1288e01a8a2294df029407280d714c7090452fc36b04c9295e2588a4294a73b5c3ca8a4f829e02ba525c0b51729291e1e685d7208d290e2918ccf147f266c30f4a3b806a02b2519c42104ce28ae4d5882a944f14fc2914a23879a270250ec6830cfe1472507c29d0c8a163a505c53d20cd09ee13d81e4940b00d403a4a01940214e45024a098c3a1dd2502c3f107fe3e32500c3ff1ef91ede43587b693fb22243d889f985b6049a373c04501391b6e36d86e70c9127d6129861893e30834865493790ae217c444884f0f621e6c49b49c1938202b24f5c5d7210602ba4ebc5d7108f268c42349d187aa0f6c4e2c27904ee00ca4e0d0830bad26f630e821318ed26de01a8213219126ce08781a7013a081413349af8eea182c3b749ab909e1f7a496c03d1259269e29c84209347213c42f452580960e7a290c52507be14824cfc3e107d2147a4cdc6090c020fba4b6c67f06a625b2391c67f0e45266618c86ab0ded264e02283c5073d263e169821e850f09cc163828685cf09d41734987836a4202410c82107a1260e404882492ff1e74402882c85cf0d4417349798f2e25d603a889790f61e323c3c787112d25a63d089659116))) (q (q (ReplayFast.packedGroup 6 0x1f5640287d48f9720143e547bb900a1eea3d3c8050f4d20664458818802b222c00a47c591161f1241dc851107520ce42888328677224419d48639122223a3fcc8910ff1213e42788a69007213c401484b90d622923bdc87b0ef5204e43d88128fe322243f8477791121dda41fc88910c5207e444884a8c5721e4315481d90ee18aa40dc8750c5512be41f84ae87a320741e8481990360f423f9c81f07a11fc640c83d0851f1fcc14747ef8fe20a3a3bcc7ef051d00563bc80148ef71dec00a47778eee00527ebc37d0782156c01c8fd6a11b102c8465101808a0e724c9c3831325244e3408912a1d319fc87445258706149287dc681222920de3a9883698c7029c6314d15857e3452867c681219d088634082208277029c09d4137814e04da09ec0a7027904fe053813ea17f0f0485f40d1814a034283ac0a520e9036605280d88e3f19fc38f4bd5857a2f52177c27505dd0bb613a82ec8e4f19fc39347218cfe1c8209cc0a7027110ce1c2843287370e0c1cd47258cfe1c92077c27901dd164634085908b2b1a042ca458d8d0216322c7c6810b1d154e1c3855287330e0c1cc43a187060e821cfc383073d0e761c1839c837709dc0dd40d7814a035a069c0a501a502ee05180ba88cf1a0c2334a0f870643ea06ac41701a918ee31d8a0ea1ff1d5c47b40f18e5203c267ec67519f941ce1c19072a1f7012c1f884510ae60e825a1c4b5168527f61f889fc90db213c43650f987e243de1c1844b074143b638185fea12b01141f8838308960f141cd506380c601941564fd787223efe86f85d48f2320143c84f3f876e1072050c3b90839027e04f801701413cf633386f69d730e0c1f8844b00960e6a75bc6c909a93ac62a187729d030a3c31590950fdd03560528069049e03526dac17d05592d0e259864895e72bcc203840920b9279e42385d88f3b053c3ce47b98fa61ee23fac28f100e1fd23d9c88b0f65210e4f38842960f0dac5ca4ae195c23ac40a38ec295c3050c0a88fbe95371e2c3cac88b0f292a060ec821c94df0dac5c84a4f8706012c1ce4a4b806a1f02521ca4114b21cc45284a3f8d5e1c8a513c6c90bad27e601a8213126f02b486282669147431413248738e2a094430a42eb84ea0d44175485f86960dbc14b818c90bb053c0a281531d6d21663628b94908b18f42e585910c31202e5cb8b8b0e622e4a3f2c53b09a91f8613a82ea87930f341e4885e8fbf0d8c13247cf900a1f823e0c21321850eb605a8b4286131f041ff83091ee10cee439862a86131f0420383ff1f321f041ff830908163cf41d6823d0fbe06047ed836320aa054c16d83ff08163cf41fe833b1f821f3a3efc3ff06c641540a987df097a1f941ba86ff20c61b14400ca4b18491f961ff840920c20ff486647df87fe3f6c16d836302a60ffc7ed83fd08163cf454487cf9d02084c1e683cb04ce1f6444587b30f9e1ec6094800f04550cee1e6824104ca1f648558228861308f41d687c108160ffc77d87df07fe0604184830b828a054c7eb43098fbe06040b5836307fe0f341e587b10bae216442e888b10d61ef43ec8801108a0c2440584d706c60c2c32e830907fe0ff41328267035209047e0833b1536395219dc2b3067607ac135811104160a043f288910fde0a3c16d8db48f630d8c1e586c91fae202c09387b111121f5c1fe826504ce09041098fc11cfd1f7e1b1840908160ffc1fe83cd079624dc4518f391e7e1b242eb885d10d62004422830909aa14a429d8f410e26148c25e87de926f054c7cb48a386c6028c20483ff079a228c25e89f9126e175c42c885d111621ac3ec880106120b6409f802120ce41d24fcc36307fa0f3482b86c90bae216442e888b10d61f6440082650612090416c80d9004204fa451c3fd15120d8c1ff83cd114624de1ff86c91f2d228e2eb885910ba222c43587d91002228c184490785b63f7a451c36305b629bc72a480b85b63f5a1d6c7c1080e0ffc7cc853f07591f7e16d8f0a8f3b051475a43ad8f82102c1ff83ad1df61f7c3ce83ff1f351e76258823d07f20dd41fe83cd06c6228c2eb885910ba222c43587d910021e740c083ff10151e7683385230146035c06c8025148628fc3ce48a387fe1b0c7cf485b828a2a6a1d6c7c107fe3e6c3e0840b07fe0eb477d840707fe3e641e685d710ba21ac400840907fe0ff47ce8a270302202e40b83631015205e0a28f4e90170c2416d8f4e8f3b31640cc80b518410eb63e084090816101c1ff83fd0d720eb41fc879d1e763cfc2588b068f3b0eb435c87c10f3a1f7e20383ff1f311e761fc840907fe0ff43ef8f9c875b1ae43e0840b080e0ffc1d6879d1e763a44258814f09da112c4518f248f3b1f041d686b90812101c1ff8f9907fa12c427987df0f3a3b8a3efceb90302289a3cec3fd06c6293c3cd884f0fbe0994120890715010eb620583ff07e20eb474890ed1e490eb61f8840707fe0eb476f90ed20450eb61f8840907fe0ff41e683cb07920eb47718ec7144e05ac0c08eb5028a0ecc2ad90bd10ae216c444887b0f62202c092800307210eb61f883d708120ffc1fe89f90e26289c28e816b030211541ff83cd07960f245708fc506c6053c52789370f361e743c985d5109e201444487df102e1ec413381250b36169c00483ac93f30ff41e58363029e293c3cd8793109e22243ef87b104ca) (ReplayFast.packedGroup 6 0x25fc20f52678b7208aa932c0550751498e4c1838ea4c300f405551178082445c7e04607882e3f022cac6070b29497e0fa821aa4bb12f409d46a78d4e1aa41f7525b819a064292cc3430e0d495e1248228a4ab0ec420d525387060fc41f7520d8076157490652518d422552679c657099e1b3a676c6970e0d33a632b82bb060209fa63cc74706ae182c8744c758c0a1c92196c32d050d22ce4598c7918ea165c63948b3916616942cf8ce8916733cc2cd8cec8a0f100420c88b30a0d3f5e85f8fd721ba0f34413841ca49f101420e92290185493635287229563127c558524b8962104c1f7524996861b74276524788061072922c55d2101490e914908ca48314ac20c523f80aa48f457948158efe205291ed215014148ee2a29218933f267c28e83590e4146368c68138a47312dc277523787d213ba91ac445089a45fa919c03524630544055522f85b212dc09e5131882644c2897d12f0f1148b60a584a509a548ae12080d6a4531e9c4164f3f9e7e208a913c7f1104548960b780c0a44714e420d52218b7215742ea81c50f971f2c430521f806e462443c921d8f2220b290dc7130a41481e90383aaa4331ba427652178f2a209443c52159026209a909c4150a3d48468778878a41f20ac20e520d8baa420c056520b92fe02b2904c4a51031481e2cd90c2a40b098c06292038f3e1f5a900c54109e547fe00591d8a3fb42ac85050af836a00fc2b0909f215e0e423e8c7d10f8e427a499c37d126547ee010809ca3f312f40c851f78b8618528f0c66f23c107160da81c4a3eb16e47eb51ad848246b28f9c6ab0fc1474601f91d0a3e342bc0e251ef881245ca8f6c79100e947ae0c280d2a3d312ec25c91c8a22716e488985d4910f1fd444351e7807e158c1c951e580b6102c06051e3901242fa8f0c1e10509477e54483551f81477620a81871511476e12580c4a3b316e4113518b827a462c09c50a9882242a28ebc3f902b202ea8eac6c10a7613628e9c2a704a947468b090af213d0d4e35883530e41473e20a81811511473626084bf2391472e2e49142a393159c2b68648a38f1e244088af2a38b17f443687a4a25b0dfc02d816f002a44b28e1c5632321470629f84eca35f12742695145808a0e0c1f991010736159c8a291af228546fe08c8117055915de3338576a37b10343f850bd8b7242f28ddc4330c9146e64d085a514e946de1278251055946d600590a0a36712c429f84eea36306140c382aca27f14bc89f51af89820fba359c3ef027a1acc17451ad82d603623fec9550ffa18aa8d5c171095204928d4c54509d9469e2de82269b6b105c06944ad82fe36d2255c4ab095a10fc8d2c8331039468e8bf83ee88b7108c22d843f031e20e28d0c5430e41008e01181e4a33f3f94853519d8f3e46628cdc04301c202628ccc40f02ee03028cbc35105d146562308432a327030484480aaa32316cc2ea518f8b86429e05390a6a31b13d409e918b86a221428c4c20f21850b7e49480aa85bb0b7416f8e80a30f103c0bd80c4930f08344c351858812161c1d35183807a15848c0c0ad125324a41c8517f8b8e1714324517d807a091c8b7908ca2f7127426b51078b7a06d488351798b7a28ec5238820a2ef168c600484d903221328bac38307e60fba8b9c5bd1031293e1f98571149d45c62058587049a24961d5892521192a6e1058a3b153628128b7c7a10f2a02b28b6c4bf0c9145ae1a78850a2cf459c5255169a14a459e54d8a3aa2cb012c2b890f8a2c7105c54451618766454a8afc3c5013145762fe886510ce42ac40990a122b7002c1d551598dd217d2444c79b0f261f4c3cf8888a2af00ec0da80b122ab423c85051538ac20e428a8c1ef0f421e54057514f8f2602c28a6c04b0ae20e82393c3530d621c9a579c40915e5452e1208262a293423c11351478f8e1e5c0584ac788222b1a8a2c5c70b8a450e223844f0c9145062528128a27f127c269513d948e02aa89dc56107820e4289cc811075544de33486f8a26b002c05f5133885a03ba898c7130a390bae35a82ea820f040c0838032a25f1e7c060512d8f420302895c0c7210a089a894c7c5038943de02483f921ed449e3368452a24b008404c5123836a089a853c413214d44863368576a23f0f141cd511d8d82175a88dc24722361e84061511ba15616e412388190026089a88cc5b91031445e1e980baa22b0ed41c751138fe2215a886d10d044d44468318096a21f1fc442b90bca21b1f54410510987ea012405d5107849a089a882c4a5024d41ee2eb83cf09a941be2b585730c9141b600781c49e7f421c252812500221fc2579c58707552bbe2fe886d10292b3e01a80aa958f013c85448a7848e0312452c6b106a60ba2448c24b2119223e00480c0911716cc12585fe9113030c005822683df091c84641e983de07a41314883848e030a422c637108921ee341906c90f30ffc79f40a187fe02823bec37d0ef921ce20b887290ef104c567438f86fa0e3a1c9c37d07250e361be838c87230df41c8445b8cf6116a43ac67b20f51a2e33a868a88bb19ec22e47098cee1c22385c6770e151c1633b87048e0f19dc38343a786fe0e9a1d5c37f075521ae2cb906e84fb09ac13e428184d60a021d4c37f0751214613a8ac690372bcc403c3ff15dd1ff640387fc8f5f201c3d748059106206a3f7c8830fdd)) (q (ReplayFast.packedGroup 6 0x445e06d9116a4a30cfc9285195897246527dfcfbf07214e4e20a818706ae03621f6c31f07d94b9602492e4a5bb0fd496e432d8cd60cb29c1c561007a4e0a5e6cbcb172e1ce45e65391a71e10729bfc0ad0f36200c9bf508fa11e08aa9c7c983072113de1de84f6a71b1bcc9bd5383815a1e6c3e49382a7170ef41c88983248d4e261de92468a13127c284477b8ef61e8a9c3c66f0ae94506138826d2281239e473860ea70b0ef49b2538384de09ac01d81c6925b0df449653818a72134a9bfc26d04d6053c1b18306a6fb0ffc1dc92f8a38312c48e0537b896e056c27a517180b645c29bcd31b26ef25fc99c527980c2010405d911707a649e29bac8230f3e2094855824726e747fc4415371a232209226dc4db07dd49062009240a6df013c8cc536d893e13528f6c3ef15830e1456050bf8782084c8f690bea6d715549804075801a01d2910c03724414676056919d0f254da61bf849f080e1fc29b3c5150e4548861079220a6cb14cc21052d5a33a208a91cc4d3080242dc96a514d87e64532175c3f9247104d609a82eaa3e347c41c85363848e101420e924f104a002c85591d8a6c3012422592e4a6bf101491140c1881e0302845c247211547b68f6880ea6bb127c8de535b876e2bca8b5c3bb15e5185e123920486330c648b546118c2e0f843084ae18d3a1b3a42ec85d15c14d6627e92eaa6af132c4c553558ce20a1a9a9c2c125794d46326868a91a3028c05280e111a14d3e32c827ea69b194c13e52e78ca64b9a4aac69d12a94d2e1ab8724a6931cbc98ac6970e1124be1a78614845343048438229044a0f3c00781288fdf129498a892f015d0a263508708824b0b1433781db051101669a4812480af015c02c87ee85930b241045349879603029a3d0ef0bad233646788cd00651fae167874f0fd549b61aa926ca68b1c0422a851ca18b099c86280aea6871984475534185a20ab299fc32306e94cf643c926b10454cee0629203a4060992921c24724851cfe1b286c50e7d4ce60a880aea487490c43c533784c60ae41325335836a4282999c03b01592816202804f04262812997c6f10c91014e13f865d0cb2135a028c05100a52b1e563824b265d4cc61238883265f480c131531b8a72107a915c4a505b64c6c007922aa65b0f9c30c52578b7a495a8e3c0550772471c050532b848e098a994c2c7050543c687884d4a64f13d423e84f2a44f489c20c417380ae05cc06053258cca0a1a8c4c03723112bbe2048aef25f14c8e2fe93218faa21ba98fc54d0b194c761e18405009e10748e3d21d00e928161e1841d243a2812861c0550776471c86150c7a18e02ba98dc2db029a04a298cc3f902b24b3298bc1531c914c560a58124a62715bc2b48648a62314ac987c401083d280620e8a0108414c36022839ea6170adc140530984da0cf43fa512f82ee44ba903c039104a208c41388091022225c9038390a507100c20f4ad5814e13041728ad4a4d7102c93547f3913a1c223dbc3bd25064aaa1e8c5b905b60f443f987b70fa604a40079266a60f0d8c1335305894a051c092530380820fd488f4eb782a614bc24f8eb6a457421c8608127044a05ac91553018b72107c97fd0ef0ba94bf601c83bf071d4bee7e09279a3be49b2935c8110f3e016c93580c108aa49e297cc05507554bde379815ea5eb00fc49952efa5de3e72979d09119d144f626a913d10914bc60768432a5df0ffc7c952ed925e02aa91dc151217342e405752198962189e1fb923a88870fdc90c443d8886189c21e52eb81f221d2974c4c90cae110a382c6970e094b9e15b868aa5cb0fd41cd523982b248e2971c2a7043d4b8604782d102354b7e29e8420a5bb01241d052db90f61242039c055076a01ca029c05304b14b6604880e4a5af02d411e52d59052106a969c5491d014b460a19260a59f2cc459585a516352b5656a813ca59b010405d52cb802e008a964ca3705014b1e1f883a0a32f04f48cb8138a27700fc89d52c5805a0792961c40b24d54b061de841ca57f0fc41cc52bd8ca21a2a95dc51506b21c92789d2bb1e26156c78c52bb8ac2157479352b9a0de4ade02583a0a25f013c8978074a56b13f422d52b381fe03ec01952b1807a02b2957c40501854a5e6b0804f1a494a5694a92971cd94a9e37684f09faf08346454d6b9ae235ac68d8d65254e3f5a956c795104a1072955c55b077a0e423e3c7c70f690b7e01e82dea553041401952a79ad60ef46b252a587d20f7c951c6810cfe186205fc04f017d4a8634b8ced0d9e4a7e431889aa53b1e14315529b89f621d294cc405018931ce2ae8c72818f016c20580c6a52f0f041dd9016a52b0ef41db83c31cd5330618282f919814a4e202841ca507260c20e527fa50649fa948c213041a3982947c3e907ae186c2fa528d8cb20c1413f86d525171e1444a5289807a24fc1c7528787fe1072942c6810cfe183a907c265061226ac9075283a506324c2d38d0ea50716a42d18c8aa503418c04e527f98ee33ac2d28cf6a4fb16cc20187f0a4f710842ea83af0aaa0e7a93cc16b0a3d42e685c84d2a4ef127c200881889ef1e5c3ca90dd104a0e3c20d84350a5213c627883d709ed44d612382650fb21f5c855879f226a476293ac143015d49ce0328252a4e300f4918526f8132026c0fa909ca4db026404d81f5237d49ae02d83a8a4d3) (q (ReplayFast.packedGroup 6 0xd2c191836e850702944e280d1227205fc5de816303a60a0c019866701de190c2ba5139855a319c98f8bbca16b07642ad8bbca0cb50743034c7981d200ca403c27304ee0792141c48b090a13b2110c0db100e0a0c110809528522e7c20b861c85070ff4a0e8fc08443201c102806101b6010404c841d105626aca1a83d3082e4b3430e822116262f041318267034e19e40f8836706be0dac5da847d091211c45d48bc3175e4d4c07a887d04b209ac5bb81d5058a0ca4141480798f2010406d8061012e41941fe83ff0802201c8ef8e0101aa46fa832d0d500c2036c0208097090a122c08b8c79083a20944b291dd216a105c30e8bb50a6614e481f913920c942d686a806101b6010404b848b022e0e248ef8fc1284e0de485a51dd87f20bac8ee83df09da1ae42ad85daa3bb477c0c68a8898f310547e09429048231e410291dd28760f341ff8309045e50bc4d3882512ca4f8c7af543b882a50d67e08205048250d28eec0db07f24b340ae8309286931e620a8fc101b647ac8ee804100c20e2404b848b08f2121463c942706f242d41ff942f0a722ecc2b18f5ea85f505c7fa50b5883a209440490b51ec6156c29c8bb2a84f0184a13829d049e1874a174c79882a02941fc84b127f213b428e83090d7231e420e88db104a0fbc4b285b10bad37463bc92791ba150e60ae82389d631c4c7585435a85610726e8cdd11f2150ce01f91529ba3374430e804101b62e7ca19943504422f04a1bc5871f5950d65cf8061012e122c5da85331f5150ce0308041014a036c46d89c5071210548ee91eb1f8250bc1bc8bbd286607d410d82d304422f0c2cb8bc0a8670e241bc8bbd012e2d5424794318b4a2f0aa17d41b012e509c5aa848f03fe50b65e1859f178137463038241082e477c06d80d500820184052942f285a3742a17c4170c0e09048ef80db01aa01040308389284e50b61028879285720ac4d58262a853010406d8061014a4bec46389c49ba3025c8df89c51ba2083445c5427812e46fc13982770c6a19142ba81e4930721e44c19160a84b161c9ef541b842e08541564779a8363aaa121c243048a1de2a11c83b10e950861b1920ea83f03f415651398b0e0ffc43c87b71046000489c4133820604caa0ec2411f7d39260b88e48a8373a8ca0cd41110f1504e2dc91229f7f156c2dc9413000a3efaa0bc55b007e1edc1e68fbea82b28dc97343d1894a0f42a09d0bd15564762a08d0ef2179503e1a78254a7bf16f49ef540d8a321dba724c1451c9149e693c940b877a0ecc6fd54099346424a9dcc41503024ee409f53db877a4f6aa03c9a3217950062529400a4f349e41de8d8ea80b149c23a8522a80709242ff4aa39546175a9f9d3f30bb550060a384d2a7ff00841fc815918c6032405d53e7a7ce151436c86e511fe0baa0c3c251030e41d29fac5b927e94ff61b5853503593ade9b488411d6d4a9e0ad8545254d4fee25680cd18cd4fe629f83f9096205742774f3f9e7e4c6a9fad3f527c54fde0ab8238a7eb2aac89147b9828a0b6c92b87b926fd4fce9f8826693af3adc36489d6a0db41b498253f192ca1f621e8c14507a14fbe1b1814505b6099411487d6a7db0d8c16d8c9aa7d705649f4c4b702754f9e1fc81590a8a4f529f1c5630ba94f7e12485fca4f30ebc9ef83fd082a0ef49ed93dd01b64f8c93c53e5831a04b401953e386fa0ecc81c90370ab6444c254849f1f9e056481a53e186960dba099c351026606329efc3af077a4f6c97d93dd87660f0473953db87663b4297dc06101b6010497d53d986d6099a9ebd2ff261d210e0a9852f1d6e210c72446f1a7aa13bc3788b42a7ab13cc278844d16854f4e0528061008627129e8c3df07a64c9a9e7c14302a23d428f5c06723d54f360c09075004204fa9e5c3c7118d4f2620183ff1cf53a2629585371d114f1e1ff84011ced4f16905841ca787145428c8494a78315840da91f0a34f06d48d3513f82a244fa9dfc3f70bea0fa427653bd80aa481a9c7d38f26c94eee25487f0a37b127c2de91bca75f100c1ff9042a707129424f8fd8a6ff12a40b88126a5df09e413a813ca11f100c9774a0b8a66282a6e4c3b1083909c6138937f007a02b43ca8825211e0f349604dc587624a1a6d8c53d1ef5369627884f7896e057a138cdc9046209c4136803d015a1e4c843908f079a0f3c27b81291b624e0c6d24db182b6371227bc03d015a3724379908f079a05046e284f7028636c26e2c03d015a1e5441286f304620fdc25b84f30a52107c6e24ddda77618526e4cdc91bba4dfe9bf8f709bbb4ebc6ee4dc98462372411893af1b8b4e0c6e24dc9a70637229ddc7010a154dfe01e937ea773008406953b7842e025a8a3c03d228e427a8b6c4c122d9460601e9180872724fc1c953b5877a1082987c533261d4ece1c793b193061082847c26d04de00f484780aca75f09b413792710f361e543e9882526360f3411553ad904a4c426eec03d26fe37729d5c66b04114ea63ea882ca74f49a405553a5882a03629d1c62f0c7a15ea9d0c68302120ab29cfc1511b294e762b0938aa1db1034876539b87224e664c19240a72f49c49cac97f263547c601f91f0a25b102c89653578cba4d5a3f7c14b0fdd44be207912ea47f0f0c91f525b86aa496a8b0c03f22c14d3615b934ca6930ce49a44289867e0a22985c6532615) (ReplayFast.packedGroup 6 0xbe460a54bd8aaa0f1483954bb87fe4a1c98d94b7a96e35b2a5cc0a3070601244e254b7876242546b251f985360a7c13a8279026e47e497754ad84ea09e40b5816f02ee36aca568deea207440c69483b91bc1440e1df9102a96b1c4c2a18770a9670dfc88c54b182b252aa9dcc4bd277152be030949ca95b12f409f4c15984a0bec60a408b82b652aa03fc07f01162712570c65915c152ae25b92eea953420c8c84f3f828e3cfa93ec00d24f913660a984d8a6bb4d743c95395a72a48ca3e5ca47015d071e3e581c6a94f0ebc9b0443381da10ca8fac2c723e911a629184690a4d52960c080d8a947012c87c499f87c214fc230899ea42712f40c09212a32b03b48ca53bf8a8a1ba41fb93bf246a17d2a3fc3f728fd528637991c0a93f112c313516b80aa45aaa2fc03b01621e6c4d1855d2321430e01b820f2185456e360945e89b31b2426c4aa385b6051455148678b6610242fe886510ce42ac409915b23b14bfe1198f84838b15540e244198b72157497f8418a93b0e0c02289c4a93715747fa54998a7a107aa4bc045078a5252991c5bd2646469a579d287242a2bcaa4ad1bf013116ae1db85aaa92700ec7ae50efa1de4642a48c3bd07663fca156cd9f1b360ab22ddc3bd0b75523e1de83b31f1547ae20a91eaa91b00fc9ce548ba6d2208c9b254898d061252a43c6f307ee521a8d9c3f72365521e9bd847d28fd52163b884890ed9520e1a5948181fa0632a3fc6f328a54cbe370932e941714e4505526982863d3261dc1511f2d30e660f8c390e5e30ea6d8cdb11ee1372e93480ac99ef05446e5412799ee33c42cf8c768247048c093800f079e08aaa3ec1511f4551ee8fc813c8867111421952559636166c596488f82de223c9824e8987fe4952231c46308653a1e25184d49d0b3a2474285311d0d51e61e583cd0f612ac63628ab0a8ef359c6b48648a7634ec41c85475869a1852a39c351027151c620a818101a551be0a78e3ea8db0544723544384e6510aa35c543226151a644c8708a8cf0b6c933800f02455196380880b0e661cd45db54638d8224caa30d0b709ad517e2d985d289a3127c268545da156089aa2dc67d0cfe1dca955c405278924fe01e893f007a4aaa9b9c3590ee5222644480aca4c702b43cd87930fa61e7c9b9514fa4c61072114c1490452453aa2cc4ed11ff113447f47e582a21f92a2bc14302e24ff23f2c6c10fc9515633b86790bf5514e25b815b09e5514620193c4a6db14bc9b6544f85b608a2a24c1f5131d4f3625e93cc9d030ccc7404313868e0c4c42853bb880e4eeaa03c21321854bb60a192ed28911df62b0898683730e1c0dc8032844308843f8877ca437150c90d47f1807a02b4a03879a8b770ecc81d44a78b76129c3f8544d8b4a30faa25c467092151260a191aa8efb3e6c1de877ca87b100ca1e544385860ab23bec2210efa510aa23c3ff288b00f4056897f2581510e1108f91007a482e9059286a88310349dd543f8b7a09240da87d1224550f62d985fca8770de45de54358d0619fc29054339aa22092a17c2490b7a06d488653719032219297ec32103c916ae2c385aaa4f3127c9b89240a4574dc420e520786fa4462900c74921d147d69aa82090cd613c21b8c34906e10f261a48254844308841e491f49c93083c0e2427b836609ea3dec5b326b91e460a28e490f7a1ecc3c851f59c8a47d47cd513b8b6610243f85099887210dc84c510f8ed20dd2852c37d0b72443a31cc34d0e490f261109279079218e2823c825134d354624f911894130534915480f828a1e4616d937e87930f249008791101e505c50480a1134e3fd2504c3c924021e44504880fa276481a3c8d20107921e44a0b880f01424d9420e84210a7a0fe47fb83091ffa0574823480fa85e1e4690083c91aa2203c3c890a49aa344ec6a850478dda478a6a8d2fd086a4d946a8841d208e4fe4184513b904a202489d8f66a14b3d9c8528f908957365c6ca84ab1ea1154e0dc8552a85f28241e45201a40247d41e44d5187fe35422ebc5b90bad50a612493eea83b08140f253e588c244c2903c9a701424102900c3c92402481a97ac2db028a3052903c22f06121072900c22f1eee438e1b190e31055478e258920087930f248f19417282210741ff8e58a3c739844c18e78a34b108c8d2898aa22f20944049432926716cc2eb43c99c96445c20e8421134e14a472383cd045e42f449983c910ae001421a90c124ce0bac71f82db1c75445ea088e4aa0f71b240a9907aa16b1c6435b506586c62baa6e8c4231d01354602a82829413478c412463984423aac8fa94191c550a0e90380a0844349e411082831a9e385c31c90b51c3118e68328e168507088493c82831b3e419433e86390c6e18b415482a505320aac504804101b6018405282550376445c7e080d107ba10549f24a0984aa010406d8061014a445c7e080d102820ff41ee841502d61074117818d105a44e498c812d0f861bf40eb90d5012e043c0d5848b0a72282450547798c3a2e42141c2211aa250646a54221844249e43bc8dd1050616e497a8f60a16b09247df4283a0ca507406d861d216a036c7e083d3045e01041ef83dd00c2445c30e90d5012e045c08c83890ab60a0aa13c32903c937461108ea48ef33e6c110d2790ef208846e851d38546474a8f8d0c123b147762b191f0a273))))) (q (q (q (ReplayFast.packedGroup 6 0x18d4323827504e630244ed8c9913ba2da464e8cab01ca038432c869d064601843668ca3138a527444980870fce2f4c2298ce9194d1e8e0579333046233da322c0f70242191405793330282050c1188cf72956369a322c12104821e6c3ca89ab104a098c11888790c8308346e0438f82620592134c2471ae504866bf836300fe08dc14d829106de0e3c09080e104d10e3e6bf836300fe0a6c148836f01ca09a6a6385eb172104861b1827504e64f4c4f48a1105f629542f58a4c81ef01fc69f40b38762505a03fc0f700fe08cc6bc407f80fe02cc07b812100820a6c148838f045e0dbc32083ff04d237546b28363048e52b499d4641853a0a6c12982751c0a359c6ec8405048e4dd49f6931b1b5a52c46fe426984ee09cc1ff82691ae2358c6e48825105625944d59093260e1554a0e43d18f3e208c960438f9b7a37046b082698762016c5be41218082028c148827504e6018406d89d1138a4b341ee88bf117a2a2489c88c305e604841108dbd045e3752090c233046a36ea07bc0b3008201fc051829b052209d413980f704d2048403080db138a08d445f88bd06de230c17983d082430a7414d825300fe02cc07b8269007e06d4148823506de0e3c1238641016a0a6c148836f053e09d413991f9031204841b18c9b192e0be4602412184ea37646d4816f225a314c0908be48c832d841b183d1930637621c7c29b052203dc03f80b304d208d41b7804101461914320863504ee191c139827928ee358c1d88363071e02d446194c7170a00cc2f78085297e2e321c7c27523f24bd46af4269853a0a6c6f082691aca094c123908d0f4a26ac11a829b052209cc1b78dd506c6098464b81bf194109a602080a305360a4403080db138a08d41b78dd506c6230a07bc1bd0166010403f80a301ee37cc6f085b907fe09a46b2806101b627444e292cd07ba08e4544815702ba05ac6d58f3f1bd509a60da8247295a016c89540f7836a09a41be803f04420f4468c8e051ae2016c1d881ef048e1e843d1879f2156202400a88131046448c1c78391084e4b0c9b285c10b7e196c40e80f728450f46a0b93f50762091c6b340b380fe0f445a68235016634946948d330442346c10cc24727e902ce03f83d1169a08d40598dbd077e08845eb40b380fe0f445a6823501660a4414e8219168e48846f94b47836a082c14e829b077e08848ee8253168e35c25ebcd61252e2df6123924e969b01fc1e880b316fa2d346ea8dbb077e082c9e04b4d86c601fc1e880b316fa0a6c148836f053a08645f38b4c96fb0a6c148836f053a0864322863504e634946938363297e531c5c685ef0af902ce03f80a305360a4413a80e3016602d462a8bd71a4634a4110823506de2df46934bd780fe0f4407180b5014602cc62a8c5705220a7410c829b04162f5c11a836f18c236a41b18bf497af01fc5eb80e298c301fc1e880e3016a028c0598c5518ae082c148829d04320a6c1b78d7f04ea09cc16d8bf517e60bfc6304c5785360a4413a8dbd1b4e088411a836f16fa36ea62ac27504f204dc97780c907ca27125f3c20b1af12f5e1108d8487a301fc0518047045e2f5c4e283d101c6032414d829106de09d413c8233016a088409b8dd51b562df61b192f487a30a6c148822f06de01fc320863504ea08cc1e88dd506c62df4a6386fd29620b6c6d543d184660a7414d822104a6028c0238bd7138a08cc110804d05360a44117836f00fe2f9c1df8d271a360d8c1e84be784420a6c148836f17ce09d41398b5d16be2d84179924f1ac52f9e1238d6a97af0a6c148822f06de01fc14e83dd004a440c1198bd717ce094c62a827504e622fc45e88c311760bcc12f8d271bb200e48e34c559aca37846f98d29080a4dd40504be78442434c6ea824128412f5e1f2829b05220dbc05a80e325de08846d58dd5028a0d8c49c407f80fe08bc6bc807f17ae08d45f382ad853a0a6c148829f05592f9ea5c8061009a2f9c6b38405048e220c60fd08528252f9ea5c8061009a15741ff940926021e944158539110652da5ebcd791a3a082c01b91c71b152f3e10991c680ff01fc6bf43d1848e2d8203fcc6f05360a441b7804907ea190431a836300fe0f4488494c704721bf427583a103b22fd41098d1c87a301fc1b18c6f05360a441b780492972038c064830907a208e405a8bcf06c60a4413b829f04e6046c0cc8529083e20ac4d59307040a4dac0f24bcf84ea09cc62a8be705f2315a0ccc199033a065460f419997ae06645e743d186c602d413a8279026e4bd46dc407f86c631bc14d829106de52e414e827504e60184129807f1ae2091c64d8c9716c20be405a8c0480ff52e4030836318de0a6c148836f009a0e0c05186450c8218d43238309212a1bf4a63807f016a41cc8fc85552986220ca3b8d5f1ada0dfc1e854c784ea09cca62cb7316fa0bec5ca54c38f4253064b29092a96f52dc20e4c6f85360a441b78c6f2982530c6934b47848e2d1aa61c2331b7600dc10591c71bb15306a5c80611bb2490c6b14c6f846652e41b18c6f298201846e092431ac153061b18233053a0a4410c8d2504262fd2637c233053a0a446378219041a2fd613a827317ea02d45a64c6f84660e0c051829d052209cc10d8c6f0aaa41cc03f94bf969a06fc5b94c6f841a31c42f48c6e994309d41398b611936328464b80b50bde) (ReplayFast.packedGroup 6 0x30163808c0497cb1ccc5f24c55814e3152570c2fb15c1359e1bf93ba9acb0ef49ee4d6386fe47ba445c41111152c761678b1c850319741404433896610ca6b0c03d2925357e00b93fe9ab703f492d4d3f8b9e483a359c0a70d650b7613682dc9a6f1ab41f74d33897a06043ea48a7a70a208c3cf840502ee229a492c05b0e26104c30a860f048216044924d2b86fe44ea694d0b90f361e5421a89a3104a49ea693c001000a422a692c3bd1ee1348e0cf82649a3708cc110488f904a223c4114d19880a345e1de9117258133de01f83bd0ac24ec2655c795208d32a601a8bce95df161c1248aee994f239c1294ca186d63dea64ec56b2285326e20891da99330ed49de4c97808a457a637c4050f6e00049274c618036449262bc5870b6610242fe4c538c160d5c3904c098036008404d4c059a262fd4602425b86aa096a5fac73317e930163958cda97eb1ce468b4be786aa4e825f2c72b0e62334a1b8c2cb06e12f5e06d931897a71ba486848298a56127c26990b710524c425c0c46709292df62aa92dc96df4b742f784f496db104c30c86130e26188a5b5c24724c5223e3d9879f111d2da6053914491474ce41b588a296cf51c40c093b900d2503c06b4b658302148a5b1d0bb14012d8629c931b104a298c4b2907a8fcb4ce43cd8799134642dc88e83cf0fc92d7e123911d27e2297a5aec14b159d2d3660180b516b12d1e03093a48aa307f42a88590967305bc8f24b1d8eca2302140c2b5050103fe07e80ff01a529ee3958b94944751945dd4103820604b4899428380aa0ffc1df828294030e0c1f8924a93b7434c1aa80d28047010c011809c8fab104c86647bb885e041407740c1809e03023d8c7bb0faa1ec24e8c07f1bc9224e91e937c9027091c4f847cda48e20949e290ab0f470014850464788262b2a322c20b219519062e183f7249518ee10d80968bbf17a45aa4277848227c207bd0a10492021e3e6826280ff021c6cd808700fe08842ef80891bc2485c03f85df04ee021c11080891b7a4f4c1f280f7015e49d40a092ef1b55177e07b85df104a1e5451d8d1c8bbf03dc043807f044218ec2109287083a280429484010bbe34ac70089a7144637f435c84b1216118ee43c83c31a55177e043807f0442440c9438de084ef03dc2dc920c81130294a57407f80fe022413b82471a6d09de13b85df104a1e540579275028247e46af45df84ee359c05094bb1a3509de123808980fe021c070829d0536094c11d81bd047a0bc41398b5d16d2022413b87290bbe2d8c3b1875d16d62db432682b7269a284c43f868a8bbf0bc403f80e104ea2d7c1398b5d052214e429985df16c20c944ae8b6d16de2b8494f82888bbf1f5c3cf87d90f2a01fc0d2819f015e4a6469b427781121f643ca829d0536094c03f80e105220ddc5b0827700fe0dac0d280af1ab5022603f80e1053a0a6c1298b690112021c311427786d6021c7128d7504d310149ba841e8113021c03f80e1053a0a6c129827316ba08f4178823b037a2da4132861d0bee09d45af83330e5202245b187510ec61d745b78b6b16da1a5c383934d02431f9c44e40898e5217dc03f80e104ea2d7c132833305e209cc5ae829b053e069429c8121163a0644197871316da2dbc32c92a0810f01fc322881301121e6c4d5808701c209a41318b690bd218ec5b2859b16cd09a61248268824309940cf8b38810f02243ca88251026021c090908f083e14f41248e26824302243cd87d31356204c0908a5f1c4e469c1188dd2810f02243ca88250f3626ac0908879010e098c1188640810f021c0448795104a21e440982772636100c704408781121e5441280f7010e21e4987879b0fa6204c09082310bbe1e8c7118dcd0c8e469a3d1c0a5082a12c48ba8de11c12370401e939c8c8f0924711408981ee048405793330f46050c04582311b4d021e09086eb102619142e7807f0f361e544d587d3104a4c3c4e88087011209dc98d84031b4109de1248e1e811301fc2e781210c8a1bac3cd89ab10261f4c3ca8825261e27440438415014a13141fb84b10a82478c276832302421bac39482f104ea09cc0448267149a32fc65a8cdb05660fbc32c8ae10bc2224c66b87e7037e09f2044c1210dd608c43ba807f04ee09e412f8647158a2ed464180e5011201f4019464784be069c14e8291090e086c5e840878e52029413a827304ca27745b4835b01ca0cc40308141138a191c043854117a6069c65449d19c4609248d382311b99204e07b8645024201fc13a82730b862744375861b13b6029420b87a5102605ac04581810f461e643ca87bf104a4c3c70e853902a2269c0d6835b066204c48ba83bd1bdd276e03f85cf02420bc432289d10e521bac30d89db0bee03dc13a827301c22e045bb8b69178a08c434e86591ac21b34999888d0f2a22644129259261e2f1c3898d6e93b702f4070824716d127464e8829b05220ddc13a827302421bcc19881411b4603dc0578795104a1e643df879b1356191403f853d06d6108420f8267035a06c41d78405040a05ac087806f0f4a038404f8d1a93a303dc3d18795104a27441ff84050f321efc322807f1c1637f46b3853d06d6054457c87a493a3107c98d853d1c4120760a1915090270a6c14f84170f4a1854389818c8f4b105c3d290748f4703dc3d181208f4b29ec06b464785e2)) (q (ReplayFast.packedGroup 6 0x1da4311442d84420382068c34b0692034208dc06d02350fae1f583e500650cf603080d886430d2c1bb40ef896e12cc077407b81c201ec06c42e18f7603bc216849083ef100468b41cd87e60e8205cc42d08a50206163808105420dba046c33d05c1020e27f8345262902061638e1f03ee02e4646808302be0c84163821b10aa0234040809503b607342e688d10b46254c4a8803291a3252446880328b9b24ec49e8032864302e4041815f03ee0c842e68c2925b24b3a5a2cb2b18023102595cab917f6165c5fe4ab98b3e169461e452187ba4cb2190c2c723c1034603080d0810702e46469355014614841fc8321065a0a1c64883750c6619949948545238246a41f2808303a23892041c08328950c8629083f9064121de39b872d189917362e685a722ed173662085a917f5148616380b902c632349948209023618c4332866f06420f5429081d51655148602380a3010607440194321858e046c104866f0cca18c4994804703aa02ec0488b2a817307dc724834b1a162eac9aa80b907b20fa409d813f065a0a1c64883750c5e18c4332866f265246a40b481d520d608cc60485cd091611e443b8b3f177e3dd205cce4906962eac9aa832107ae04ec1ba80b902d2189c11e432183ee39241a58e271a164d541ad810f06420cb41438c9106ea18c4332866f26522d143b58b1902d2075429082331eee18745f48607157239725f4c5cf17d218747ba8ab988262ae25f4cf710a564324988452196322cac04884790466148459f8bbf977e3e843648fa8977f2efc5e485a516992d1699482870cde19941ba876916892cae2c888b2963312dc276432199d6443c19082c71c920d2c104866f0cca07dc6858b2b16324b846168bf909fe2fa45f785a317d530b66268c310b46310a58ccb29163213fc59a4b2b86422eac724834b027604dc16382090cde19949aa80ed09820a941399329257212dc92e81f703aa2caa3c3c78705112cae5958c29985a30a2595cbf9165640ac1de9052965714e47cc4321975639241a5813b058e0824337863126520c840fb8f2103aa0dd408d928f0122163c92a8b2a97f330dc61985a517f13c865d58e4906960b1c08d81370036024405d823c99d7389c5d58e49069604ec1ef82c7041219bc33286310642342c30a83750ed6122c2c7886b90d633aa0fbd329058e47840fb83750ed21d9c5a2c1d5091649fa4cac99502a605147e34995a01a051c7dd41f79c920d2c6858bab06420b1c10486652652046c021814123ea2654319935503ee024403d8491168a21ea72ecf751e423ddc7b88bb18a6609a25d3c52b04d12d160a0932924ba32340e8803307ba0f9429141f7a6520b1c08d8043028247d40fb925d168202ec42e41f7a6520b1c08d8043028247d44ca82090cca18cc9aa81f701760f541eb81d102763234712808325b507de9aa81f7058e0824319814123ea119c59f8f75029e3b9a0fbc141174e07da5a0c3d307ae148a59fcb4117622d1427d8b3e976313f427f8bb09c930b1c1b74e27858e0d241b74db584a636d412a4e25858e00cc9948043023532361638c8c989f1cc46274c498e6e3122711c3d507ca13ba3cec79d1ee12eb628292ea96832eec5d685051681388633e867f0ed5387e332820899e30e0c2ba412799e2049c2ce85a9191d34461a58c449a1f0e0c686c5e50ae9342e33f834d288533c60938d110b42324a622ce21031121ae4358c4519e13246163811a9913387c57b4c2d97ee169461648b3991222ca646c2090c6603ba644cc890b32169c2d18c90991332242ce85a11919322664485a91a1933ae6758d0b0b3a343a622c5a31a213006622859b18013886a3d81369c3f16944dd4db99b7241c46874e1d899e13345434ba7899e13345d34e0b868e0ba25d5c2c7068e082431782e883ef2ccc5d584cb177101a603480d083e707dc0f9425b83ea033412d46a18d42226412492589c130edc43c9215258538162e583ee9c0308840714dfd8d7224ca6c5c05b076e362c9ad4cab807a4672598ccab24e124a601c892914752cb685591190492004c8ec4b2782ee326a327c41700c2035404c809b13b603fc9a0428596620a14595864f0d150a165988dfd166219bc5938e01058a0a14596868a83e707cc0194b2d8c9a0cac5994b2783b62c6c5978b310b52167c5928b2d0a9a2c9c1cb90e50bca4d445994b27964e2cc2700c66f16362cc42d4859f164a2cb42a6857b072e2c9e95e8b269bfb4b9c58f4df38d5a1c7a6f7c3f709621ba490c84f3086a05044964dd986fa46f26e9c0a5082e42ca6e6c6e909e13726a5480ae8e2f1c5c1aa852283930f6491b41c3839200140e14cd3841a084c72e40c7818e421411241bb8a9e06ea65dccbb05e6334a6e0c6430c7a130a6dec0371c9136ee28a818c9b7336e46458597191d36e62d2859f1a1536b60278039217d2bbe2de8aee9b570e0c8f491a29b531014447935e8dbb1b742ee86ef23d9369e2e1841322e9368e29c8a769b43185430781ff0b21366e8b988249b1748549494d7fa1de4a0a500cfe5140123c616281d511e135e622691c09aeb027c04d8065237d2f9e12890748dab07d45f346d18da2189436a4d138c1a433a602c34b03210f861ef83e10d6d2fd66028d1317ea33726b9d2d526c935c61fa8d6f81b64b326b6c0370416428a6b5c1511ee5) (ReplayFast.packedGroup 6 0x16444734c7d9b4e0fcc1ce4c798402164262dc40f093e446a618c8791fee4c447fa4bdb8bd61d5c37f4b6585a23c82146c4fb113243ac98a828d25352c76165895c95c31cac34b8cf294fb0d2455a48958d561bf2426c6610ae920c64f0873913bd1b4e6b5912b1d851b46053806318f11a3e25e841516c9152e079833704b111762118e271062110221fc64d0e6e1a2a1b9c75b1f8d0c860f38b1d19f1079e3328cb90cc6337c32f8cfb0d1a1a3c190843f1992079c17882fb19860d1c1b9443f8cca32e41908bdb056a198c66f826b0cc233bc32f8cfb03360c0467487e30fd21e14875883308ba11cc67384c90e761b3a190c66319be0c8462d865f19f6123467384c908f6338432591a725690c86346868f087e0c84664443f8cc6337c21f80fd0cbe33ec3328cb90cc233bc1588e49037e31f49708ba4887f11ec67084230cbe33ec2468ce70992199465c864b0fd21e14419889526ae10ec618843f0d1a199465c865f19f60d2c1a88cc919864514570443f8d1e1a343308cef0cca32e432f8cfb2162332418091450ab61b420f3d177194a199465c826b0cc233bc67d865717b60ad413f87e30fd21e148758833112a079c22e847319ce1324974843f0ab61b4a22ecbdb0cae10d453e8ce1092619ec21180f510ea11744c585290a96101c24f884d0a15079e3328cb9056a09ac31891a3033a33d4673847319c219ec5fe81e70b21469e07980f917b611ec670517786920b3c1bb514585aa123448b8ce70e7633ea621c5b9188525c606680e0929313ac2bc431b825e0d4418d42e7862e0b9a390c2cb06dd1c660b092fb03111b9e161831d06dd1ab625884f28c3f0f143734601a55a02ba28dc6631f8d146633d828f1076117a05bc753228a02dc11a8622816f0d343a98377052a02dc07280e10a3218e412a8b468a33182c3d240b7a28a0c8c1878753069a0ddc14b89710a32146c6228c05005e145c4cd80b701c1146e28c860b069a1d4c1bb897105960a5c8a2832506460c3c28d87230a2e14549e686010c3e18144cd84f307061ab44a5859f12551ab642a8235044225247c04601869a1d4c8a2832321360ddc14b85190a361c8c28a851712e20b3c300899b1236254c0d18ac88c031d4c30f451b8c12180438c86ad031914661a6875306ee0b3c84d9145064a0c8c31c87212576146c28b85190c5e45da356cad50c3f17b4311451b8d5a1abc1a6875306ee25c431c851b0c3d468e33c81f117f9467644092e6a2ef2fbc24a517395d226d48afc5a515a5187e1f785ed0c3d45163a98374916711ac459513b929a4f82899c60f03fe1852896c3c51d8944ae0a98e9ea18b0fcc1cd50858aa216441c38032911f1014447841e96d70d8c0a790c4844f091c5b585b9000a000411390851105449612381772409258e24989630931448e2e183f7082e4a145608b431ba53c860fa8f20a22f092487650cb807610146e54d0199fe340439c8cce98af10d462b4d0987824a22378d3d50de211149974d07848e432a66acd071a121ce466a4449968611247f29252a21f1cdc2648ae0a2070b4416984989b4f47a46d350ef85860b2c0f250e980022bca868c3b32305433e246809ca19b1b5c3718ac0879f0f3c2e94c439886098a864c3ff0772488a85fc10108cd152e32a86990a9618aa85dc52b093e48e2675c5b3080a09344448005000233ac8ec4af3876e2bca3fcc7f912a942ce8f2922910f129ae0668a6aa1630c8c1b950a384264c726f7cb43235115062a08dee993b41cc64e92e4a11f276c0c64fbf848e3efa846ca8118ed42266e984b50966472487b488b8b0e092499148678b0e0924433483f8aaa30ca043c0872669015e125885710c2268c02b883f0f9e20ac44582650e6a4a0a513c5b9144d14de29b8420a0f7530441247a38f4602b2838d26d01a52b2e209861b1595411e02380ba89cf133418286ce89b7139c26d4bad86ae1a9492690e90df2190437b41938ca22eb40c9868a9f8f0b3c460407b80f60392790c355283d392632c830104f918a621184408c4b01140f986e6887f1894314843e89cb13942a3489f8a0a0d145d693151076227a164c66505910b9e09782e68217042c9544e2781ea045250cc0f50846117450c811486370c6c8f946cf8cae09fc3f487851066225421f86290d9d2df621a8b7c9c4b50e48844c578aaa0e4a410c3b525f11fce2de84091041030684480c08a13120c23e87748a0714bc28440c590ae20fc62b4057880616cc42b883f28aa21843e7879f0496222c85480c504ca4cdc19c927d0a06015c34f87f29c3f26ac9ec4969a12625a44414df980fe363a6d5c07f1bf135364748d0b8e662382675d085255d324603f8d4c989b50243cd4c49848e424c9f8826298871f64620d0ab224530f607290d2986f0dac49b4c33a422424a616c8d31857165c4704c298b3a2b6a60fc221011237925c1c03527892dee5bd82f3170530261238c1f03dd300628c835902121c8c31f846697fb0d04079825897f715b46d54bbb8c261c825dccbb717721cac5dd4bf980ca026a1c9c03d07252fbe1c2838307aa13cc2294beb986a31246234be98d6e2b025adc72b16b52efe6238bff0b5230aa5d5c34906ed2d7e1a6874f06ed21569e788551d4d25462dc8b5e9293051c7a5493b9aca4a52040c31d010121560a38e9a8f77))) (q (q (ReplayFast.packedGroup 6 0x1ce439d8ac8906f246c39c88fc838320dc2f581c09e4329b448989a0977718142c64959852a4362343c38715e2244c4e341e7870e3c8452441c183ce20dc0e083b1070e2eec343858d0b2218144ac91ed0b4a2b7c3958ae2a3db0a8414a83b116022c14397837714a1446e2d385a915b525662f488368d130a844ac468787620e0c5748aed0d121a1c2d4873714da2afc24583c708fa11c448a806d151e11745544bbb83ce20dc0e083b117762ba48ee8aed136a1cac165895d15e12eee1c38bbb0b193f861c38ad3122626c25ddc387122618144df89c30e56271a0f3c83707620e1c5dd858d122616442ca86050d760a5415089171182079c1bb8a55133a291452c85a70e5a28d42448a4083cf0ec47f081e704be27820f3c3b10e761cbc5688ae30912169c0f34fe193861cbc4e34c2d8706402c7f08f71041a0edc92989a0977720dc2f58361038227fc1d8838315da19645dd8af10e5a2afc246847f091211cc48a8a8f14da2aa415a8f7d077611725ddc1c1106e214c52480b711a9214e1b583b0906f07041c38ae71226164414a82a123da322441b8377149907060e08853223630b45dd525583b2086a5ddc1c110a6446c8f7858115b22bdc52682cb0bde0ec41f3838307ba2bec0ec872b2746086c57f82a103ea2eea8f7d1ef15ed446e8f682cf1499214e0e083b12236214c9028ad9137617bc2d08afb14e61cec2448ac4a40b166c4dd511b838220dc616c59715ed20de41b8af690a70b4c8f6483786b60ec434290b30bde2b622b2c67f0d4a2b021b8ca510b2e29120e0c1c124aa17a42c083b10bd608c42b2859715be1ce431083711489159692a85e90aca30a491c88e08acb20dc92a81c103aa08c42f585e907620e0c2b28adf13f61cec1808abb20163dc424483b714d1159692a88eb0c9620dc0e081d50bd606f42f485cf076200c400e8025005e16642a4856510a61e1461692390912239439d88cc985b30b44f68e498562392241bc58124aa0704118862106e207540de85e914a229142cc854922350dc61b888370a41446e2e783e707ba23ac32586630aca214c3c2911b0fd60dc430c511b93d228d451c8281091e23f2616cadf0b3229e20e0d255043a17a40e08c29012630b2704c3e707ba2c741658bab0c3130a67048c2914d138262cc9204838349542f482d304360a8492f88eb0cc618bc32590ff06c20874036858107620f5401283dd0c42148439191c124c649b40e089fb2236244492e8e091802036288dc383091a446c55d41c1870616644f681c11202123488d8a64838301b41c18f5d1efa3dfc70481c107fe4f143038ea0a4db29742cc8a8aa4c723ac331864b06c20874036802507ba024c04a90d3115622f44648e0987060ad47be8f7f1dee1174704525d93f62a2c4888aa524b70ad422e52558bd20e0c2f592550b36167c2d08adf15b629a41b0848313f62a2c1598659078e11dc247806d154a11744885255936216642cb89a1137e120c929c9a513860f941ea8383091213b44d684c91f01493e2cf85a114e948f62648946a4730e0c04983c6a46f29d453c872b14fd20c641889caa3c7478c4e14f2b9e5622e2908c6610af548362478096a40b165c53a51f995ee2b9c8f7c59f137547b61f383d5122e230433085f48c6b0a4431a88c0a3bb477457651e3933a1ce44df51dd95d21ce452451db95da16844e151c795da469e580859f1385464e53a91778b3e29b28a2ca3514ea1ce453c512b95fe2bdc3998a4ca23714ec29e9020a1672bec57b8739149940ce5628afb0e6e2bda804caff0e5e2bea7f8c17723253e5620582269a231ecc855946687630ec47578d111f2a511c7cf47e78fce09fa795c59f11c13ca61f283dd2809259e4b3897b034e25aa655c05b19553c86489899c9d130ef480f43b187623e7a738c9e905f62842706c59b14d935ae0b790b292cf06740cd8a4091f3259c50f819d11f10ec61d88d1187063e221d8cd110762188a4fac681054a0aa433f89f48dbb0f5400e832301750ec611a8f7b06ea0d8c36e83b11ad608cc49c8153130640226b5c23506ea3dec1b180b511850ec636e8d11076208d41ba8f7b06c6230c05a8363146a0f941ea85eb264d1b76688823506ea3dec1b188c300fe0f941ea802b07ba383473886dd016a08cc27a84f31ffa35ac21a8529007e4eca738c3751ef60d8c461904502a602d449c4d119a2208d47444d119e4229cc74488db1ce208840718091123202d4017894f032a06844c28a4d061e25146884e7191b63a247908383203e40cc1ff841d104e225c1178f291fe23cac06d8d6d1ce13c861c188db1d123c8480f9033077239c406d8f291e5542c629c888e9e530e0c80f822f18123fc2790c3b10442413c79b822f04323ff2744cf7b06ea0d8c5264e05840a043c04b4d6b87063e241d88f9499f70e0c49d93ca8f83225c3e04cf98cce15d202cc00f0016421c3cf805897f7105405284bb1c09077e1f98bfa83a307440ef803289c703d416084e30d15251614b89449837093494c4c15982a0bcc1808c1a99eb43744138e8880b305bc02c427984f203b49894cf38da605a45974a0b94163e5c7cf852d1f3133be47d81268da71b4c0a781531d4d339e89988fb0c1d33860728b9e99bf12ec9894cc9848e3ca206ec0dd173d330e33e84909973084c5aa4ca58542) (ReplayFast.packedGroup 6 0x11fc54981c1140611cc244848d155a29cc48c932f056a4d0c35d89bb15ce01be03783a31431097657d872d158903ce38083b107ca0f541ee825d01e612242418477159a13b4559851d09f614ec7d040f3909a09740798a7884bb21346fc83370e020ec4396828115760c34246884d13f6122423f8a8b12220ad453481c108e62a9412e8fe107460f0450c425d87060074012820504b90a0634b83b10e5a19dc0e086550956123c2448483121a11dc1b08a8715420a044fb44ab87621cb419b84ab127a261428d8a86930b11fc1c385a7134a244c2cc8a8e927b299423f8a5c89571a5c1d8872d0cee07041c584ab14c90c3633e83e707ca199456086b7061a0b22255c1c107161954246836108e624044f68a610503108c13585610aae4a7414043378e0201ec0e083b1266e11fc5268a39066b21342448a45071628d203dc1c107620d6c03d87010e5e4cdc9319009091211fc4268a7915320e2c56f407b80f60cd458083b106b60cdc8a284ab0b52478a28cd0b303da07ac8ee9297106112ae58083b1228a0e1c489837b8b3a477219bc07b066a2c041d8835b21662c245dd91dd0b3e478c91c88e4866b01ec19a884d15f50cd603d8adf03820cd4566848914f20e2c23f8a98866b01ec0798a79091e069c48f40f395be07041d7838b1532198c475929e80f70ec439d837b00f603cc19a92931486314c31788eb13090cd6079837b00f6070423f83350956122494b869908e60d5c3058c5325761c9431786950d6213e424688eb127a31d419b8a21134a2a3c4828a830a32285a510c38b13622b4c4888aa51442146615c81ed01ea0e8c1368518927b268452e8a691202298450a8a6d057207b432b80f50cf6108c136833325a512ae19a81c1265e24f219ac3b1070e0e149a186610d7612344269009152626ec48c8ae708e643d432b82b90cf207b45568a2901ea09b419982f704b21f8c13f8361140503ce1bd807b07620704079833508fe12ac64f90090912213434c4c9f83820f9c1ee92bb0912327c35d884d0c25327e64f8a73134229a43028e0c993f4cbc3028c9f071626c42d08ad2993f49b454744ab83824d0c2448699095618bc475469994fe2b8c1c58a9c866b0ec439d81c1070e4a4c4e98c01066a2a8433d869926860d844758913157627dc3318abf04d60ac454381f107162994247890d01ea4bca34cc3b11486261494940f386f601ec1d8873b0d324a4c52189d312f603cc4c2c985109a2aea4c2c9ad1776166c55f40f3866a0ec439d81c1070e4d0c1b088eb12262aec4fb8663157e09ac1588a870cf207c41c58a65091e03cc486469986f61a644c240f399d203cc848498580f62614246819b123124f62448a728d330dec03d81c100620074012802f09121a6449e884d11a20e2c23f89408d330dec03d8489004a0f7406c81c108fe33f464f93430d3223241c588d299fb1a64463484d8bd2213264fc489003a00948678383127531d64be838b12e5152e15d83870a96468c0f588d5122622e241bc3871e4101ee1d8873900f6254a34cc0b501c101ee34c83b106b61ce463a8837076201ec1d8835b0c4242ca03dd26306b642cc1ee860b11c202d403d4c7587621ce434c819b13111a661d8926321b20d6c859873906b2497c9548515180231d43058a2d0e462abc8ee8cfd1062327c136869d03e21a6448d82bb01ea09643fa87e31b2a139454a4d958e720e0c32b84230c5633a42a48a0715b607849d1469987620d6c85990d924c614541ac80fd03224ba4970825f23c512ae1ac936686f705041d8873b0e720d6c0e083e507aa0dec96a90b321b2498c996934109ea2a542678657177636547c68d9723ba0ecc2c291451f2e11c41ff84ab155e489c34c91a4a6830ec439c934121b14cbe56c838b15254b560e092d50912523c9a852d586c2050499792d506060ec439d835b1c3a3dcc19881c107620e1c1c2929321ea198455d855b0ac23e8c1188f62a6a30ec439d8a65091a0684480467187060e143388452a68312040d0891aa5ab11fc96a5337a526296452a872d1481214e4298a4c8c6b18d42b2532f87ca0f54279847f09e9290e57d873b158924864908a42a65b0f94017813d255204e2931d2630e721ccc58453298cfe1a94993cdf9158136161c18d84a64737e447f531d80da0f1a97dc38707064e1a426c38707062132977cac50e7a2bda975c5a5135924864908ad10e662b22490c73d0e6a2c12429caff0e6a2b120e0c8530382188c4908a4ca5d300941ee80d321a6182c95d4cf1870e33c296dcaf715fe1cac57d52d98e622bda96ac3e50cc62fba967c3e707ba4b0e1a494748dbb1b741ba52b58692094a956c95712a61cdc4a352a98a2a25b25ddc38717754a8679588d492430dd41918920a53f270c53c85a715bd32266448ad8999333244ee529b870e0a54165859123f124860e089210c46253a490c1c1070600bc1f2830f027a188c490822f1eba3e141bc855d15b14a6694c929b15a21cac566529b8e621cdc584529996022c143968ac893ab0e0c4ea89c9037e3d7294bc3870b294a567b882db1f894a4e9498b090e6a2b32949c73b0e5e2b4286cd0d916021cf4566527b87ce0f541c383830bea08c49085263960a1cbc5804cc981b2332292fc3b121b21ce439792bb160933261248cc8a3db26ec1658a4ca1b3)) (q (ReplayFast.packedGroup 6 0x139c88789b11436250c1a38311156926c68759359051a2644518895b025e520a4d6c095003a009467d809701361214464499d95b6167c56945a1935a166c55d427d933a270c1c189bf0fce0af42cb868b136221fc1bc92fb142606f44cb85a104f9282627c84fb021226a24f0c9e1252e2bb24fdc9bf0b2e26c24fbc4f909f60424465499f8ca61fea358c6b111c116862d089c2931713fc45a498587ce0074015802507ba00bc89990850c1d1ac604a86b092bb280c57b8a93056e4d3451b92bc927b23f452884e3147919be3378e70924b19f433f876c918f2bdc55684e3123121d657b8ae70b2e2b6241ec3870b21025646d809511c920ee14b92e28ff70adc96492e68d9f01bc3948ac9152a281c26482b106021b3a084c3850212119a3f3c3870706192c32686550aea2b6a160c2c10d151eee16082bb14a1026632c864d140d025604c80950fce1eec04c809511560e0c1e3806d00de1ca43b1847111c2232c3c0c64d09c502663c08387122637e404c47e3a0e2434a04cc70107ce0e0c00e802507ba23544638cfb01321f8c3fd8b650c3222ec2fc88398b7620ce80e83b7204d1fee46a870107060e1445a8f29217e232c1d1850520360ef481b47e38cfa1f8a3f3c06f070e244c3b287fb0fcd20c66148fe114da168c57447fb80de1da43b282cb0f021a5c3948387122637e4018801d004a00bc04a88d511c2233445582c1087e21f444c80830fe622d445d834b0daa232c27d8289034622fc1b7831111611fce2fc92588f0301bc3c0806f070e244c474874b0ea21eec3f38095870602523ddc031003a009401787ba812b02541e347e791aa231c3f1c59d11c11eee46188cd034e22aa3c0c75311d11b7603d83850212119c2a1940c80f701ec0378a54811b01bc0468b088d6333ec00e80250d13483404d467789fa2ada337c30105ee27922d0c9970602267228dc3870706484219fc4b3067d14661a6851a80b3050c02c4073807201ca146c72d05190ad615a827e8a270dfc3f9451187762bba253c03d0721020e396808281f703ec64643738cbe0dca22fc34d240101be35c806e819303249fd437b881624921a0d08714110cfe31f899e866f0f145b4433587e22dba190c40329310c7e20684a6859b52c49f341ed870e244a07cc8e500df03e41d8806f03da4a6481983e507aa00bc99f80b706ea4ab427986dd061e0ace09e885483db07b4245808d01f20b341598923267e06544ad42b3859a0acc07c933f016e22ac0ca88b0859b03e4166831f267e4cb218fc2cd03da0acc07c808d038226441ba831f0f76023407c8375046a0384474431f84420604a438546859b03e404681c1059a26441a5894506ea06240c68221063e08d44ad853f10a90c7e99f80f8859b03e4159895d016e4ba44a688b4856703e4046806f15fe0d3494d837683db01bc0f68af703da29cc07c808d15fe0d3403d83770b5247b20f6c06f01f202341d8838703da2c744898b05246e167457841ed80de07b45dd82b3137e26842ce89b485672eec8c98bbb0b521684574425d8a2a151a0f6c06f011a0ec458292370b52271a037c1ed091207b423f80f9011a0704166825d06421a6454e8a0d26861aec239848d138e2bc455b8923056601ba166c0f9051f0b3c5af41f191a6231c1c588c883db07b407c82cf011a2d7c57f41ed81f202341d883e507aa0f740f681f115a20c84241847709da2a7428e84c90a6a3e820f8c2cf12b907b607c808d1f8e0ebc42682cf0382198c4ae869881f3023403d8a5901f229344268bbb148a29242cc807b01f20ec40f68a4107ca0f5451a8483147213b4264853d1f2d07b607c807b149a11fc51c8335038103e603d8a510762023452c82cd13d2196485982b70e6e290407c896d14220bec0f881ed228907c62388547147a131423e8a3904fe262c41987e881f301ec1d88a510e6e290416689e9056e1964135808d14b213e42888515147a25ac07c81f114220bec1479145066e21d418f433780f6294415b878110710c7e23e8a38851f01ec528826b056e07c450880f90cea0ec4147883d261214642ce81e6851f03e40e083b308bd07c607c807b14a219d41d890b3011a29641c383850d6243d41a98c530c0a20c48ee834103e20a3c41d859710ea29143368a38859b0d8403d83b12166023452c82cd0cde2eec1b891dc859b19fc1398ac1216629445dd91dd06e20e0c9d181db0b3e478a0f6cbbb06f5047e2f480f383b20de2046c07b07621c04079929925b60cdc3958a51063e02341878374811b0ec43958a070d2e19dc1f28387004a0f740178a2d067e0dd41918953027a02344df82cb122638245d5837715d2277c1a585f91312036408f82471e1d02364a282fb0cb20acc0f689df03d60b341bb834b131202343f387fa859b09ac14982cd12364d3c3f18bfd0a2609620f6c2b305f609ac1a4929717562ba416681ed12364d3c3f187ed04b20234289c0f51312144c557431f81e601ec1d883370e562944344831f06e91a2616183b10e56254c1bb8945069602044c481951235146e1f383e5054a0d1c5f4433780f6295419b86890a350cde19b8aed01e6469a28dc07b14aa0ec4079870125b60b2c10d8623095708c41ba433780f629541c386890b210c364e182818b4a2b7a079c701066e03cc12ec273061903ce1d880f304ba) (q (ReplayFast.packedGroup 6 0x17344dd45e5819a1a4a2e6c91315cd06563aa806f069a4cfc84d894512ae4cb448f81951b7626322bec3e50cda2fba21fd1e721be4f8a1b8c0b508590c6e19492d685cf080c8df41f18cce159207ecdf90e96285c03d408183e202045398125146a299418d8095033e25bc07e92e11342097c173431b94ca0c6c51a42e794d62732092ca3514ca29fc39a83b1024a29d43b782e70637069c48042e794ca29fc018801d004a00bc1738a5d13e606942e642e7857a1cd404a8031003a009401792bd034a21f42e68899033e25bc18d8a150d420a244e684f91ab5049639a83b100620074012802f0eae29e409282f106060c0417b85cd13da28549928901033a0b9c4b741258e6a0ec43ab8a79024a226c431869720fa29740d38487120104969a4808309f213ec4b7810914c102060f88081024a0d343a4909b1bf21594334865f0935049604081f114ca29fc539875f07621cc41b98a74810329e403780810ea629ca040ca7900de07c404089a106e20494536437186e229e4037857d14fe299453084fb14f21a5c037872914ea1dac15f9297087e273443e834328d10dc653c8a7f0d2e01bc3948a6506e229b42be8a750ed60afc94b843f139a21f41a188990e12020c27c810912dd15f63b285f886e329e40378125a49e1d94539408194f229fc34b806f0e5207c45328205059629cc6fc8765106e29d43268125010221f444c87f30106273436a896e81034b9c16089ed12020404040412594ea01bc3948a6109f60dc444e888125ce30a409289ec86e31a5c0378729012a1fcc1b88705139a25bc2fb825a83e307c45394371868a141498a41f183e226842be8a7523720dc4534457d8ec601bc4858a7889d70c941ba41f183e229d43b190ff00de29e20f8c205106e1a14275806f14f207c461444eb840a20dc04a87290ed21d743a88a3514f229fc15e864d0d2e0ce4345887d11324d2438387f30bee273412d896f0a0a298423a819b12010dc60f88a7900de1da451a825f139a4a5c8bb41f1812a37e43ae86670bca15f41d8856514fe1ccc51a842d045e0dd204cc95305fe281a04ac8db09d602641b881f1119237e404a86690aca28b42758d4d07610dc623f898a83e310d427581c106e2026434c848d10f607c234cc37101321b9423986fb10f610d451684eb03820ec4469869907161ccc53a46fb89d6026404a83850d4a1bea43dca2d09d60ec468580950cce2822372c371086a236c27580991316125a1b8c0990912122c04a83710dca199c46946e5945a236c27583b1012a0e1c1c186e50e66343456d46e59bf202542b286e515c50dc61c38383003a00941e38097122630ac46a41e794a20dc452285a503cd1b9646d809509df0e1c68744eb813202543ae88da863309cc3358648813302644618031003a009401788cd06320254510873d13590c6618c809509de13ac4648387070a0ec437286d910f622f415888ab05e622fc13a831b21ea192445a88e90d0619f4465819311c122ae04a83190db21b9437688aa89df0c6404a83e507aa22c42778669119e0ec437686d910f622f417f88ab9bf227da43dc09506321b6437286ed070e0e14139864905324eaa358c67d2911152e54a8a8f0b2e2a2a196c4fb15590c6604a801d07aa28a405d832f01320f940188385004a0f7401788c3119a236c2f58bdb1462238439487470cea0cb445e86b104d64b9c355831b063221f44a488b50a4622ec87588c926b2152c46588ab08f221ea196ca2911b602541ea801d017628c43a388e90132230c1978bdb11c21ca42f58031005e0094466866b065a26c437e88ab11921a5452193528f0f4b9c345865113dd1ac6018801d004a00bc46688e111d222fc35888bd0f0e4b9a569c2bd032515f61c383830bca15f2521c33910fa22643588708946f4bbc5264a31865e2b92467ca21119d28a65148095065e05a2516c099118528a604c8031003a009401788c3116206944664a218132230c04a873514134ca447449f7806200bc00e8025119a02541f28387070a0f742b2864911d228743588f7488bf28f427d8a5886230c444e34099812a117c464866913ee22c41ea801d01760c941c3838506ea282450d86490522026250dc299054a0dba504c3e5005e1aac36c8a0894334b645624a178cbe1592504c13d10b927de22f8095119227ce33489b187060e14275845291cb281c0df8ada91730e1c1c291f919121a042fc8667221517e61c389850b19117e2fc80951172117c47288da935b197c47048e5812a1a9433f8205070e0e146fc86050c92235432f8f2a917323a446d8095070e0e0c45c86671a1922e621a88b911ca233c4c588e10bf21694469498b8382213424481f091cb0ec404a873106e6238245cc0950ebe236a358c9f7131517e62fc88db012a1d7c31045f9917202541c385f912261d7c70445f99172261496782cb012a1d241bb44e795fe17e45734311941213fc4af40f985520a74866409985360dba04ac0951172236c04a8cfb003a009404b809b0916123c07c80990ede2eec9504099812a00740128cfb012e026c23c81170232123c24588e501f21ca446d8753010202644d686b107ca0f7428e82bf0d1621f443f87ed10c6139c18889f3051a2832273c3e507ba14745508ad1113e25ec1a5948306de0474178925115c2287c09789468623) (ReplayFast.packedGroup 6 0x218c91c82af8bf247e209ec863012a0e0c09e820381220f1a09ec383078e02641f286b11bf20f9c09e820315820c3c35b420381320f941ea84ed063604f441b8095011a1dac15a8df907ce0f745338a1b06de2b0414b8295055e1adc18e836d01b6080c2f288450c3a17a4274420387ca0e141ee913b040513a600e80990e5200ac012802f0b9e42140cc854b04122d142658997251a270a1b6c01d0056009401786d306aa254c8428b2a863b0f941c283dd02c604bc101413d863604f4161831d07ca0e141ee836f05460d2c101c523170104f63178095013202341f2831b0ed60e141ee802f0ce61254101835501b60db41b88e0b027a44ec2918467052e439a1b6c0990bd219ca1aac095064f17a4216420381320f9418d808d0ed619cc24a862d012a0ad46fc838507ba0db4193842d01c2186c98f8203019a0cb629191d308cd080e018802507ba036410191b102110c9e04c86730bd20e0c117837886370264046868d01320b3c33e83e707ca20dc1b7830f0d6e4c9a189c38710ea244c64441f1924e0cac0ce88ec837f0e1c1c18cf88327069c48a418987ca0f7428e8f75158a0cb457f409983e206fc0c480990762242c4294099831206fc0c9945b0cba06fc0f8818903261a8443180951196024c32f8099006200741898cf106360792189c313013241a404a431984ea1aac45d4313831206fc0c9945b070e0e146fc86da832717ac0c9431183320c44104c99d0b4a166c574419995764bac564419381320dc404a418981320c9c04a8df906ea286c8668370813306fc0f8809903121a84431809509d23804049838703260a84967858f23f1064e04c894f037e07c404c81890d420c941b7829709d2088418983e5070a0f74017813d188a148c23384ff1eea05147a9418983121d6c04c81bf03262b140d28a4c832702644a74189813206fc0f883b109d6214a04cc4e901321d5c3114099837e07c404c83b109d6248204ccdf909d206fc0f88863012a0f941c38385005e082436d88cb0122088404c83190d561b6409e83e5070a0f7433893ab092a0a5c4a686d4813308246fc81bf070e026471186d911fd0266431809501220e146fc838704121b6c3af81bf03e20f941ee8099054606241aa834f0e2e119c27f8f750c6a06644b5418981320a840f8802f003a13a40158025210a148430e409990c606fc0f882b50ebe00bc2748221070a37e41c382090db61ca41f283dd032622fc04c852308ca462c0c4435d92b6069452c42898e160d741a189ca8133007443181f1037e11ac04a8091005e0f941c2802b004a04242338139054e42142778f75013234543c3887d11321a6414491f311f113be1f2802f02720cac188853306162ae44a9432b928e24340d08a408327218c04a8091037e07c401784e9044201b41c28df9070e082436d875f0e520ad41f283dd0a3a064c19584fe83270f941ee851d005e3dd40c9832b831604f435585790929064e01783e50272064c325862f127a1f8431a419387060e1444a84530c6a064a104c4e9037e07c4431862d09de0824195866a8413218c31684ef037e0a6427481f1041219ae1f283dd143a0a941558683056a00c400e81e50442064427f8e151c06260c6e744e98bd606fc0f884e90cd60ec41b988528cd719f432ecdf9219913a60df81f10d421b941d886eb1bf2286c86641bf837e218c244832b0cd613a4478875d0516078464444e9837e0cac9d583b1037e218c24481f10586232217fc13d10ba253a15ad23901290ac62d28ae2837f218c1c183c710c60254049806d0562122c0f8848908fa11c46fc81bf0ec20c9c1ba41bf837e27a450682b5140d06fe17f887f110a284c3d681be856b1ccc1d8875d117106fe27481bf0f76045415a80f5150506fe48d88f3261606fc45f8910856b197404a88bd05690bfe2748095116a197417f87bb0fd21eac509827f117b0bc483542ff9246246c17f88fc916b2a5446192e68fd31fa452888fd147a0adc71347e997aa1734713892305fe246a2e6cab7155e0bfe39992e68563218c24588b5117a1734355847d128224c449c88ed0cba0bfc15882b50fd21eb4465806d1c4e11c44a148cb87060f1a2e6c8b50b9a218c45a875d09120ec41b5890f03cd22f66fc88b503e222ec45e83b11193242c89548c3953a2a543998a38917b07c43ae89851176218c1c188bd05522b0433383c70eba218c04a8093191122f64318383078e0e1c2c7875d1176218c45e8094917f199c1c383830bde15d245ec09323f122ee33e865f158122d63b084ea916327a44cb825f13911d1e04a832f25ad18d617f893105ea279217fc2ff05e624d204cc09914a107c60f88747121507c64318095247218d46fc81f1191122ae84291f88c6b197c3a286348d9b0f941ee870f0a39196632c8e4925161b3244dc3e707aa0f7442a8ad50da521ee52a89e9060a24e2185c30b1ee1218ea478080906f0a6c28c419394a228e451e8a5912d634540c9473592e6249c267898c8bcb02541f2802f0bca04e2398c5a915ed1bee33384ee8dcb286457f46d58a46119a350ca370ee60ec233bc387223630a44188fe11226168c4df44ff89fe2b4433b899089ff13fc4bd84fb12ed13fe27f850515411a665688923033a2642349c49f285d173652681a112310c661c38385063116a61c385a90b3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa36539828d158222ec3338676851b0e1403781c1070e43341ee8a73011a02541f28383003a009431786a5127615d44c285f9032e124c04e81f10502096c196428189ce27720f8c06f070620ca0cbc38312760254047810e811b29cc140806f070607c46f0808d070e0074012847f090219dc49d809d0cda43940cb8ac0850301bc1c181f10b52378404681c1202e2bdc331846d15821b3480d8533158907c61db80b6832f01bc0e083e707aa0e1c1c186d70bea07642bd409980de02640e0413d80de07041c183850cd2114c36c8ac0816f01bc1c18f7e81331c344c2408d80de0e0c6f18a73076e379a040cd8500df025403780810126218a040c8cb10c501ee90a83aa80df023405b948f010201bc2448c8880df0264037807b016e249404683870eea1dc4346810f0b22163414e870d1581043e56c920515cd02de05b831d00de04f40cb810f0346069c49c410f813201bc03d80b70ec6065c09e810f0655065e04c83e707ca01bc05b80fd1bf219f403d886307061a3456086b70ec60f7423b851d078e0f54276813d012a259c097818b01b60c5c0b2413d813201bc03d80b70ec603f4046872910c6123c23b8483123e243449189111212241432b84c9051a1a5c446855b0d9502de04680950706218c15a83c7012204f4037808d03ce218c15a80b700de026403d876f177602340d385a1157d02de431809507060f1c04882b5011a02dc09ec91b1222169447940b790c6026415a808d016e270c1408b00816f218c23e82b5011a02dc5458a950b4a269205bc06f0f76025443182b507060f1c0368091013201ec3a8847d08e202dc394813d14a22c1455781971c4e1a5c19c8095070e1ea444c8ced0bee163405a8ae912e21fcc4ef41978342254a09ec863056a11c4046813d13521694552413d90c60e0c1e38657013201bc03d806d0e52138a05bc08d016e04f40cd809900de01ec3948a39147a295444f8a58827b25f44c485a512bd02de04c806f00f61ca4482891b11fa248c4848ad311dd023604c806f00f61ca41c38383011a146c2bd88630c9602dc3ba848b08e20f1c03688c6816f02341c185e906f1023604c806f00f602541c18385011a218c17f813d1bf202dc1e3854301221ac43b787130e1e4c4c30e413d85fe218c04c806f00f602341f283d5235202541c38383070a1dd43b6848b08e20f1c036813d0aea43d4118823320d60aca09ec09900de01ec394864b118d02de04a80b7016a0d5209ccdd9104502de431809507060f1c04882ff011a02dc2388139064e218c04a809100da0bfc046809900de01ec39483870706036c11782330aea192c317893d027a062c39a819b032e23b209ec3e5005e465a09cc09900de01ec0468863075e0bfc04a8383078e024405b8529005e37e41f283d523520e1c09c8ea701b608bc11992fb1cba15d443d862f0c6a0ba4a3982ec8273155404a80a9007a0b7c21693b1113615bc7078ac0816f0264037807b07ca0f548d4876f016e07c41f2802f02720264147806f012a036c117823320ee4bec72e866f027907c61f2802f027221540f842ff909a218c244809900de01ec3468cf1011a0f941ea91a9070e0e143b8927b21ea08cc0b482b3805e0f9417f408d87060e1c872809900de01ec431847d090617a43ba406f870e0e0c046836d00de17a4872406f86da0254159806f10c60ebc3a9831b011a10d41f283dd08d614741d88141125a0c441b880b51dbd0dc6188803106da0acc0378863056a007404683b107da079418d83e50ea60f74235851d1eca0c440468435056601bc1b68863075e02541d88141125a0c6c1f2875307ba11ac28e948d06e202d430d8eea86230db4159806f0eca218c15a808d08d61d4c18d831087630acc037836d0eca218c046846b06360ad43a983b1062313fc188831b07ca0acc037836d0ea60f74431808d08d614741c385910b1a0a9c30d822118090ec618d83e501320f5427983b109960e0c159806f06da218c04a83c701b60c6c1f2875307ba0234235851d207e414c9218f4289970c6c159806f06da1d9443182b500620074012802f033213344a988d10b4a24aa1d8c31b056601bc1b687650ea60234431846b07ca02641ea84f307ba147415a83af086a4a247738edf0a7206621b6c86306da0c4c18d886307620264159806f06da1dac1a683230e420dbc14a88fb23f10ec6046831b013215f4431831306db120c04642b3811a02641598b01063b120c43142b38132023443182b513860acc1408383070a449a159c08d0132218c15982b513860e1c1c1844d0b4a425c56f431b811a11f44314195864641aa05bc49527860422046c08d016e06543a98622832b0654046834d003a00ac012802f0fd60dbc14a82cb1155065605b808d013206543aa806f0c462bea187c1f50c250ace04c8afa851f0acc54c895709962b320cac08d016e06543a787530e520bc414783128567387491e8940851f0e0c97d8379037a25720cac0990762188c1479032827b0f94017813907aa13b454c8957145e2b3456e898c816f023443182b5027a0a3c1a68095003a00ac012802f016e08d41b78295115504f6046828f013204f43a98bbb00de471a09ec08d051e0d3404c83e507aa065427683e5070e00bc8fc8591052a0dbc191830f0566253a046c099012a023409e87670ed2) (ReplayFast.packedGroup 6 0x3f455f83c70122064a07ec0f315d2049452482bd00de070439480f915da1934046847115521a2c43f818f0c5211f454740f9824a020c07980fd01f229240cb827304ea27fc1798a24832f03cc07c8197157e020c03781c10dc60f941c183dd219a15943418a1d15e22aa427d8df0832f03cc07c806f03821d7457340f9810601bc0e080f910790496041806f038204943af80f9032e07b447d8c88832f01bc0e081250ebe03cc57341258106023403781c1012a0f9c1ea81250ea617d40cb828d23f1065e09283d5010601bc0e087530eaa19fc1f28387070600740158025005e1634842870d053a2b0413e84ed032d049604680950706080c092808301e6023403781c10e520e1c1c183c700da11f4235876b0c3616345748aed122a1e045544125810603cc046806f03820f9c1ea8387024a17d415a861b0b1a45ca092c2ff00de02340e08095012604943b482ae824b020c079806f03820f941ea83830ed613b430d8f811efe4c7c29c8abe810701bc0e083e507aa0e1c1c182e7024a1bec87291a901061da40cbc209027b0a3c7c0408387060b9c0468083024a0de40de92fb056a01bc0e092970e52065c4cf88b0824b0b9c0468095056a01bc1c18083078e07041c3858d0122007401780250056421415385f717764a5c3408df90e520e14092875f0eba1b6c0cb81e70e8e22c409e92e7092a21f42338f6d113213e40cc828906b9079e1c28df901061a0403781c1070e049436d801d005e00940159085052a4eaa092c0f305ce023415a81eb024a07c44f04125832e0b9c04682b500de020c0e083870b1a17dc5dd92970e521f9c092889d11021a2c15e81e6824b01bc0e08729024a278c4e5833919d9049603781c10e52049434b9258832f0b9c04682b501064a5c0cb41eb811a0e0c041801d005e00940159085054201bc15a803103d626fc37381e511ca3d720f5c08d056a0c34046809507060f1c048806f03820ad4394864d03d61a2c16082bf11e507ae173806f03821da40419297003a00bc012808d00564214079809507060f1c1c3858d01220a5415385f7177607ac158868683d721f444c806f03821ca41c2869719da1c1492c834509f2274c47a896108ce13ec0d19139180d020e0798ae906262bb432682e7011a0ad44da82bf0cea01bc1c183af03821ca41f283d506360d6c3b48753157e2bc4041894b09e6133480c90211bd20ffc20e882b104626ac408826507561a2c0f5834300ba221a041c06f03821d4c5788769157e2bb43268095011a0ad44da82bf0e520e1c1c18031003a02d4191823f0d1621f444c8083130244e410490e521dd0c6e079831305ce023415a89b51492097c4ec831b0c16187218dc0f31492023403781c10ede122c48a81a1011a122c48a8095129602d44b8819b13010c4e17380f315d2023415a89b50df6457a188c32506dd0b9e1c1808d078e0b9c0468095012601bc0e08729070632241bc8af7140606f44cf42ff87060f1c04642e7a5f60c4a08fc03512f22b3a079c11f00de0e0c0798f84823f047c2f4811f011a02548f7828d81262a0213ec3e707aa19a433685f481e71604079811f011a1bec03781c10b9e0e0c1c390e525f602541e38091051a15d4325806d06f206f415a872904fa167c5808a51140e2a5448d82b91c92066c50989890d9e117443f86dd0ea21732146c06f03820f941ea8383012a46a42e7861d07ce0f741ad87690ea618641208195051e4064810826504b728ac43c40f3823e173c8f7838301e5082604a83e507aa13b40ca41f19386097c52a4125938e097c52c411f8b02023410482b513f503f603781c10dd60e0c6ea8dd7219902de3468ac0811b023403781c1016e07c407e87650ec6049207ec0fd040a02341c3891310620e0c08f41f1811a0e1c07e8913040a01bc0e083830e96047c41841bf862a0b2205bc38300de02dc1db8f7c81fb02dc07e81bf076e0e0c0378f7c837f023403781c10e52268453a924f0b4a29b4534929717764c7c4e68a7f0bee186c1a181bf25f629e44f68ced233a227207ec08d00de07043b280fd0ec6049403781c1011a1d8c3b280fd0eae19f405b8df907ce0f941ea8383003a00941ee893b076e02743468117090e11ec56091a90a3a1adc80c901b051e13fc09783510e31065e4df89df04be2942086c5b300ae1752046ca730e620bfc0468a7300de070404a83e707ca0e0c00e8025005e19f43468691091a11cc3a68759158224ec2fc89850d6e02740f8828103ea096c1a7810c821300d40a88ff0811b023403781c105660bfc14683110d1a2b0408487110a321dc2084c387011a0acc1ee82ff00de0704188868d158202642c68a7303e20e0c49d8025032e0a0438782e70926042466442e7812a00c4012808f05cd065e1c3808d05660bfc146806f03820c443468ac1013216341c18a7312760c6c3b8831d032e29f218ec01d004a0c7218dc08d05660bfc03781c106221a345608099070629cc49d801d004a0c6c8df831d94ae027218dc3d505fe0234159806f03820c443468ac10e1e0e1c1c290f50e9e0a3404c858d070629cc49d83e52352025400e8025005e07d404e91db1ab604fc18d82c9032f49ec2ba8196863701bc04a83830cde0c6c198828f20190c6e05a816086231cc453942ff94e601bc1c18de1076e3792159c6831985)) (q (ReplayFast.packedGroup 6 0xf3e1e78b7d09b116361108eca8afb194443f818f08810f964d59064879f1b241e783e48af7029419582208aeb4d142fd445d88ba07ba2b2c7b32156048a2a5c5c322b1148e77b8d6f1c8114861fc84b10a7e4fe48e091311e7907f606d81fc8a3b1ba471093be8a37036c71245198a661e4227fc3f9014613be258841505cd13a6068872089cf1bbc6bc44db8d824d1c98d44cd82d637721cec5b90739132e9fb8d70899314e498044958a7209a20d5c04101b601847e08a89048205ac1318e05035511ae1bf8d5088bf0dfc1ff85392866107a22ec24718821e820d8c363260e38140d8443b80c21f8a219cf1904423fba1f7cded07de40bc99a82490fa6310c4158205248e0ebc86a43ef8c0e0dc412083af28264ea420e439d8d9201241fa92e5073a10d42aa89e709b10fb60ab83e781c644221f2c6c915090f8625087fc87bb09248ec43d58b8220621dcc01b23f50ec61b18ca0870f010406d806124de181a1c2c413250a42b41734383a192487404a437b904a42ac81793351fd50dc602080db0c9d0db61de915286bb506c6ba42e585ca0f820e8c03b076e482a00ec01d03a10d5600e86d086a300745fd4345803a136a083c01d020d0d0e00e862482170074085433d803a2eb20f9c01d03e50ce600e92b2866700746e9432d803a463a195c01d0c810c9e00e93d2864b00744e2431d803a1a9a18dc01d24950c6600e86b2862700748cf430d803a429a17fc01d1335077600e81dc85cf00741f741d7803a075a019c01d00650b0620a81de857f4ccc3cd87d326690af61e28a4e85770fcc1ce85e9173d0ae6394836506ea188463842b5a48e0ac641282af8f2a42ac3d1428f849216f48ae428d801647f2144c5810b36452c3094281905621b4a12427d8ac24e42104d107155624ca095c247025506261db818882f70fe40ac80ed231904ae16d84a902f6461c3d087b321560824095425f877a4d8a11fc825104642ac3cf91b5215108962e1861b06f50826007822484070ebc21a90ba840300741fa908883fb007498c841723be0184020916301aa028c1198641031a0a5c07f863a83f300748b183fb1ba604c496641f18d6a0bb20f6c3b710cd07ae12485b3248e34fc41289652156347c49941e78aaa43da0e0c6c3268e02820dfc4b70866112c95c86e109e90666839847d25b9065e3898ce6832b0d941334193a0f610720c4c41d104a259451340878492082c043413d8b7a09249b890ec824b22943b9410f83f223ea07ec7290a8d03e63978733179103ce9148b26818b038419e80e4816f00740fe82010065026600e8a3f1a6e1c8a04ac3b91ad901ee1ff807b10f10236a188bbc81071984227930c810333bc93f406f841a4a442ad8e5680630834731402f818a4642015d1bf0c3d00961808658803b01bc0e0808d010200943ab8483109a00740158adf0cb62a62015c01d0cae19545454025803a192c040867d011a01bc0e0838313a22b040128ad919e21b5c2418afb0cae2a4a012c01d0102023432d848315250076040806f03820074012875b0eae2932012c081011a01bc0e0809507ca0f540128767090613b40ca802e804b007452a8025010219f4046806f03820f941ea838707060e1424184890d1a11dc2768a3914821dc451e8423099243d433d843b203237ac6f48a11105e2b0434e8871013216142c68a48804b0204046806f03820f941ea838307ba12243b2874b14822954241847709da28e422f851d099240aa00ec08d003a0ae415d82b50102023424788f2803b0204046806f038202541c1801d0e8a1d5c45f85f9130a00ac0128df68057007403781c101021d6418c87570e8a19f40468095070e0e1486686db08ee00ac478818925ae18d2015c08100de07043a287570bf222fc0874025821e0a040499448803b020403781c1003a00943a583e507ce09cc040867d0cca2b040df86b6804b007413980810cfa1994560869506b6023403781c1070e0e1424484770ee21b3404c90f5011a0204241848908ee009433d83870b1a0f941ea84ed00de0e0c015902f203a37d4818845708b214bc55f8a1f0b161614740402b811a0204241848908ee009433d83870b1a0f941ea84ed091e01bc1c18ae70b0e160c2c48ddf203640642978a1f121a2a1c19980f51ba100961c3858d07ca0f54276806f07062acc5418aa11552132480c8587205d00760158081011a009415a88cb00da11dc018801d13510096040808d004a1984678927b090612240414025811a025491c8025021d00ae0468383263a00aa041c02f07ca0f54276906b012900ae22a8081011a01bc01582b5090600c400e925280630234040848900de0704241802f07ce0f943a58df90cfa1a3456083170d6d00be1f283d509da01bc1c1813c803b0234040806f056a0e1c018801d109a00bc0f2859504be2752017c08d0102120c04a806f1196024415a8031003a21340f2925d0b362bb44ff8301185900ae040808d0906123c037891908ba2a4a012c0810cfa01bc0e08387003a00ac012802f0bf242142c6829d0e1a02da040c08d01fa03e4092806f0382064c3b68471070603cc1ea83e7010617d40408681263e1c34560864b09160f1c0368729118d064e079808300de07041c3861b0b1903f607980f9024a01bc0e0877517761dba079c12501e6023404a83831492) (ReplayFast.packedGroup 6 0x8349838e3e82db02cc9218145009205b40dd822501b60aec30e827a844b02cc1ff922302da06ec415886d284a3c6a0ddc3f51de6036c6b781f927ed05b61ff9223105626ac7b380ef260e08d47ad414587fe14e420c92430b9e05140b6861d0376089406d827b878a2e7a112c1ed1e3506ee0f68e6282db05b41ff94bd099105b6059814507fe38d42dc84db291639946998e5e828b21e44138897104a42ac1ff837f1126084c5e780770cf216146bb80050222044c9158c3323b2090c25184a10ab20cea065c5b920fd02ce05980cb02da20fc87b40ef84261a62059c3ff01961074411879f105626ac41287ff2156259405980ef0376032a077c22f008e2ce40d88363260e051407741bb8cd63d2a0d8c5cf1eda088477a40ef840a424c16d855524ce09ec18340b387fe032c20e88230f3e20ac3bf89ab104a1f1428d8b39016609fc7ae406f86f20f1c10e806f1c02395c1068624819705b40d882250196084c87b85550c7608cc7aa8fad0466367c1178f77141e01fc29085191f51032e11281b102da43dc2aa80cb0c823d9a065c16d044a06c403690f70aaa0874109807f046a15b42b385df01c6032c0778f5b21863de2077c06d043a084c03f82b90c8235ec7b58b43293d032e02483f904020ccc15582a9254a03bc0dd80cb07d508960d8822505064bfa112c1b100da0ffc112851b00da0f1c1418235042601b410e8b4f1eda05141f2c0b517ed0b76178836306ea31aa0d8c1b107ca05b484a8e3a83630f941ff81b104663f2c9608221104619d478641b187ca0ffc16e81b11f96345c7db41b1808201fc0b683f901460ffc11a86810cba036c0308d6f02821a540d885290a66198425884ff082a171c2e285e3143a23fc8e041b1884220ac41689ab0f8606c234acfbb1a2e3eba32ec65d1e0d1a061ff805b22e235cc330832b1f9a345c7dc46619f92345c7da451b8cc23d2a1f2c16d07ca146c11986808a4343dc1fc80a316c61684500846188c21482340d0951c95146e1f2816d1ad61a04725851b1e011a060b6868100fe42541ff8e3d1a42222c1008e4c8d03425471946539e32260c79343e59ad605b4111822f01460f942c7c2330b1d0f967808ef50a324fbc77f824906563c0a111c3ff04460d041fc8d6f02ba0ffc11c81fd0ca64b04857882b1ed20f947ad46539eba222c7c343419de6260c77b42dd8ca63942112c3ff1f0a345c1418e608447390468b8e3c82db08940b68223297a30ca112c22302da02547a88fa306823bf402d8b391ae645c43cf8fa11f4a208c11282dc844701fc0b6809504463d4443c88230f3e2ce426acefd00920fd405183ff06fe48ac4338c33093a15541d08447089e36647d284171fca0b9a111c09504460e0e1198fa2844702547b18095044608d47d142dda5be3e9a111c0950387334c7238f7323121e34983416d812a05b47c0418990f2157483d41298446098a04ac129012a05b41ff9243038608cc1178f5503123d220e1c879104a0ffc1bf84a52412070c1fa82330a7216f488c8fad03563c02094c09502da0ffc1bf8879104a208c4b2881102523d2c71d923f24ca3d5c22a82331eaa44642eb8c330d82127424f85551eb23d4c0cc9130825321e44128a63012a0ffc1bf84a5241208cc29c9401028e135432b8879104e225c4118811104a1ecc1ff837f223216fc7258d9d179e084c4499265000601dc2c58423025203d408982dc8387129488c92fe812b05b433b809507fe488c29c816d03863d2c7a38ef107ea06ac4458f5683870ffc911882514c6208c29c816d280210d498181c286831a046b841c3894a0ffc77b869501b60d0204ac3ff2446209c44b809503863d1c1c18e3a83870ffc9118827112e20ac4d588250f66298c29c9401086a4b742aa81c31c7a2f3c109800300ee099c0cd93048d33083471e41c387fe488c415877f135620943e281c28d2b0ffc1bf8671a2323e1215dc3c505750d0611a8f5d11160d0204acf5d012a39021a0cf871eda0d0477b416d82da19c41ff8f512582208c68d879f16723bf20b6c69502da19aa34ac6710cee346c343c2331e011a0611a81628cef0ffc91188230ceb1e7c0f746718ce20ffc334466f808219ba338c3ff2446209464c880922c23d1c71e8da900823bcc110866f81b60fec11a8163017519b69b18efc8cd7173c11093631de102ce2e7822101663bca334cd171ec519961e38b4e8cc3345c7a3465d9a2e3c12329cd171c9d192e0f781b50ef5190604a878b0f1e1f144d5877f0385048e0b782db028a048a12dc20d04b64c1c13182410492181c80a463ba2d620542d542b78a720f3a13fc55d0387083498381c30b5e099c32982b704fe0daca0a406f97362d3c109806e8c6b024c6414341882e0d02316c82b13560fec1ff820d260e3c7444581ab201d18a64d593068c4b0f1c737837918e506ae6b78141035517e6a0892c0832f104c0cb45a1882616822f2c4bb05cd17361f2882a8b830dd41d88b848b6f1054a5241eb83d63c0a2dac221045e3db41b18aeb1f0d0e4612087a4835720b43e1882b1356105c0d5416d87fe488c4118811104a20243d98a630a720dfc0a39141094a4824a00845f09aa16d42db85d10722000400183ab07524c1433c816d213116a625e946a8b4312ec2e582e68b2b0354a4b458f84423e1226cc2212059))) (q (q (ReplayFast.packedGroup 6 0xcee07283350c36151c718836b09562e2a19acbb5173e0c1c1e341eb8a660edc21083b700620ffc1bf833503d649e47744335905621b401883ff066a50947744335806220b43e18823102220ac4d58825101214cc1db818907fe0dfc12191bd24ee354c6aa8e2f1dda16fc15e8ecd042206bc03d83a90b16116422b81150633157c21c838c835f14cc000805f00ba4ecc21c8437022b18ac3d787f5022a05e41af81ae842308441b38266860f293c23e914c85af0fdc30d854a859b14ac26841ab83563b2a141c2831d410ae615c91428583006c96242bb8b8e179215cc5c50aa50ade2de9402855316f488b427f8e821d0c28284cf27f9074605b90848313074401881891d39096e5e8809317b1062690f81888487128c1ea4189831200c40e88e28844700c47564189a486088c0c481d1076e00c41ff825b04860aa402283f300fe0f1486284350a72106c4128a63056e0ccc13f91ae856f34ec7498c7d01c22312154c045078a431421a90bb1d1609fe262807f082e21546a083368487096c13f8223031207441db803107fe14e4911824310563b244d5820d27b23b3c30d854319ca18d45da427f8312170c11181d1076e00c41ff852b093e4904121882b10463a344d5881f00c2083413d861b27b23b3a13dc41704c60904266907484b7096c13d8045031201fc0e88031078a07bc862844704fe3a5c6ab8eeb014a0b0213fc18903de15541db924710561dfc10685aa84f7074401883ff1306222c766425b8446062412d8045076e4904415877f0a56074401883c503de43142aa931f1d5a0f141db858715e616ac671804d040a120430f425b876e088c92088250a56090c24f81d10062358c766424399ea4582111c1d1044608960188e28844707440188879104a20248b08ea1212a3a9a0f7c3f315f906260c4803103a23aaa059c0b31d9907ae43c8823102220ac43683b707fe161c2d98af3230a17ec280927c83a332a40f781d103d638f40e890951ec507be1ff937883d70edc1ff81ea83db15146e641eb9ac24f120f3c35917cd070e01d93c4838315544c941b1a6d21e4c99c41ab84423a520b6d2772759032629c8151274d02ce84a8e2e812b0554558406f8b862b2a018c3b724860254018806f00da02cc119822281670254059806f17ae00c40b6924303ce08bc0d88f771e8a0d8c124920e80df00c40b68095016605641fc806f0466411c0718879105626ac2da406f806205b404a80b302b212dc1fc806f043a03245e9862081930f1c0778c7680df00c40b6806f043a0f1c4de403182da025405994b102b20fe488481ab006208bc11990f703c2076498f8a0f096e112c75c89fd09ea1514245848909d61bdc4cc82d70c6e03249f44031812a02cc0ac84b703da05b404a81ab01662f5c87b931f043a18740189291286e323a018c095016606ac5eb816d21ee15540ac84b707f2028c43c882512ca46442ea85db006216c435c908d27a20b9a0d5c095212a06aa0d8c1eb1de905b692180950166070c0b6823303622f5c77b94191e0106c604a80b302da0fe4119822f0386490c25b80a30362105c11082e70b62172404a80b302b20fe42918d891eda3e140e082cd1f1106c604a83f9016605640d8816d8386490c04a80b302da2f5c1a041e79e2630cc329416d8386025405984b707f20ffc0f3833300de21e490f816c83cf490c11241c3812a425404a80b302b207bc04a80b302b24424a5884b707f2028c1ff80e31abe105c17381c3045e283c0f382430a5227f20f3c4b701460fe420b82e70b621074412896503ce1752121cf7706c6105c210882b13560994120907502fe0c640768d9f1fc9070e04a80b3096e028c1fc81592212038c20b82e70b9208e487b912103850896719921f1de500c6109803083df12dc0f6c44b0669070e2bb937a8363038c82341ab812a02cc0a2c15907cd044e0f780f5848e480a04ac145012a0edc1c185cf01ea088404a866c81eb02547c09363012a01fc26a4095812a051407a92430b1e1a1a07ac095028a03d41ff8b61045e06c207ac3b726c5025604a80f5028a08bc1db83ff0a72106c1fa8113046620ac4d58f771e0206ac8328fac82270edc33b40f5812a0514117811301ea08cc7bb41138466392a07ac3b707fe438c9114095828a025443c882514c6259415b83f5045e21e41db853926c63bd40f681ab1ef1025643c882514c6259415b8145076e0254117811d10f2209c44b8823102220948558965076e0ffc71f8d811afa49945e78213000a01dc8ec80f50226175c9338243048a1fe20a2c3b7028906ee24f852b21e24c420a2c0b3248605140dd8efd0386036c11283ff00fe096c26c81f9239e260c1bd93652055096e2e7822107dd089692181451dfa070c0598d7102ae06ec0a2825a838705140dd81891f4608d40e141bb9ec605160a2924307fe06ec112922304f6209440491610a723e1411a862c84f70ffc29c8418844b06ec1ff9223104a209c404889722c2462472041bb81660ffc0dd82250866488c41290ab1de6036c0fc8f69236a2bca112c1bb0166173c77991cf0442117c7f641bb87fe488c0b6ce3d19323d720a2c16d028a012492180b30376089413d80db057509ee11a83ff244620ac4d5820d260e3bd2112c4cb1e0106ee0b6814507fe488c41588271356225c8c48e4b046a) (ReplayFast.packedGroup 6 0x2ffc7b091890f1220441d584071f320cb418540a1882e170c94280191ee201241fd83330ada17bc673828b114a076c884822306160282111cc552399076e0a080b503b62d32108c213041a396a0f5c3fb0666062430d80191c8a084c00c8f6123121e3c4d583b104cd076e5a481bf85f62d2a062c0191c8902ce1fd83330b86105c00c82351ee203141198189078e24ec10e80b3037e084c4398b4f20d62fdc18584c105d231a417a82f905fa31ac6328c7b05860c420dfc21d07f602940598213037e17bc18e86f90cbe49fa062c23507f60ccc00c861b046606241e3893b0bd603140dfc21d18f608747b883750b8241ac5fb830318d5062620b8a891ade04c40b140c5842602ce73690af1cb502866018bf305f62fc203dc0191d49017e20b80a50c1602641ac80c48063006477d4029854223ec4734019803232a41db9217003200a4057803128de0062014c01900be02b400083ff250e208c40883a908aa00c46908d1d028200a400c8189028651b471d83f1037d017e0578018805300a400c8ca91c8200c643c805f0142006401888250f2a02b400080051046204485589650286053c0a883ff06fe42549cf8d97076e01ec2c283a9016648aa050c05f014200640a78143076e00c41ff8019278a0004943882310220ea41d58825215625940028d871b06173c1bf85850ce202ce2dc8c330bae08ac8ec84290ab21a6c12287fc81435064018409198ce46fa02fc3b7012100c601890950062017c00c83b728fa024600c83ff0c01017e15e8188806300a47c28029076e00640c483ff04623db40a786008053511c00cc0911b16006200fc6d9235100660508029006200642e7805f003e0fc40c49095089603940f540a1803200c401485cf00be007c1f88389098a06240de909508963ae405980e5256e18741d780a117521554109882b087a2d544d5877f106a076c98385af0f0a4d345bb4029803e00a402f83f1003206240189095089603948a681eba56e18742c3931f178100a602f8189003200c48b28eec803f007c01880291d9200c400c8ecd0a660ffc1db8281084100a66e2882b10da006401883ff0051024600c822280bb0fdc9c6401f80be14fc00f8031076e017c258801907fe21e4415882310da204402e8e8d1d2e43a43db405d8b9e0ffc20a805d04423b3202ec5870b6615d48c24029a84a3ab200fc031076e13e400c805f098a01fc1ff801f1d1a3a5c9c48af310460174408918500024e448a7855f08b5007e29f84b1014a163420a83f709ce2874173917f067e111490c40198032016c1db8031003e35cc754401f80320edc209805f096214fc99e401980be00640c48031003e3a5461985550ab6528c746401f80be007c0c4804b0052155487c402990f220944b280192126024200fc031003208847504019a4860edc1ff841d104a1ecc018818900be00641fb8ea9003e0ccc25b8029101e096a014c0311d35007e0188e8a80330fdc258832b0666009c00f80190052038446b861b1d3214f429f88cc80bf490c02f41158b86186c307405f80623a2c08a805f006248fc756837f07fe00c40c4805f219220940f583b700da14e4411881125f208447548d511d55084607282110a8e186c19a421197320f1c8a6857109062ecc2cb8bb683d700c403680e501aa07ac1db83ff2192208c408926508aa20943d98539031206f41098bcf000608443118d33243605ac9828e9a84232e7c5da8b550912087c16582c517862e445bb836b133d07ae20b83ff076e4324411881125f21604052807f031200c42e182831a8245d48a6857109760ae202fc22500623a2c02f811483571b1c2ac85d280bf0ffc1db9223105621b401894251d5a0edc1ff9223105a1f0c41589ab0a7200c40d7837f07fe00c40c4805f076e488c415886d284a07ac10881ab04b708c474f4211857a3aaa0f5d223104a259429c85cf217a16e490484db03d618747668eef078a150c67241eb9d3634cc757405f8062017c75441afa62e0d8c0cdc16b02f30e44132405f876e4d94018882500be3a9c1ff846a80bf00c402f8ea6822b00c4753405f8062017c755409180623aaa02fc37f104a49dc1ff80310312090c411881f102220ac42789ab101220b40f58533076e0cec0c482bd0b7e16c43e1821100be08442df8533076e00c41ff809100f60ea433c858b08b2115c7508319022a35641b582670b36167c13f838c812308442df8533076e00c41ff80011d424ecc9d8809106d6099c2cd85a504fe0e9a048c0311aba35640d7405f83120af43e18533076e00c41ff87290c36017c69c8d3501c23a345da8b9f063206bc244848b07522f0c2718b1280bf186c3e183b700fe0ffc20b8873250a017c03d85810c1e184c12791bf00c2105c24f85330e02142c0b580d30c3602441a0874d04b6167c5f0405f8c36105c94288730a660edc03f803107fe000402f93b102f2140c33d8d3d035d05e6030841702d603640698241049e46fc0bc8bdd17b2096c24485a517c105e60cd826480bf186c20b928510e61ca40c482bd0a660edc0188d451a86017c98b82311d7d017e02e805f00c2105c24f85f70a6601fc0b58179068203643fa824f114246fc3838be30a0e18341d28bde8123018420b861b093e14cc5da8ce501222f741a0850b18ba1c0406691f6868305ac0cd906701b1)) (q (ReplayFast.packedGroup 6 0x203c3e3909e818f006475e81db212a3b1a00ac0bd07ee002400c8123065a005410e8211018e0564071910904f5031e00c82111d7a3b7c7168037077644ba00ac4b707ee006484a807b02b208d45e98f710226006400a803f1efd005602d837f035a47943d081b5048e005406380e7245d06b602d837f02d6318c073864a82470fdc00480190b86048c18d80a304b5048e0048019048a3f6476f81ad046a1e847b887b32156048a122c009048a08d400c825a848b00647b88019048a04ac7d94009859e00c40048019212a3dfa09ac17102ee3c2a004c2c3015204d4070803121a2006400482311ee2053c1b192b119561e6c4d583b305be155416b83750b823d049ec85350b4a2e2c2448b92858704d401890d1003200241fb823125621e4c3cf82c300323dc40a780a901c200c418581ad1e750c2e1fb85c30636057c45642c3865a0b0a09ac2cf0062434400c800907ee02a4030841706660c9c25b830b04623dc43ce92610f361e4c3cc89ab210e1efc09a831187ee0ccc25a82d70c3615a42b79122826b0c447ef853502690c469bf9457120d0c2e167803107ee0ccc25a84b70966434400c803d00120c9c2bd8271098a38547098fd9015a0ecc989814325121e6c3c982d704620b7c4d587d31006421c40883b120be3dc42af855727b2216c16d859b0d7a51e48d283a680130064a48800922fa3c5a004c0191b8e09c401e83f7098a0ccc2bd84b720023ecc20392d102864bb43c9892d05be002484388111ace157c2ab83a926fe1a8c8d2430387ee1bcc02e8c570be90b0e8be8f3a84f724ec33242799b26363c32442238b420e120fcc66f035f036c0fc41ad80b600648cc8b391fb1066e2aa81ee818b186c0d64031806200647cb4031818a00c400c82451ec10316119803100f600641188f7102aa4542018c19b075e00c4527827a8063066c0d785cf006200641d98fe926661e4c40f879b135608340628f251276018420b90210b86098c16182410c2a0364037870102d6408c203849f0a5e142a0d7c0190b9e00c4062819b07664084792841712764ce43cc879300c205443cd89ab0f7e06bc81482311ee2207c05485c302d2088c13c8c3e835f14ec09a41ad808a0f140f790c5088e06ba0cdc1ad033609ee13d85cf00620b3e00c8289a2ce391213dc0c50b9e00c400c8045078a07bc8628555088e0cd40d7c3f30b86105c1998089250a339c35791e9239a130a0cdc1ad0b9e00c400c91670622066c7ff91832041066e00c85cf006206b40cd8f71035e3fa41068b6a835f00640d7419b8032173c01881ad03360c0c03080c50b861bac1678fe9082e08340da908126661e6c4d582890f26207c3bf803b003224dc13185ad06b6090434286470eea408c2948407093e09ea167c0190b9e00c40d681afa3063d820d6c0c50b9e00c42e18019035a0fcc15e8571046217d435c8f9700323dc48a6843507e605548b380af1c721e6419990b722f506b606285cf0062170c00c81af20423ce401e80ad22ce1e6c3cb8e7f1356437402184a7035a08c47b8814f04f30d8c20b80a916d609942d282410c2a05a4610874f188d06b62aa8019082e170c82c836b27b2099410285a50482184c2a881e504620dd40d641af80323bec0d783c70b9e00c406280a919c1088e00c8f710b864a146738701114a1c4c3869023080e127c111852f0a163f140b58279026d06be00c85cf006203142e182cf01520c2c99c879b0f3226ac3df82311ee20d8c0d782650a5e09043239022861703142e1804310e6173c0188019230215541188f7102aa00647b880a902d22dac1b18c21040a0622167c5cf006200641858f9f082e14ec030822582a24ce43cd879913561efc09a41ad86c2336209ac36b04ca46b40d640c5826a173c01883b3044a0eec30d8019058603140f78555130e3d82161c3b3003240a47f4820d0675089609a83af0c36173c01880a90032293c8108f2520520b0c29d815106d64ce41208799059e1e9209ac5cf006204d418c82250032084430d801922ce3a0c72d833b807630da112c5cf0062006477d914d086a0fcc30d8019066612741188f71067639fc82c8213044a292a19dc0191ee205548b380af1d061e64362946086330c6409a4335930e3c5a18cc5e903dd0c4673691831cb504d630d813506170f1c2e780310152006407285c1046208741088b4e826b186c2e780310032066c2f681351df50bd61ba8858826b186c0548019082e018419982f5046217ac7b883750762053c057879b1356099413382410b4a036409a838f0573305461183611819066e15c80a90606401c7ff8fe924e2054429d836b0f361e644d587bf033606b2161c2c320510c0e79291831e2d0bd68c09021205214ec161815126720dac120879901b20b3e3df8af88587228c810405f882e182c02f90d28573460c999820d2052387c3cd428b8c16145c5a341138032401c1b281128507024c04789628503165c5c7427f846244dc8a6425b9d7a0916106805b08164cc207ac0f511050286653861280630284018422b814e473417342238a5e1e42050c0a1044508961b290e0844700647cd41eb819a074430941dba7b642ba0c4c6e706de0b3c059c1e50aa236e2050c07b016608d411981eb07f60ccc0c4821d0032084405092dd20e60ebc2418db90b02391402a8b5520d6) (q (ReplayFast.packedGroup 6 0x186c80f4123818a00240378037043a01fc1fd807b066607c41158401041e0f0c68b82c30246080428c8dda8247048c80542c3806e01ec03f806f001236bc1008fc2845701bc1fd8333006e01ec0f880c5043a028c195807f00123dd47e98e03042608041e1812385b6048a01bc009006e3d7a094c3630a6628ca01bc06f046a00dc03f806f07f6028c0628009025239d471b8d2d04560cb47298d191cd6012463e83af1b5108ae00480c51c6e0b0c73b4203848a3cc40a6c213009e4cc201bc06f07f60ccc01b832d03e2002406281291cea39a472982db029a0874106833a82530b74004820b066a3e3201bc03700de105c06280090b8604a473a8e771a5a39a417c807f07f6080a094c009045604a41a08fd10a3240fa1a0c12904160cd219dcbf3016a2d2a094d0111eea3ef41058128845700dc004807f00de0fec20b85c304160b741b183351bfe40fc115853320e60ebc519433586c62a5a16ec0091edd080e115815325ba080c83940378012031401b82dd1cee39a417cc5191ca50b7601b806f018a087449d83c7041609ec05a8bf706da265201bc009018a00dc9e38d171cd500de01b806f07f60ccc2608009018a170c10e893b078e0cd4105836305ba2d3c635861b10e602d43738e0b17ee319417c8c68866b404419a900a85d3229449782e884ef170c30d887314b507de0fb8c6c80b30164845406f80de066a0fbcc850e5e321a037c0091ebe031403780091c85070e1b285311465052e07281cc80df002475181c300de0314004821d0296037c10788b706562814798414b801202941958f8e80df03140378e3d00de052c0048ff4829701bc0a580091d75052e03780090296281478a4109880a013c084414b80de00240a5833b1fed052e037800904ee3f9c1f980a51b8601fc2e18da7061a0f0c004806f1f622d743ca882502960fcc06285c3043a084c29b81f70c363ff219dc401272909de1df8b3083870f0c20081c280df01bc0048f8c83f30f0c0e1406f83f2031403782258a724ccc0fec97f14ed01be00493330f3626ac106806f27b239f20fcc0091d4507de2fa90f317fd01be9998795104a4c4473b827700dd06be0da9146818b03140cdc0091f1503160cd80c503fa07e2062c0090336031475d81af1fce02941de8b311fea0cac7fb81df880251120d7d09500fe06bc7d884170b8602948ba8dc31fea052c0578795104a30c425c81db83be07ba0d7c4171b8601fc19b40c58336002406283fb03fa35bc11a8141035e181c120820d070e098c1d787d7135620ac4d39011289e3f420e6d08f01a5071629c8224818b0714062803f06764cca0e2c0c5033600240e2857b06f63b4a0e2c1f71da903160cd81cd018a00241a093330f3626ac030818700fe105c05280090b8627c410693d904821e94951806f030a407c0ed81ee818b00240cd81cd068203149998795104a1e6c3e489ab007608349ec930f209640fc0e282d6818b4ccc3ca88250f3626ac262820d27b24c3c82580c520350d0603f80a51a963b14759804506823b548968c7c86830834166812982e210040a38f3f263620944158565135604a2166d0951da507361a0819b001207340c087a50482170c18683f313e23b120e6c19b001201fc20b85c3039a27c499982410f2a4a8c412930f066e406a0e6c20d00f601fc20b80a50b86352c7628ed51da60fcc022917504564c440e68825105610d453189ab059a4f6435c928f1db50e0e0b781771ea50db61de803f0ac20db4106938f101a18a47ba437b8a7233da19acf75077a4e641b643198a7a14cc82542cf87622c8a130cdff216236ba0cdc00903363fcc796820d048e0c64167826106c608d47b842cf836a08343ec87d70f8a42ac3cf909f1a4e0b3c80b431980123fcc1068d071da1066e0048383066a3c54106819b046a3a3a0cdc1b50632066c8404335866a0dec11a8eba86f710149bc94451fea42547f3433586f60e144098334870b06d420281ef0aaa083499593310fb2000489443838012170c1c18f151fc6091c1b1840526764fbc11b81771f620fec1868ff68707002477c8009046e0dee05183fb070610141c2832b1a2e0dea1c2c405070a0e3419683410a72223c7e1438d86820dee202837b20350e0e98181ef089e159c1fd80a3080a01fc2e185e904460e0a1c2cd1720310e0e7c7837b841a44921a0c3bd215d0cfe01e83bd25550cee3cb90dd06d90cd67478ec51a323aea18ccf23077a4f02185c8fb0c210b3e0e281ee85870834988882b13564caa12dc16710ba22b2122c401080a3cc20edc3f30b8608ac6d3818c835b01141e284472189044e83180eb0065031e2f9831d139d01ee1fb84b7066500c63d087b31f32203c7a7401580763d82004c0150466002403d4015806200641fb8015018e12dc1998efa818f00647b085c307ee002400a80c700f6028c18d80191df60ccc25a82351ee20bb40ed81130416384470a8fd904020b6c10e81ac822700640638009002a01ec77d81db04163dc41228db71b66080440b821d12760f1c1f28112848b00640638009002a01ec77d8f7103b600dc40787c10f69076e1fb8333096a0bb47b88d311a5e395410082db043a08440d6c93b02470f1c6344113843a084413d40c7802a0fdc00480190b86031c051831b046a07f478b8f3b212a3dc47858f25036a) (ReplayFast.packedGroup 6 0x49c05b808083e30f1c06f8b4f17462dd4235830505be2a9a0e1c037087a08cc011861b0b86070c2fa83f3039b0f1c67041c38046186c4928037087a08c41198729037a00242e785690ae215bc0f085f1039a0c44199916d03e203940b2885d038507361e380df086e009445282008227010c10b81cf0226506a0cac48f0d224442084c3af237e1a44940405f878e0372011c0370466008c01b9165004600dc0fb807b0212018420b805f039a052603080d313b602940218297055603fc08381cb2221017e00481df00460fdc2e1803703ee08ac2fa807b021201841188375032a017c10f8db10996057c0a482f884570fdc19984b50ad215bc2f49122843f008c01b823103ee042403081950a520fdc19984b3096a01ec05280430cfa0d849898283058206e420e41958012077c03d83f7066607c422f8365043e13740ca805f04560db497a814f1d6508ae3428a530571087e667821f00be0d8411541f7806e08c4004802305020dd40fb4281a2ca077a0fbc023006e042403680e122ca0fdc2e18009006e07dc2fa8231086e0d945c68b9505022e2c39b872d17262e5c1b0896d04010a061b282fd170a122407c8b930c0a0a0217ec365172a195417e85a317250bf61b0847f091a11cc5b98b87161e2e241c5925a8507010c03e81cb11d60a0c319866308ce04141f584ec829305247a641f78ae217a40ef80e114dd0266a3b8d4b1bc60cfc6fd4023806e08cc08480370012170c04c823103ee01842a38a0b06ea008c1f9914d149e17d402f83af090608ac0aa4023821207dc5058099001200dc11881df00c2151c17a8365199e008c2f6805f0455008e1b0802312da087a17ad00b1ee23b048088301166107de01b82310132042400480e103de077c21b836505ea40d480c84331da5065666d8c2105fa32fa011c3650d0a008c10281950fba26ac425882b0e861b1481a93b52031008e1b0804303ca154401181f7199a166c665402386c212342448022886f402c7b88ec108670914a22442f8b8617d45fa83d30c1e080c8998591052618c446040b980660b0c05c8496813300dc00485710ade026411885e903b2077c2aa843706ca2e445aa8fc712b223eca164099806e15a42e184330be217a407080a5082e329404c438d86ca0e3212dc25b085d10ce01b85710012170c21982310bd2077c6738bf5082e256447d92b50c2110e681e8edb203e0cfc79b4433806e15bc2e186bb11820a5414985e919ce184420b8252885f40f48228edb1662407a180cd2520150b0e217842884f7502c6f1425b9d1240f2084c0370b8610f408483f722ca0c0412d85f508aa0b0c3028609078e231404c86f504f50b0e22a8009006e04248b2843d078e0c040ef82c308aa00dc084823106c20dd401b9165078e115a0efd03d1db6407c0ef904a860308cc01b425b806e15bc2b4810922ca0f1c1fb843d037a00242e7825b01be2314180867f16860bfc5cf430181be12ec1b08fc70049096e2b785690aaa0fdc1998b431a9634b44948de2821300dc2e18439046610cc1e383f3229a17d4118845504b6042433f86050c1202642a9871b2285042601b8433078e08cc1188455060e042421e8009099a436c0aa83011772084c26444cd806e10f400480f902a9132e76a85311da113267428e7289770b0c251d03d1db639f45028f36886700dc21e8455086511ae1098e6a88bf3dc47608f7503be402a0aad03d208a3b6c82581551ef5042601b8109078e1166241914c82130d8401b84390466002422a845912da08c43f58109082e03544c792cb21a6090410084448213080478f8f711d8240447ba81091cd1116622a8037149e10e421e84591f8e18c411890db12b2164413dcb9b04f6166c5ce445988aa00dc1b08457887a06f42e7802597462dd45d28b850d2e1cbc0124455806e08cc072415582aa100430044459d8226dc734443d875e293c49d4439806e08cc21c42c385862e8a21cc0e5006e15c449d83c7086510de7b88ec120223dd4805803d1a4a4e6a219c54714162e62214c10b08cd10760af93d488374b0c10144198972337a1d5c0f111c60eaa1ffc0df10165194511873d17950fbe5d18b990e762e121f2c3e518690f9e06f808c87cb311c39e8c2087ab010c1b78ab5276d0eae9a188dc8753229410143a78dea0b2c0cd439187222e421d2cbc30ff62dda1c8cbc30e662f1a1c7cbc517861ce45c841bf969206fc5ac425b814e096a167c3750da605a4167438d997e32d417d8cda870f186c67943858ee21dd438a8a9086f7308460c82f318210db66138c250e56308a19ac335198232bc17e8cb686832294497857e86770be461c4335985e305c17d8c0e861f30546058c1305ee303207ccbcd01f229ec5c9430196b22d6c5ab42f990ee313c62542dd897642d2161cba10e562e92115ccd517ca34143978cd0843f087c65d8cc4843f087c18082fb1979087e65882f71965083e7b88f75080220a43008ec2811b02345aa4203a266094c30a4201a98a2dec17b830116e1066e41d819b043d070e58f8b2116662c8c60a869d0cb1066e83c830e82470f0c1de8e66818b340c67f8733199d01be5ff944d188d00de0cd80091ebe01bc11a80c50012390c062800900de00dc10e80a30656048c122820f0786345c10181c321ee038c2ef41c38012402c1e381c318ee))))) (q (q (q (ReplayFast.packedGroup 6 0x8c40ef81092266183c2c886310c7a1be403d834502be03141f2926909950426926835906ae1e9207dc417014a170c01b8233001236ac0118361122e197c16092cb052e0a4c11885f3249a0c7430786f903a201ec021814a81f300dc0128233013200246d5802300be0384046804306c2245c96582d5012d026601280091b56008c01b83f3229a0264052841706660c7426f827e813308cc8a68a4f090607bc1f34025801236ac2f78023806e170c0118413004a026430d8713258608c4101854304ed026601b84ab0049018e084803680bf10f402f40258046009430d94b4804b008c07c802500c2061c052832b006e03ec1198009057a018c2f6832d06a20bbc11881d502ca217418782f480c70024012802301f200dc04c823301f6029419582bd04b601840c38195065a0d4419982ef04620a2c0b2885d00c62d1419d90fb0a1e2d1a07cc023006e06540c481d504620cb401281b90126002411982bd087206dc47580f9114a08047608f711e3e0cfc80541b9806e170c11980e10046104c0ca89f5031207541188009149e10e41968025042a085c02181b711d603e438e9063292906de31784e705da080417a4189813200940f78037001208cc0118195065a10e4118818880c70d840318f6e832b17b407d418981e20cac07082f502ca21741b28b2281f700dc2e180990466009402180230826002494285f507e60fdc118819500c2061c07d81cb03aa506c8f5835502d21b4c0498341061e0c040c440fb8012008c01b85c3013208cc2fa83f7032a00941f9825b04620f5c1ed80fb036e2fd44528db90c1a2d1c9e6851502ca21745f541b780c2010c209836108ee122424782c10a3e07ac04b40fb804601840c380370462170c2fa83db08264a14021809d237e06dc899824f03ca00cc45293cd01f5065601b80990b8617d41f983db0046104c9428233004a00240ca871d037210e40df8215012602842c8838f0c6223aa0dfc009006e170c04c82330bea0fcc21c8023082600941ed8043022a0d840f841b9808606e410b81cb2836418c19c919a832b00dc2e185f507ee0fcc1198009085e096a04cc023006e02642f480a503c5026601b8571037e00940118009032a179c0f08099087203c404983aa832b00dc0ec8023006e15a42b781c30ae200242e185f1032a088a0f8c0e1071d06fe2f48023037e029401b81e38ade15a42e185f1044506fe2f481be83c30cb401b856f0ad2104c00485c301460cac17385a109721064a3b82611bf5026601b856f0ae215a401184130012170c17385a10972026420c41bf806e15bc2b48023038607640df41c38b86028c1fd8222837f008c20985c300524a1401b80250373010c0708d74832b03c421c4025804600dc01280a5065608cc11880e5059d06260b38f6f10ba305c61782f71839042621e8ce0804b008c01b8025078e0fcc8a69165060e0cb424282330462037c0b3885d01032c2c59481a71645009601b8a4f087a008c20980090b8608cc01280df170a2e8c46285ed08720b9c1f7872f0a1a2e92012c43d01b9008e01b85c30046186c1188081008600942fa83d302124b0c3908188822b4b2c16081e503a206dc05041098046186c2e180250bea0f4c9428081006e06544398109022a506c0a4c09302910456011861b004a0424284803701020b5c0ca8061008608c411981150eea122c037c09720d61b4c03740b7858219cc05b41158c36170c2fa83d3250a0f6c94784770d1a122413b870d016e0b241604109806e0204011802505ae065430d85c310e6002411982310bea0fcc22f83d3250a010c327810903960754a0d835520d61b4c2bf830e82130654011861b004a49fc01b82310592020403080370086008c30d85c3004a17d41e992850c9e0b5c4398009046608c41f9845f07b60b040f281d1036e0454084906b114a0cd20cac009006e08cc11880230c36170c01285f507e6117c1e980810372065438a9484832b008c30d85c3004a17d41f9808107a6002401b82330462117c0dc80e1250a010c1d4820103aa065404641b9806e08cc070861b0b8606e438a87710eda1854246834f013e075410041b9806e08cc070861b0b864a140218231075208040ea8d74816f06e48dd406382ce21741874025806e020402180230c36170c2b4856f03a617c401281bf016e029420b806106220ccc019928500c6339a0dfc2a1069a0d2418540b7806e15c4118808103c20764004823308be00940118569016e03840e18a1b0086186c1ea819500ca31e41298611114a50b40df41c3813e2e8c5ba8ab505f60d1c5bf40b7806e010c30d8009075e09ec070809b1aea31e41a683490c2100962f8803703a615bc2b480810086008c30d85c3124a0094052841700c20c441998ce70066018e357916d0862130a012c009006e08cc118857108be0784011861b037a173c03180e1040222943b8876d09120092031c0230c36249401b81d90102010c11983af01c2026c04f8d7500ca018c1c28715091a1db2040c037046208cc011861b0012170c0408a810dea07542fa83d307e60e9c0cd845f05a61db445280e50401020601b82310466008c04082d701ca0e1a040c1c3006e10f411882330046186c00485c30aaa15a42b8856f03c2078c2f883c708be07c4052841706220ccc9428ce70d5e45b426184310e9e) (ReplayFast.packedGroup 6 0x342dc81ac83133ffc0c49034835b091c886419b893e41cc2aa8f2d032b0dfc20391128313302479c417b9df6059e207822682cb00b400d4155a11a41ca0a5c40502930d8c2dc824701ea1f7c005945d0fb104f67cc80191f1d04de2ad943a822b07f451d4109841a4912083c563007e041c8e1826b04de071a083c563021903ee125943c81f31bf42bc85730741031e1b18a2710c21f3c55e40938e06024a050c1ad239207ba049c7290125022e0458f99014214f4063823501163dd4078c5cd2505031e04580091f55028604580090142417476f80c586d602e612482af153d0286004808b0172028419088250f2a4ac475440b980324122050cf8301171ca406380f9011608d41ba872907623dc41fb80091f3a1c0c05c408b81f603e41fb80c70e5200240788703081a02840458f7106ea0ec405cc729018a3372045c6f300ba51fc23f823101720424045810681731ca414c82a50cfe0ddc5fa40a1818e03ec07880a10e520ec43818009017104260668ebc81430df405040c58e4a1c9c6f980c4820f017491a830281f7031c7bf40f9818e1ca42a3800901e21c0c29a809281e300247ce40c78e520024063836b01ba1c0c11a80b881bb00640048f92818f1004063930f105621b406e80df8e060ada06ed30f104a1e5400c800925623b62063c00900323e1c76282b1261d024e68186391152024c68040c591520a4c1c691e10be902e612480b92696031a050c40d0e06092406280a1095208c47d940cd84920282063ccdd12b209241e48cac818b103409e40c1a66a3aea05cccad0c72328a050c5bd01424cd2059c0c11475028699085fe813308741088b5481271c9438f82930c5e2302046c54327c902162a2851c810712cc0bd401b80360b0a00fc4b5003d01f61fb8bd280f7172c16e406f87ee139a032c3c50105018e33d91a480bf0ef4637403780122db2012c0650685008e1229037081e3cb2004c0091b5600dc2e1802300c6186c0378749004a012c2b88099082e183c15e8551074e4bf2012c02500c600246d5802300de1d24375861b006e170c20b887319ce183c2a8805f008643bc1b7405f80c600246d5802300de1d242e1861b082e339c1b9807a804b00dc00480630c3636ac01186e900de0dcc3b080250b8608cc02f80430e921b8c03e82cb083624741f184130c2202e40e589130c8610a43c18093010a2cfc0eb834b21ad01f601b800900c6186c1198dab004601bc1b980a080df009404681ef00c6186c0598eb1011a018c30d85c30132105c942803700de08540048dab10e646fca0d8023004a02cc02186e30dd20524052864f10d6154403e40b3806e01bc0468215008600246d5802300c61b8c374861b0b8619f43ac8745057a0264052841710e601848fb860f283646fc0e8855101d6042c08384530926024c6da4099801236ac01180630dd200dc30d82330dd60384679408d80de170c01b80630c3608cc0048dab00461b5c37586e9087a1bd40468099082e066c17482c50166453421a83070ee61c4c0b486d306f6083a059c0630c3600dc119843d039902660048dab0046018c30d803704661bac37480df19e5023637a883b0e8a0b4c4c7907903ea1842037c02501320314046803700c6186c0048dab00461bac11986e30dd2018402180b3050e01ba046c063006e186c01282330132039404640c5806e018c30d802504660264050c0e10119026601280091b56008c03186eb0c3600dc2e187450132010c05084170c1e154416481e48143002401b8063004a36ac01186eb0132010c050868905924b2a05cd037203610cc76a40a1806e08cc0704099801236ac01180630e8a1d642e180370c36009411986eb0dd21ae421e8099082e21cc899860f23ee21442a885910482111416482c103ca17cc0258333078e0284347816710ba305c60782f3183902861e382411b82028409880cd0da62c92050c13702823e2c0508e75136e3b4a050c1bb1f1d026621e805f08b2037203dc3c700f5018e01b84ab00c501ee1d3927e80c700dc119807b001236ac011803700c60fcc04c80a506a20cac13f409980c600dc8b2803700c601ec20980091b56008c2f585c304fe18f43528ca50405018e03d80091b56008c031832b014a164c21c406380f600940048dab004600dc03180430142029404c80b90bd601840c380990826170c942941b23d6024c43589130c6218f411886f88173104c2f580b30462031a050c0091b56008c2f5806300f6104c0048dab004600dc2e180b9042a08c405089130c6218f437c40b9806e00246d58023004a01ec2098063008610e407882310b86031c08a4063801236ac01183c70bd6018a04cc65f04621be42f9835080f700dc119803700f6459401b807b149e0ebc8a683f3001236ac011809911ee08c42f591370d4a1aa419980b902aa024c1c840b991ee1bd4183924d07fe128a03dc0091b56008c04c88f70b8602e41fb86f301f2029420b807b06660d140ef84e10bd60f94084879d0632031207cc0b9001236ac01186f30bd6077c22f836501c22e4205cc0091b56008c04c88f7004a00dc11885eb03be03e42a380b881f3077c22f88f700be0d9466b8cd91722168c0498cc68173282c08480c480fb01f404980b8813300246d580230bd600940048dab004600dc2e18233013203e4052841701f6)) (q (ReplayFast.packedGroup 6 0x1e8404f401b9bfa13ca003c031000e006c03ac0191ef900c600d8f7f000f08840188f01027a229c00340478a6603ca018c007027a009620085f8800f3e6c1108efb004a3804003801b027a02d403a822f008e3dc48eb812b00624dba03ac13d004a08840bb807501660262012c007003604f47cf802504423bea016c5b3087d009609b8025044200b40ac818b026a0eb2016c22f1ee200b40c58135102e2fb2016c3f9259a08bc0518545096e0bac27986d9231603a40168483011e4fac60293730321023e7058124805b12dc8c5802d089a3dc40218545013a0814047817b0eb6103c0db816b0c2d02760108043013a47d424382c11206049a012c221004904de110813704720fe42ad83790a8a1bb4a29818b026a317a095c12b1ca901ae14f829d00d60c92091c96910ae002c8f840759b5a38b2003c075000e0552079c0f32505027e00090a880eb3e6c003c01b03323e040cc8149003605b409e809f032a4c444128965144e08bc9888827112e209424f84010246399c2dc91190426001c03a4195a622209424f8401174e06544b28a27045e3c720d1c2691e45027e09e81490332006c0b681a32622209c44b882b1356209410e8379013e084c4dc8c8b24ee174413381bb034224ec03b41a3893e10049888825174e068c0cac0db0329027e10e8379013d068e1bc8f1315ae444a04fc09f1cad06660a482210332067612f8efc8333052409e9311104a100424f920682f7126c0bd8498816b3804108821d06f202d20a4c01b02923dfa0c4c3b31f7d0526110816d027a066479c840f033a05240c4419d84423ce47ff85631ffe08346244199844204f477d840f093e42920bdc42b085105b60bd801b027a05b40cc819b80323b120ccc40100324de480c416d82f604f4110893f06fa0064769852b02d9065646c9118826f10b409b417b803604f47bf82210fe2156c1be8edd093e3a442079112816b156c5a8401b816a006c0aac0191f21054e9bb9310816b02d40a9801b02aa04f20b6c0190b7209a40b68f2e82ab10041e2815520e502d60a9801b027a02d420090f702ab15542999300816b04f400d8153016a087429980190802055472c855d26010556200821302f6320a003c00702d902d6987882b135620944b28533080205540bd8533016a2ed20aac15502f74dac0cc4155803208bc0bd821302a905ee7348a271ce9055613383f5190630d454081c702aa12148394153803604f40a9817b212a4c3c41280190a661004769849f078a4c0488c855514e22b0c4c985a308fe2bd20bdc01b0032054c09e840126f242547c6416780320b320aac1a117b9054e00d813d02a6006476d801901ca23642008533261e2ed441285451aa23b4a0a9c01b0032039409e840102a639f418c80351b95054e00c84010a664de46e58bb5006a151473a4103843a2d52034c0db00d1006e00d8f9a8133059c716402582f63a9200dc02500360fd409e81032212054c87b844b02ba15547b883630132283c2b5815482a702641178f711f2e16e44eb4103804a006c1fa8389027a040c9b090f7089615540a98a0f0ad608bc7b8836302ab391410993f30d72363c7cf8d931bdd054e10e821102aa0654175815317a2068c0d3819d17fe31c4628815d10bd054e23c8c8109f613f464a8c5106b25202081c025003604f40a98102832b087410881551905054e0cd819508fa3e5c2978152832b4b742aa8f97093e06547c5419b843a08440cd839708fa320c297809f1ffd066e108821d07120554641852f1f2d055663f8471091612246408bd10386324a081c0250036012409e907325ca111c08181550a5e0e740c4c22f1ee1055681a8e7f0776084c0aa410381460874108912118ee153c2a68429191e32041d18f8a81a3034455a4069878a41cc98191090092028c03090d5192e076484e926f03e6040c034409f8aba3f5a012c13d00364c0c02480a3078a41cc0c481b91782066c243846d08fe318404f9103004a49520cdcb9f0b3a2f0a0c4d095078a036c0c4822f1ee20c240a4819b02ee210a0a4c1491e71062606d9095031206b477d4153845e02d47b88153186906c66269338803704f400d80e503620fc40df8e2d04262d5422581c6837f04f400d81b10896006c072813d03620fc40e38b55037e2c0a0e3c21d15024ada0dfc01b051106c60df84351d4a06c404d9034837f03941c481bf1c5a3b4476e83bb0a5e2ea45cf8bb508e2122c2448baf16262f0c0e1c4230afa4d4a0dfc0e5036239cc81a8213006a0544297849f16aa44f45da821d1502075436381bd0a4a12241d241b1a2ce39fc2dc81b0822716cc9ae401b803610d484a813d1f2e3a9404dc49f02a214bc85c401b878a011409e899307360f4c1ed83d9003603840898029250a06e43099273064a026c9378215292d06e647d810f17f1044e84a81b880370f14022839b07b20f6c1e98993212a04f460f8061047615cc2b581b900524a146738f97037e184c12791bf013a085c0ee81cf0226006c32484970e1a23020dfc8fb03a2043c68982a7052a1e940c681c301da19243868ee5118205445df41b98aaa3e5c7ce85b3037e06e48c841c383a2344c09687a48373215c61d81b8837f16cc8c8885710c21f2c0dcd3691da1059e0b38e38836338b40d88e72836f05dc1b18c58835b103c24f8c5b0016) (ReplayFast.packedGroup 6 0x14a4378404181460fe418d801900720104006900b06c6052c79180db0c0e025c3018b9080af013411080191d1e4f6c9b1402d807e3a7200dc08f003600b4110801900ae08bc809814b1e69015e00d802d044200b400c8ffb04323cd2016c00d0032407200dc02d00ae088400c822f07f212c429f805f1e3e4194a1487d91e1225940ac801a80af0064016822f00720104006900b06c6015c79180db012e1de202bc00d0032402c1b18ddf0496028408685991a7d00b61fc8039013205746b780b500720fe40ae8d6f003214fc9fc86ad086a1ae401689331b7e015c78a40b5803200347f381a31e4614a410486b90d59026604c8221003212c429f8ef9020e092c00c840307f23f8c6df836300ae4cec499816f0d723ec4059c15909e50286201824b01f621bc43687cf0f4e20ac1328c9b033e107a04cc5b3001a00648058fe7041a41fc9f89306811f003404780191d8a088402f8e8e811b1e7c86091ff255d01ee0068019201501360cd800d814202640a9800d001201340598fa8809b02d400c8099001a104c059804d007201fc00480450a72381c799815100c20324078879b0f261e643ca87d3210e42dc41283c5083e0f2c9c089eb086a1ae44c9839b07ae07148278d33011a3f54837947905b201ea078c0b526720262064c039001a002402680b5003202cc7998061013214e420980451ff200ec99981c50f361e4c3cc904f0f92421c85b8713078a150c6998fd5280210d44c9839b0aaa2d04106816b20d902d600c800d016600e403f8009016a01840c38ed71c0e036c2ca40b5816601340b6800c8167028408a8099803202647c640a1807206440348195009b01340e1800c809b101411380a101661254117804c816700e424a8166814300640508495003202cc04c8bb1207d02ce01c801901660fd4051807f001a168404c8dff078a3272059c019080a01345b08f6e809b00e400c8405212a526c02640a1880a003400480390166059a04fc06511d5026684a8038801b00e484a809f0132027c00680b5003202840918ed3046605247fa40a19bfe0fcc01c8089014a14cc81f8415014102d600c8039001a01a404f9041275e3b4c06480b904921f340d290c70b4e3722050c2bb0141027e05a8019013e100c09493790a7203c47604129807201a400640b39d822d8476b409f8032027c2019378813f00340598129046a027c01c4129880600e429c815501b6442411781571ff23ec494184a50251055629c8ed701934a0c415886d080609249ef93010b360752059c00d037a00e4034853901664a0a006c1ad001a02d204fc2bd1d750036006809f0192006429c80f11e3d0326201823f2635027e0ca84032636208c3cf82350322027c064413781420cdc36f82e4801b14e400c800d1e6a09a4826400d80323e4400c8539250616cc4128a6312ca00341e784951e3e41fc1178f14801b100c00c800d26f23a3a006cceb2162100c29c841f10461e7c415886d104a42ac4b280191a92351c76b85b3026e093460d81ab287a4abc0ba85830016003493e822d04860f820a4c20d03bd048e1589282822b4ce43ca88250a72107c1e583cd0072011499c81511a5100e601c80191c8501de30e8006809b091c0919092807300e451d8797112e084c1e189f9022a069c03b4039832200e400c8f7d0786052487b8555009a173c0aa822f0612064a0aac04d0b9e08e40a490f70aaa006402685b924424f5c7fb844b27f105260aa80191f1a00640268149045e3dba0bdc4b90119055600c81b7009904a65968824809b01340dd8019025208cc0268e59009a083400481df1cf504a6004804d1cf600e473593c91c5604a40f18e58825301347158009057e39ea026c155003200247c9804d03ae00640bd90f7046608d41098ac70bc207aca53801909fe021c7f181291fed05ee01c8019010e08cc7f3404d83ae002401c80190396407476c9165078628147fd817b03f2191454d83fd0482013461e41cb83ae07848b281ca83c300e420180191d8a24ec5c141d781ba078411981d683c7293c1d787cc83c3002400c8f9303c2078c52783af00320ad475141e3801200640e590431ff6089476c41cb880600640e581e283d7021c78a41e3810e3aea0f0c03900323b140f08fe700124074201843d170507860048019010e40720efc1b501ed0756a15928283970f0c3e641038426040a01cc1cb0072075400c8e791aca4d8a01cc039214607560e582210329017e125805e8397006472181cb046a07520ebc019010e3d7a0eac009016a00641df9247105626ac8328f6e8397072c0c841cd810e3d8a0e5c1cb14761e544128039077e514400c800926ca41242a092df20a1072e0e5801900120efc598904283970efc15a41c786fa366c9c441c3801205520dfc1b522924ac20ddc0191cf1032e4b280ca83730fe4051831b0b4214fc2e488ff05d506de9108f5e835b00647c641998ace15b422583f3056649248e4419580323be20c8c0191d4505ee79a816d80123cca0a4c5391b4620945318965079d04de2018b60826b0d4c09f40d180123e1204bc06109d2034404b412ba39e19ba093c0432836025a092c7d1266903ce1de87cc81d31c0c06640c18c46002431040b580323e4a059c8252156030204ec0191d75026600c9042811f006476c4031849610442de82af1112))) (q (q (ReplayFast.packedGroup 6 0x7c0ae80a700d6030c1fa83ed0b42070c11c80f9014609cc13a829105360dbc10040a387ea0c342e480a70b4201d405140c380f601ae05380bd006e038c00480c7098a007c0ae805b00920fd41f6910900d60c342d081410b9208e40518683038a16a410740a3a286465495c405b806e06dc205814c806f023c0ae83c501c203ec6fc800902ba061c972844f088e028c00f83f50b4241cc20991431fca15341738037093a090402d840b018652cc3d040e180b6102c1bf80e10012051c06340e1803e05740708dab00f601d41fa814481c30384053801f02ba0fd42d083c525ca111c18685c9089e078a070c01f018e02f40708c91003200240dc84bd02ba0f1402289510b7211740d580390b521f54232818306b902c60e1814f097a029c209815d07e214fc22591c10b4228748ca83132572199c00092bf01620ebc3c9926b011d05de25e853f02b627f20a3c1f3037105161e28045014e0c341cd85a12395031e6fc81230012007c209815d07e214fc258844b2382287408680a304224fe496e85a10b923cf4333817b0c91007e09e801f018e045401a916f26dd031e00f815d212a075c09e808f02ee1fda011c15d212a048a00fc01f018e008a077c1470195031e004818701de08bc0e180c7045e070c0b68177042d03be04780bb981200fa011c07b06fe008c0b3801f02ea127c00481890371007e0ae844b07e2425405e810d009205140c5838301c603bc05d822f003e070c1768b3b05b6032a0a2d0950289085621a8d08804702f42058022841f0ec410740ef843a03bc59b4189a23205dc3d091e500f505760048188817702f407183f9017a02ec8eb815d0706062c99f8214831304ac0c38189011d083e0e186ff06ea083c400421786c644d210ac3b11679084605183f90635083e36186c902dd07e62dc86c1138107ce0d685b903f1020e1fc84b705ce17240f980831fc908362ae8dbc8413211c8ea4203828602ca0fec14721f907e690487a1244907de99a804c816f201c05b410380da040a07cc04b01f107d6204942482cb12fc9784027804e05920f9c451089107c6204828e83df211c8ad40158812222a000c001002907ae000938283c7000413c41e18002205a0efc0012529075e0008c3a83ab000448341cb800241820e3c0011b6d07160008e16838700047b841bb80023b8a0dcc0011dc106de0008e2c835b000475a41ab80023b920d1c0011c3506760008e188337000470a41958002400a0c9c00120710646000905a830f00047cd417580023b720b9c00120a905be000905882db0004829416780023b7a0acc00120bd055e000902482ab000480b4153800240820a5c001204504e60009028825700047bf412980023642093c0011f39048e0008f96822b0004722410d80023a92083c0011f3d03ee0008d9281eb00046c640f38002409a078c00120b90376000905681b700047e240cb80023d3a064c0011fb502d60008fdc816700047d940a180023f7a04ec0011f9d0266000903a812f000481b408f80023e2a046c0011ce501fe0008ff280f700047684075800237ea02fc0012079015e0008fe8809b000480040478002401a020c0011ffd00fe0008f608073000475e40258002401200dc0011d8d00660008d4e801b3bec000c0250002100c07980408003064401c803f001a100c00d80011a3604ac00c948d271219a409c8ff6800300040ca403f801a006c01c803f0322346c11a8bd7003252347f194291f6100fe006801b007e08cc00d8235000252349c485cd1e2100fe0008e8a801b003400c804d007e05247f3403f8466006a018c62701810006000802581ba006a000c025080a4e24411879f02e620ac427886d104a42ac1de85bd049a071c60d94550bfe17f4957816f02ee05d434f85890b06002c000822d2716453c136855f0b2e1094402862b113a12bc3fa87090a72131c1b48742804b00c4026801b0466009400c8405003600240068ffb203a00fc02f4025808e009400c8405001a015c7f393971fe9011e023948d013a009400c840500363fd498d882b046a26ac8328fe2808f0094026824b0032101400d800d20324c6c415823513561f7c03d402580620104a468047080a006c04e8235004a3dd41b1906501ea0a343ec40258036010404e82350496006405e8009096214fc7f1836300ea3ec40ac802500fa17ac12b8375194501d6202816f07a2326a02bd0cb26661e6c3c989ab0f3e015a02fc01b001216ec13e401b80323e4400d893f0081015e1258d23193500961fc84b70165006e00d8041004a088412f8efe8083003403a401b80360104110819d077a50444d3404180720104021807f0036003400c90191d8a378c29c805700c210548ef80db1f8247ac21d81270232122c5da91b70c39015e00c800d0345010602083bd0032505c7af4041801a00e403f801b009a010429c8057075e0edc7f38de30aba35fc80e83710345015e29c800d0842006441280cb1fcd010600c800d2031006e03f801b0826015c05183f906361724020815d096214fc50e86f080830104110807f00be006405183f9063617242d885a11e3e35a41b188ff0372470478486b91545017e03f80a307f20c6c2e484b10826168429f8a1d11fe470435c82470bae023442b404181460fe418d85c9007201040ae8d6f003201fc0068de30346) (ReplayFast.packedGroup 6 0x9e00a806e803b0824a31400f822a003400482210256003c034810c801f04540068009044204ac1e280450152006c84a81d7086a029403080150386048c0c380af0fca1e6c3c98799020e026c4d590870f7e42dc09e8d3302c2032c91684a509ae1ae44d98027220a1fbc0d482d901ce003c1ad81090662007401f4027801a05ac0cf8178802b0454013800d0036005402c803f00ae013c1d78a4f02564f6c01f83630172002402783af149e20e2027c01b009e015c00d843500ba00240dd80bd00f501760a7892c80b308840274057801a006c68d804f889604aa00ac027007e015c02780150245015e0068d1b008d013e15e82f1047900f605284ee804f045401381bd001a425409582210012013a013c123022a009c006803d008f01a4095403d87120052013c1bd05e208da00ac00d0256005401e8027008e00ec08a40478bee0df468d91cf103600fc349813c804f00f409584c5013e04340139260807b00f409540158256005401ec00d024e00241104015898a031c095803b022a0034110866f021a17dc08a8015086a523c496403b8a22023a014c2f101b6077c114401f81a20924079401b801a00540048221003e04aa00ac127002a006c014801f001a16f401e813906fa088495882af0f261f6401d81592882028402e80b08077003403080a50076010c00d8015007a007c09c92b10f361f4c85081b30066495c014822107ee068c193841509620b9c02381c303aa03b40514047801a007c09c822107ee528201ec0c5003500ee00a801b003e00ae01580f30efa0092015c5bd0492031402381bf0271005600d8029003e003400a802b044203cc05c8363254e070a015c029013a0052008d2b10f361f4c00893350405005600d8029003e00342a280150442055c07980db24ea09240a194290f36431c053803b0386268c3e982050d72010c8c883dd09e215540d99426802b00a400d801f243207b40a08015005600ee02b915701e500ae00881af00490046930879b0fa61e4c01e85bd00b200440fb4015846200540af401b8052005400f800d003606ec110802b007200ec3139219096e059c0d687b900df08c40e1403b802a00a4006801f003608841fb81ab0076030404591b325ee470201dc015037606ac006803b0492007c00d822100520304006805d06ea0fdc00f80a50116328c20a853f238201bc0c0833d151900ae00a81b5003e00aa032c1ab00831034074402b803604940dd4029805200540864029824e048c99c80278f3621b40fa808e802b009c01f8015005200ac0da91d1013100aea1f8015803e00a401380f300ae00540aa4029803e003400482210255009e00f800d1a3604aa00fc00d00c2029402290950082007c0138d7125ba458c11781d3006604b40b14027838201048a69095004e05d40b9909310c2291c0eb80ae804f0f14006801f082e01048a68065212a0224022806107360e7c1ec85730ad6009c9428da1005200aca0d90750c3e046404888c11802097424840918e52065c0034027808a0e6c1ec83d7073e003400f841700824534032808900c2029406080bf012200ac83a8619021e074447d861f0542038c013847b0eae51ac07040e38a8611d43ae80e18266063435b80e0804f12441708d33004d00ae044806104a2093ca0d802a812301840f3874b0ea21814305941b0122126a070c16520dd02fe0e281b10031007e020914d212a003409180691326155400f802f837606c40e5401f801a4254020806913261554091914d003e06e4017807a803f453405f8193055e007a017c249005d010684a80452606264c1e28555218a03840ba8987008103862aa80e1032a06c401c40e1821a15544c340bf82a2372204fc1d70219019603282a7052e003403081170436187a032c00d01120184052914d00ca18741e281170c3e038c2498497013e1ca42a1800680cb003405f818500ca0382071c101020a0aac1518297008a0e7c0ee928081c30f1408b8465092d019614b806508ca486c46040bf822e02fc8a68297008a003403080a513260f14032861f1182073c394810b000e1d8c24940bf81c20f5c0068089014a0aac1518297008a264c1e28117017e125c94081cf08510386022911e80770dac0d5402d807a00b2001d231000600ec05991ab0099007e43281f4801b007c00640c781de048a049c5f709f214d404940c387d217142e385dd28b102fe0758462817b161c0f840bb83de4752058d0650385007e00f808f024e161c205824d0b7a471444840a7815e420c49940a380de45fa04ec4b70c4d02360fb80f080234bb4008944080ff0c5c9dc816080d7455c03f405b882a2d9a02cd1570165013e0938149007d00de0d6803900f612941bf8409285d002e2528512800b084c005800501ed002e124821304c603dc3ed800b12e9004e01a840d093e45e4056801322a9008e597832f1789007e01b805b003e008c04e808d24ea013c3cd87930fa61e7c02c405b803e00dc00480a3103a032200fc05b004600dc00f808d14761e6c3c989ab0f3e12f412380bf14be05ac3ea805e80b700dc02d800901460ab4035817281473e5401b406b806e007c0ae81770161008e0478023006e016e0a89150806f023c03580370012031c02d80a30176061a051c15d017a038c88484c5045e058a035c0bd006e038c00480c7098a)) (q (ReplayFast.packedGroup 6 0x66c02b8b3e803f000c376823c803700f429f91c103921bb40af8019811600ba00ac00b0219003e001807880170034001c00300161514060400b800a0434004800b000200d4007401184262c6a005c019096e001408685cf000200d4008800b0386005400d801f0051006e002810d0022000400180c1042a07b200ac003089607b4060400b80020024118800a80230014008812b003608c400a401b800a13dc00c401180320504002810d000212cc0048df922ca004410983af023e015401c4019800200140868031089610d400c807d0282006c0954019800637e404183f7000a0434032803108960ff401f8009008213cc0a08acf0092052c09c80f30e060062024c003000a04346fc808307ee01940188435008213cc0a08acf0f2e43743cd886d006a0ff401f8009222a025c04c80df00bd01062f58002806300c4001403f800637e41fb803d096214fc0248082807301ac04c4003801200040058231000500960d581670376010401c4015821a00940474003807e000400280090a8a005421a844b025637e404285550726000c0dd403f83860d8c002800100da0dd45c8403b86ea2c8a016ca4b011d00360c3803b012601e40958001001a488401f400d801a04f40168123009e023a016c001042637e407d8a0f045e070c016836304ce078406587d902e23442027c5b91d6e0272006cdf901f6022c00680c70196048c027809d845e070a049c1070126000401f820b27b21f643e2820c8127041c03c812b0076000407d8df90b72084c9ec87d912ca1ecc88e8123141e08bc016800d0386032c407813c8077000401d812681230304081406d80da0392046d2cb012500b6033802c80230fcc008408387b2030a03fc07f02d101ce03386188093016450e400d81224b7402483f1011a002429f84610019018e03c812a803b016400e4025898a000401a837f00f20ed413891690012009420480830f261e5c408889721ba20849328073222a129c2a481110cb6018a041ca3b0001018e22d831f00c5005622186e91b49003600a800c807b00f4006401d803a003203fc07f001900b60168082812700b405b4091805a2d8a046c3510019022e699800c811303fc00640878f4a003203dd1b7001901e6110800c80eb12b4006407181aa0032037c02d05fd01a6869800c80cf105c0064065805a0b9a030c0cf001900ce016803280bb035c006405b81a6003202cc4150019013e252804e80af0aac152818c809f1b242dc82db0f62218442485d916fa135a026c1f9030d011e5858b11034a2c3a022c44b07e246a2021c6c50d823dda01bc00d00ce05f4069402f80b60032016c0a5001900ae054823a804f12841c0803500e21ddc0d38427247500760048b6680370f0449640198f3621b415b4015882a0294258844b140201e433392c68023112c0cc8398800b0024093800500760052007c075280e0672005c03f010e049a002c2350385000e1e08004800300540e18115001a000411a8221008d00060078115001a018400d80150386000c0008415030212f42db800b002204ac110801904aa295c0ff801d08d2009ca3f9213224e11b44594027897a11f42a183b90269007625e8181082a18fc21592132342149a00cc4bd03021054030939308d1004620a80610c3e11a49c98a56801712042379212800300440058115001a006411080010255006600880030016003c08a801b086a00540e18019025600b4056879b0f321f4c85b808d227e048c25b815b00fa00aa00cc01100160454000d0950246027c000800f022a006c21a80ab01361e6c3e9808c8023000c005800f022a00540e181bb0032324401c8167081a0044095801d026e1c04066401d822a006c0b380110256003c84a8123013e06ec21a81b9003a01da008c00f037610340058039001a000c00a81c306fa088400886930245004625b815b00fa0192001c00b0006048c013810d0022003c0934011822a4254008812a804f000c0918115001a4254095822107ee006c05284150a7e00f425882bb0b8a287499140038016003c00180370375000e0fe800b022a006c21a802703d6000c01784d2800721044249087148e000a017c00f0a5e03c48ab804c804f07f4005800f022a006c21a8027025624b42dd801b086a24b41d9806a804f0454006841503fa002c00780a500360224223800101561e4c01381c7016a02cc0ed945f0191009e08a801b088e00340448415001e029425280fb024e023c69581db030d002e0078127022a00340868027044204ac84a8123005e4ce452380cb0016023a017c115001a009c110812b212a003c091801b013e043421a802f033a071400e809b0346066c2a18181286900be086800f022a0034013822102564254091801b013e0f1421a80150386011499c809b0f3621b4017910107ae04f40218061030216dc12a8a5703f6509c0f28315027500be2aa802f1b9207d40c94045822a00540e1800d004e08840959095001e048c00d809f078a10d40bf82e3008a0f4c1ef8415220204ec2aa802f0c3a01dc39480bb09ca024c0c84045822a00340bf810d004e003c110812b212a048c00d8447078a0c9c21a806101b24ce404d83570f36268c02291010aaa41bc01784c1232211a40c84045822a0034030817f01b20d5c007822102564254091801b07ae11a40c887e500ed) (q (ReplayFast.packedGroup 5 0x4c000400b8006002c000816f000e00140d592330f2e225c01640078016041c005800700b2019c03b40078016003400c80770016000c00f801d00020d8c0e18063001a00440b0803702360b1c14a8299001e0064003835b002e04c4097812d065e08ec025802100d24b2c47d857300461dbc037839504262d5c5a9859d169d008e6fc84750ea212040b28fe500e500861ad860b0c0601844d786b708ea120401981d30119005e1b181c30022007c00e835b00ba016c010801700460cbc4d7402380060d8c0e18063001a0584240848b07360f5c18b813e803f000c005800d0022058401b80191bf219f4348807700e201ec03a8086803b00441b181c3065e000c0058011001a006400380790002008c088810d024604f400e81a701361d445db93530ca2007a00ec00302460034086801100320d6c3b785290039008e001800b06c6070c0068161023a0d7c1b38b15162e1934345887d0fda255418b8b0c803b002c00092330f3242dc3c9836303860034012807906be0d9c0888187027a007404d849f26da195c00f868b11be2f2c19487bd16f21c1c0908052803f04a407a800124661e5c44b879b13561e4c1af836710fa21fc12c8051031e081c0f4802708810046005800d0032001c0128011003e1d8c3a8875d00450096001809e8047000c005800d00020d7c1b388af050a2cd4599887d030e0434091813d113228ec0898cec802300440004019800600041ad8543003221540b080810023003c008401f86b6011c0d08080803b1afc7434015803601b2005c01b000201b4005400f81120b4408d400b80360434005800f000200d4026400f8006002c00087290012003c3698855046200740128013827a004c093400b8006002c0008729002a001400f81c30da60d9401d401f8006002406e823103990056001800b00f2054c884817503ae003e005872901822cba005c0030002050400d800f002a05d40b68acf0f3621b400f823d00060054000801b02ea003c0b68141159e1e6c436801f0e52002a00fc00300120aa406e40158036003c39480150012007c0b381bb004a14b4206870304620adc0e1886910961cfa00fc01b001e04f40008141159e1e6485b80150e5202540e182310121005600d823d065e0c8c58387290086002e060832302820054005401b800a003200ac00d002a003c5974015800603f2007c00300fd002e5c880230e762ed2001c0010006003403680790256112c1f8800b0e52030400792b703b232e2007c0030475002e005800100060034036400b801e04ac22583f10016000c00a8107003615146fc802b141e4adc2b5801f163201145a186830cfe) (ReplayFast.packedGroup 1 0x14000800313f1001600d810c8007000400a8007000a002c00180590031000e0038005021a000c09180070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33011 : (runProg 6 (evenMask 217) (s33011,get4 s33011 0) p33011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h24 h38 h52 h56 h74 h80 h85 h86 h88 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33011 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R Z7541 u104 104),(R u1 Z3 1)⟩,⟨(R u91 Z982 91),(R Z4454 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1960 37),Z5085,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2834,(R Z6582 u99 99),Z2834,Z2834⟩⟩,⟨⟨Z175,Z3860,Z175,Z175⟩,⟨(R Z1331 u10 10),Z4590,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2262 108),(R Z5393 u56 56),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6860 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4084,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1513,Z4724,Z1513,Z1513⟩,⟨Z2394,(R Z5848 u56 56),Z2394,Z2394⟩,⟨Z3211,(R (R Z7050 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z765,Z4236,Z765,Z765⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z4845 u8 8) u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2594,(R (R Z6191 u10 10) u74 74),Z2594,Z2594⟩,⟨Z3331,(R (R Z7251 u10 10) u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,(R Z7742 u104 104),(R u65 Z25 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4492,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5144 u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6670,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z193,Z3886,Z193,Z193⟩,⟨(R u91 Z1387 91),Z4624,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2281 37),Z5536,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3118 57),(R (R Z6907 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z624,Z4118,Z624,Z624⟩,⟨Z1539,(R Z4756 u8 8),Z1539,Z1539⟩,⟨Z2431,(R (R Z5964 u10 10) u74 74),Z2431,Z2431⟩,⟨Z3259,Z7122,Z3259,Z3259⟩⟩,⟨⟨(R u16 Z789 16),Z4276,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1763,(R Z4865 u8 8),Z1763,Z1763⟩,⟨(R u52 Z2657 52),(R (R Z6226 u10 10) u74 74),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3384,(R (R Z7278 u10 10) u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3742,(R Z7784 u99 99),(R u65 Z62 65)⟩,⟨Z1148,Z4528,Z1148,Z1148⟩,⟨(R (R Z2141 u10 10) u44 44),Z5180,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2941 121),(R (R Z6754 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4006 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1404 27),(R Z4658 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),Z5670,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,(R Z6983 u99 99),Z3172,Z3172⟩⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,⟨(R u27 Z1570 27),(R Z4777 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2464,(R (R Z6036 u10 10) u74 74),Z2464,Z2464⟩,⟨(R Z3289 u56 56),(R Z7151 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z903,Z4306,Z903,Z903⟩,⟨(R u52 Z1834 52),(R (R Z4894 u8 8) u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6366 u99 99),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3473,Z7348,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R Z7815 u104 104),(R u65 Z115 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z4560,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u108 Z2197 108),Z5340,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2974 121),Z6803,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4040 u8 8),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1470,Z4690,Z1470,Z1470⟩,⟨Z2365,Z5767,Z2365,Z2365⟩,⟨Z3194,(R Z7013 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4200,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u16 Z1616 16),(R Z4815 u8 8),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u52 Z2557 52),Z6114,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3306,(R (R (R Z7207 u10 10) u74 74) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u86 Z927 86),Z4416,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u101 Z1896 101),(R Z5051 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u86 Z2786 86),(R Z6534 u99 99),(R u86 Z2786 86),(R u86 Z2786 86)⟩,⟨Z3551,Z7512,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7556,(R u1 Z9 1)⟩,⟨(R u52 Z999 52),Z4462,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1970 37),(R Z5111 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2840,(R Z6594 u99 99),Z2840,Z2840⟩⟩,⟨⟨Z179,Z3866,Z179,Z179⟩,⟨(R Z1357 u74 74),Z4598,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2266 108),Z5403,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u52 Z3070 52),Z6877,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u91 Z557 91),Z4092,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1524 u22 22),Z4732,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2404,Z5852,Z2404,Z2404⟩,⟨Z3234,(R Z7059 u99 99),Z3234,Z3234⟩⟩,⟨⟨(R Z771 u80 80),Z4244,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,(R Z4851 u8 8),Z1712,Z1712⟩,⟨(R u52 Z2601 52),(R (R Z6196 u10 10) u74 74),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3351,(R (R Z7256 u10 10) u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R Z7747 u104 104),(R u65 Z29 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4500 u56 56),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u57 Z2076 57),Z5151,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2924 57),(R (R Z6714 u10 10) u74 74),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z247,(R Z3974 u8 8),Z247,Z247⟩,⟨(R u91 Z1391 91),Z4632,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2291 37),(R Z5568 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3137 121),(R (R Z6912 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4126,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u86 Z1543 86),(R Z4761 u8 8),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2435,Z5990,Z2435,Z2435⟩,⟨Z3264,Z7135,Z3264,Z3264⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4284,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1787,(R (R Z4872 u8 8) u56 56),Z1787,Z1787⟩,⟨(R u52 Z2667 52),Z6250,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3432,(R (R Z7284 u10 10) u74 74),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,(R Z7789 u99 99),(R u65 Z68 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4536,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2148,(R Z5188 u56 56),Z2148,Z2148⟩,⟨(R u121 Z2945 121),(R (R Z6759 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z331,(R Z4016 u8 8),Z331,Z331⟩,⟨(R u91 Z1424 91),Z4664,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2341,Z5716,Z2341,Z2341⟩,⟨Z3178,Z6996,Z3178,Z3178⟩⟩,⟨⟨Z679,Z4168,Z679,Z679⟩,⟨(R u91 Z1584 91),(R Z4786 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),(R Z6067 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3294,(R (R Z7177 u10 10) u74 74),Z3294,Z3294⟩⟩,⟨⟨(R Z909 u22 22),Z4372,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1878 37),(R Z4901 u8 8),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2738 101),Z6377,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3495,Z7357,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3822,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,Z4568,Z1254,Z1254⟩,⟨(R u108 Z2250 108),Z5353,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2978 121),(R Z6830 u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4048 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1495 u85 85),Z4700,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2371,Z5774,Z2371,Z2371⟩,⟨Z3198,Z7025,Z3198,Z3198⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4210,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u16 Z1625 16),(R (R Z4822 u8 8) u56 56),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2574,(R Z6136 u99 99),Z2574,Z2574⟩,⟨Z3310,(R (R Z7213 u10 10) u74 74),Z3310,Z3310⟩⟩,⟨⟨(R u27 Z938 27),Z4428,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1901 101),Z5063,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u86 Z2792 86),Z6545,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3569,(R Z7523 u104 104),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R Z7699 u99 99),(R u1 Z16 1)⟩,⟨(R u52 (R u24 Z1007 24) 52),Z4472,(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R u37 Z1974 37),(R Z5123 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2854,(R Z6610 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z185,Z3875,Z185,Z185⟩,⟨(R u91 Z1378 91),(R Z4606 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2270 108),Z5409,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3097 108),(R Z6893 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z570 16),Z4100,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1529,(R Z4744 u8 8),Z1529,Z1529⟩,⟨Z2414,(R Z5863 u56 56),Z2414,Z2414⟩,⟨Z3241,Z7084,Z3241,Z3241⟩⟩,⟨⟨(R Z775 u80 80),Z4252,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1735 u38 38),(R (R Z4855 u8 8) u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R (R Z6203 u10 10) u74 74) u104 104),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3359,(R (R (R Z7262 u10 10) u74 74) u99 99),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,Z7761,(R u65 Z33 65)⟩,⟨(R u86 Z1139 86),Z4512,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u121 Z2109 121),Z5156,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2932 121),Z6730,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z3980 u8 8),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u27 Z1395 27),Z4642,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),Z5591,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3144 121),Z6921,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z648,Z4140,Z648,Z648⟩,⟨Z1549,(R Z4765 u8 8),Z1549,Z1549⟩,⟨Z2443,(R Z6000 u104 104),Z2443,Z2443⟩,⟨Z3270,(R Z7140 u99 99),Z3270,Z3270⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4292,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1819,(R Z4882 u8 8),Z1819,Z1819⟩,⟨Z2700,(R Z6261 u104 104),Z2700,Z2700⟩,⟨Z3441,(R Z7311 u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R Z7796 u99 99),(R u1 Z90 1)⟩,⟨Z1194,Z4544,Z1194,Z1194⟩,⟨Z2160,(R Z5204 u56 56),Z2160,Z2160⟩,⟨(R u57 Z2949 57),Z6769,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z347,(R Z4026 u8 8),Z347,Z347⟩,⟨(R u91 Z1428 91),Z4672,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2350 u38 38),Z5735,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3182,(R (R Z7001 u99 99) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z686 16),Z4178,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1591 91),(R Z4793 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2529 121),Z6092,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3298,(R (R Z7182 u10 10) u74 74),Z3298,Z3298⟩⟩,⟨⟨(R u86 Z914 86),Z4394,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z4948 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2758,Z6390,Z2758,Z2758⟩,⟨Z3521,(R Z7364 u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3833,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4575 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2254 108),(R Z5369 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2982 121),Z6847,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,⟨Z1500,Z4708,Z1500,Z1500⟩,⟨Z2378,(R Z5779 u56 56),Z2378,Z2378⟩,⟨Z3203,(R (R Z7037 u10 10) u74 74),Z3203,Z3203⟩⟩,⟨⟨(R u16 Z728 16),Z4218,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1654 u88 88),(R Z4826 u8 8),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2586,Z6158,Z2586,Z2586⟩,⟨Z3314,(R (R (R Z7240 u10 10) u74 74) u104 104),Z3314,Z3314⟩⟩,⟨⟨(R u27 Z954 27),Z4438,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1936 101),Z5075,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u86 Z2798 86),Z6552,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3575,Z7530,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R Z7735 u99 99),(R u65 Z20 65)⟩,⟨(R Z1036 u88 88),Z4482,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5134 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2858,(R Z6624 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z189,Z3881,Z189,Z189⟩,⟨(R u91 Z1382 91),Z4616,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2274 108),(R Z5517 u56 56),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3110 57),Z6900,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4108 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u86 Z1535 86),(R Z4751 u8 8),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2427,Z5943,Z2427,Z2427⟩,⟨Z3251,Z7092,Z3251,Z3251⟩⟩,⟨⟨(R u16 Z781 16),Z4266,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1759,(R Z4861 u8 8),Z1759,Z1759⟩,⟨(R u52 Z2650 52),(R (R Z6212 u10 10) u74 74),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3376,(R (R (R Z7267 u10 10) u74 74) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R (R Z7773 u99 99) u104 104),(R u1 Z39 1)⟩,⟨(R (R u86 (R Z1143 u85 85) 86) u88 88),Z4520,(R (R u86 (R Z1143 u85 85) 86) u88 88),(R (R u86 (R Z1143 u85 85) 86) u88 88)⟩,⟨Z2134,Z5176,Z2134,Z2134⟩,⟨(R u121 Z2936 121),(R Z6740 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u86 Z293 86),(R Z3988 u8 8),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u27 Z1399 27),Z4650,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),Z5616,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3158,Z6948,Z3158,Z3158⟩⟩,⟨⟨Z666,Z4148,Z666,Z666⟩,⟨(R u27 Z1560 27),(R Z4770 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u16 Z2450 16),Z6031,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3277,(R Z7146 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R u65 Z866 65),(R Z4299 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1825,(R Z4887 u8 8),Z1825,Z1825⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6282,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3447,Z7318,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R Z7807 u104 104),(R u1 Z100 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4552,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2188,(R Z5264 u56 56),Z2188,Z2188⟩,⟨(R u57 Z2953 57),(R Z6797 u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z352,(R (R Z4035 u8 8) u56 56),Z352,Z352⟩,⟨Z1447,(R Z4680 u56 56),Z1447,Z1447⟩,⟨(R Z2355 u38 38),(R Z5747 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3187,(R Z7007 u99 99),Z3187,Z3187⟩⟩,⟨⟨Z706,Z4186,Z706,Z706⟩,⟨(R u91 Z1598 91),(R Z4797 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2552 52),Z6097,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3302,(R (R Z7187 u10 10) u74 74),Z3302,Z3302⟩⟩,⟨⟨(R u86 Z922 86),Z4404,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u101 Z1892 101),(R Z5017 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6498 u99 99),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3546,(R Z7372 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3841,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4584,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2258 108),Z5379,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6853 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4076,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1506,(R Z4714 u56 56),Z1506,Z1506⟩,⟨Z2382,(R Z5785 u56 56),Z2382,Z2382⟩,⟨Z3207,(R (R (R Z7044 u10 10) u74 74) u99 99),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z734 16),Z4226,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z4835 u8 8),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2590 u116 116),(R (R Z6178 u10 10) u74 74),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3319,(R (R Z7246 u10 10) u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z971 91),Z4446,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1940 101),Z5081,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2824,(R (R Z6570 u99 99) u104 104),Z2824,Z2824⟩,⟨Z3591,(R Z7536 u99 99),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3603,(R Z7543 u104 104),(R u1 Z5 1)⟩,⟨Z985,(R Z4456 u56 56),Z985,Z985⟩,⟨(R u37 Z1961 37),Z5086,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2836,(R Z6584 u99 99),Z2836,Z2836⟩⟩,⟨⟨Z176,Z3861,Z176,Z176⟩,⟨(R Z1354 u74 74),Z4592,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2263 108),(R Z5399 u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6862 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4086,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1516,Z4726,Z1516,Z1516⟩,⟨Z2398,(R Z5849 u56 56),Z2398,Z2398⟩,⟨Z3219,(R (R Z7051 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z766,(R Z4238 u56 56),Z766,Z766⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4847 u8 8),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2595 52),(R (R Z6193 u10 10) u74 74),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3337,(R (R Z7252 u10 10) u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R Z7743 u104 104),(R u65 Z26 65)⟩,⟨(R u21 Z1057 21),Z4494,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u57 Z2067 57),Z5145,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6682,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3888,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1388 91),Z4626,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2284 37),(R Z5538 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3123 57),(R (R (R Z6908 u10 10) u74 74) u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4120,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u86 Z1540 86),(R Z4757 u8 8),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2432,Z5966,Z2432,Z2432⟩,⟨Z3260,(R Z7128 u99 99),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z790 16),Z4278,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1773,(R Z4866 u8 8),Z1773,Z1773⟩,⟨(R u52 Z2661 52),(R (R Z6230 u10 10) u74 74),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3385,(R (R Z7280 u10 10) u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3743,(R Z7785 u99 99),(R u65 Z64 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4530,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R (R Z2143 u10 10) u44 44),Z5182,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2942 121),(R (R (R Z6755 u10 10) u74 74) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4008 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1421 91),(R Z4659 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2325,Z5671,Z2325,Z2325⟩,⟨Z3173,Z6986,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z673 16),Z4160,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1571 27),(R (R Z4780 u8 8) u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2467 108),Z6061,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R Z3290 u56 56),Z7158,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R Z905 u22 22),Z4308,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u52 Z1837 52),(R (R Z4898 u8 8) u56 56),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u101 Z2729 101),(R Z6368 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3475,(R Z7353 u99 99),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R Z7816 u104 104),(R u65 Z116 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z4562,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2200 108),Z5341,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2975 121),Z6804,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4042 u8 8),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1476,Z4692,Z1476,Z1476⟩,⟨Z2367,Z5769,Z2367,Z2367⟩,⟨Z3195,(R Z7014 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4202,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z4819 u8 8),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2560,Z6126,Z2560,Z2560⟩,⟨Z3307,(R (R Z7209 u10 10) u74 74),Z3307,Z3307⟩⟩,⟨⟨(R u86 Z928 86),Z4420,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u101 Z1897 101),(R Z5053 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u86 Z2788 86),(R Z6536 u99 99),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3563,(R Z7513 u99 99),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,(R Z7688 u99 99),(R u1 Z10 1)⟩,⟨(R u24 Z1001 24),Z4466,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1971 37),Z5115,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2841,(R Z6598 u99 99),Z2841,Z2841⟩⟩,⟨⟨Z180,Z3868,Z180,Z180⟩,⟨(R Z1358 u74 74),Z4600,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2267 108),(R Z5404 u56 56),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3075 u44 44),(R (R Z6884 u10 10) u74 74),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z558 91),Z4094,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1526 u22 22),(R Z4733 u8 8),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2406,(R Z5853 u56 56),Z2406,Z2406⟩,⟨Z3236,(R Z7060 u104 104),Z3236,Z3236⟩⟩,⟨⟨(R Z772 u80 80),Z4246,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1726,(R Z4852 u8 8),Z1726,Z1726⟩,⟨(R u52 Z2604 52),(R (R (R Z6198 u10 10) u74 74) u99 99),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3352,(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,Z7754,(R u65 Z30 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4502,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u121 Z2093 121),(R Z5153 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),(R Z6722 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z3976 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1392 91),(R Z4634 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2294 37),(R Z5582 u56 56),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3138 121),(R (R Z6914 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4128,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u86 Z1544 86),(R Z4762 u8 8),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2437,(R Z5994 u99 99),Z2437,Z2437⟩,⟨Z3265,Z7136,Z3265,Z3265⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4286,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1788,(R Z4874 u8 8),Z1788,Z1788⟩,⟨(R (R u52 Z2670 52) u56 56),Z6254,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3433,(R (R Z7285 u10 10) u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,(R Z7790 u99 99),(R u65 Z71 65)⟩,⟨(R u24 Z1158 24),(R Z4538 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2154 108),Z5190,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2946,(R (R Z6761 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z332,(R Z4020 u8 8),Z332,Z332⟩,⟨(R u91 Z1425 91),Z4666,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2342,Z5732,Z2342,Z2342⟩,⟨Z3179,Z6998,Z3179,Z3179⟩⟩,⟨⟨Z680,Z4172,Z680,Z680⟩,⟨(R u91 Z1585 91),(R Z4787 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2493 57),(R Z6068 u99 99),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3295,(R (R Z7178 u10 10) u74 74),Z3295,Z3295⟩⟩,⟨⟨(R u86 Z910 86),Z4380,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R u37 Z1879 37),(R Z4902 u8 8),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),Z6378,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3496,Z7359,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3823,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4570,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2251 108),Z5363,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2979 121),(R Z6839 u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4050,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1496,Z4702,Z1496,Z1496⟩,⟨Z2374,(R Z5775 u56 56),Z2374,Z2374⟩,⟨Z3199,Z7029,Z3199,Z3199⟩⟩,⟨⟨Z724,Z4212,Z724,Z724⟩,⟨(R u24 (R u16 Z1626 16) 24),(R Z4823 u8 8),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2577,(R Z6138 u104 104),Z2577,Z2577⟩,⟨Z3311,(R (R Z7214 u10 10) u74 74),Z3311,Z3311⟩⟩,⟨⟨(R u27 Z941 27),Z4430,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1902 101),Z5067,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u86 Z2794 86),Z6546,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3570,Z7525,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,(R Z7703 u99 99),(R u1 Z17 1)⟩,⟨(R u52 (R u24 Z1008 24) 52),Z4474,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u101 Z1998 101),Z5125,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2855,(R Z6611 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z186,Z3876,Z186,Z186⟩,⟨(R u91 Z1379 91),(R Z4608 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2271 108),(R Z5412 u56 56),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3100 u116 116),Z6896,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z582 16),Z4102,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1530,(R (R Z4747 u8 8) u56 56),Z1530,Z1530⟩,⟨Z2415,(R Z5869 u56 56),Z2415,Z2415⟩,⟨Z3245,Z7085,Z3245,Z3245⟩⟩,⟨⟨Z776,Z4258,Z776,Z776⟩,⟨(R Z1737 u38 38),(R Z4856 u8 8),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R (R Z6204 u10 10) u74 74) u104 104),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3372,(R (R (R Z7263 u10 10) u74 74) u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,Z7767,(R u65 Z34 65)⟩,⟨(R u86 Z1140 86),Z4514,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2112,Z5172,Z2112,Z2112⟩,⟨(R u121 Z2933 121),(R (R Z6731 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u86 Z285 86),(R Z3982 u8 8),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u27 Z1396 27),Z4644,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),Z5601,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3149 121),(R Z6923 u99 99),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z656,Z4142,Z656,Z656⟩,⟨(R u27 Z1554 27),(R Z4766 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u16 Z2444 16),Z6018,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3271,(R Z7142 u99 99),Z3271,Z3271⟩⟩,⟨⟨Z830,Z4294,Z830,Z830⟩,⟨(R u52 Z1821 52),(R Z4883 u8 8),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u37 Z2703 37),(R Z6262 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3443,(R Z7312 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3783,(R Z7803 u104 104),(R u1 Z91 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4546,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2168 u74 74),Z5223,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2950 57),(R Z6770 u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z348,(R Z4028 u8 8),Z348,Z348⟩,⟨(R u91 Z1429 91),Z4676,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2351 u38 38),Z5736,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3183,(R Z7003 u99 99),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z687 16),Z4180,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1592 91),(R Z4794 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2537,Z6093,Z2537,Z2537⟩,⟨Z3299,(R (R Z7183 u10 10) u74 74),Z3299,Z3299⟩⟩,⟨⟨(R u86 Z916 86),Z4396,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨(R u101 Z1889 101),(R Z4975 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6398,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3524,(R Z7365 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3835,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4576 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2255 108),Z5376,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2998,(R (R Z6848 u99 99) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u27 Z518 27),Z4060,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1501,(R Z4710 u56 56),Z1501,Z1501⟩,⟨Z2379,Z5780,Z2379,Z2379⟩,⟨Z3204,(R (R Z7039 u10 10) u74 74),Z3204,Z3204⟩⟩,⟨⟨(R u16 Z729 16),Z4220,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1655 u80 80),(R Z4827 u8 8),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2587,Z6162,Z2587,Z2587⟩,⟨Z3315,(R (R Z7242 u10 10) u74 74),Z3315,Z3315⟩⟩,⟨⟨(R u91 Z964 91),Z4440,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1937 101),Z5076,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u86 Z2799 86),Z6558,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3578,(R (R Z7531 u99 99) u104 104),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7736 u99 99),(R u65 Z21 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4484,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5136,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2887,(R Z6628 u104 104),Z2887,Z2887⟩⟩,⟨⟨Z190,Z3882,Z190,Z190⟩,⟨(R u91 Z1383 91),Z4618,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2275 108),Z5521,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3111 57),(R (R Z6901 u10 10) u74 74),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4112,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1536,(R Z4752 u8 8),Z1536,Z1536⟩,⟨Z2428,Z5958,Z2428,Z2428⟩,⟨Z3252,Z7093,Z3252,Z3252⟩⟩,⟨⟨(R u16 Z783 16),Z4270,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1760,(R Z4862 u8 8),Z1760,Z1760⟩,⟨(R u52 Z2651 52),(R (R Z6222 u10 10) u74 74),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3378,(R (R (R Z7269 u10 10) u74 74) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R (R Z7774 u99 99) u104 104),(R u1 Z41 1)⟩,⟨(R (R u86 (R Z1144 u85 85) 86) u88 88),Z4522,(R (R u86 (R Z1144 u85 85) 86) u88 88),(R (R u86 (R Z1144 u85 85) 86) u88 88)⟩,⟨(R Z2138 u44 44),Z5177,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2938 121),(R (R Z6748 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z295,(R Z3996 u8 8),Z295,Z295⟩,⟨(R u27 Z1400 27),Z4652,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),Z5636,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3161,(R Z6950 u99 99),Z3161,Z3161⟩⟩,⟨⟨Z668,Z4150,Z668,Z668⟩,⟨(R u27 Z1564 27),(R Z4772 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u16 Z2451 16),Z6032,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3280,(R Z7147 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R Z878 u85 85),(R Z4300 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u52 Z1828 52),(R Z4888 u8 8),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u37 Z2714 37),Z6358,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3449,Z7343,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R Z7809 u104 104),(R u1 Z101 1)⟩,⟨(R Z1199 u88 88),Z4554,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2193 u44 44),Z5276,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2954 57),(R Z6798 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z380,(R (R Z4036 u8 8) u56 56),Z380,Z380⟩,⟨(R u21 Z1455 21),Z4684,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2358,(R Z5748 u56 56),Z2358,Z2358⟩,⟨Z3188,(R Z7008 u99 99),Z3188,Z3188⟩⟩,⟨⟨Z707,Z4188,Z707,Z707⟩,⟨Z1606,(R Z4798 u8 8),Z1606,Z1606⟩,⟨(R u52 Z2553 52),Z6098,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3303,(R (R Z7204 u10 10) u74 74),Z3303,Z3303⟩⟩,⟨⟨Z924,(R Z4406 u56 56),Z924,Z924⟩,⟨(R u101 Z1893 101),Z5020,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6500 u99 99),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3547,(R Z7374 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z172,Z3854,Z172,Z172⟩,⟨Z1307,Z4586,Z1307,Z1307⟩,⟨(R u108 Z2259 108),Z5380,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6854 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4078,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1507,(R Z4716 u56 56),Z1507,Z1507⟩,⟨Z2388,Z5788,Z2388,Z2388⟩,⟨Z3208,(R (R (R Z7045 u10 10) u74 74) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z739,Z4228,Z739,Z739⟩,⟨Z1659,(R Z4836 u8 8),Z1659,Z1659⟩,⟨(R Z2591 u116 116),(R (R Z6180 u10 10) u74 74),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3321,(R (R Z7247 u10 10) u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u91 Z973 91),Z4448,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1941 101),Z5082,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2827 u56 56),(R (R Z6572 u99 99) u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3593,(R Z7537 u99 99),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R Z7544 u104 104),(R u1 Z6 1)⟩,⟨Z989,Z4458,Z989,Z989⟩,⟨(R u37 Z1962 37),Z5104,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2837,(R Z6590 u99 99),Z2837,Z2837⟩⟩,⟨⟨Z177,Z3863,Z177,Z177⟩,⟨Z1355,Z4594,Z1355,Z1355⟩,⟨(R u108 Z2264 108),Z5401,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3052,Z6869,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z554 91),Z4088,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1519,Z4728,Z1519,Z1519⟩,⟨Z2401,Z5850,Z2401,Z2401⟩,⟨Z3232,Z7054,Z3232,Z3232⟩⟩,⟨⟨Z768,(R Z4240 u56 56),Z768,Z768⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4849 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2597 52),(R (R Z6194 u10 10) u74 74),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3339,(R (R Z7254 u10 10) u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R Z7745 u104 104),(R u65 Z27 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4496,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u57 Z2070 57),Z5146,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2915 57),Z6706,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3890,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1389 91),Z4628,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),Z5550,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3132 121),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4122,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u86 Z1541 86),(R Z4758 u8 8),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2433,Z5974,Z2433,Z2433⟩,⟨Z3262,(R Z7129 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z793 16),Z4280,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1785,(R Z4867 u8 8),Z1785,Z1785⟩,⟨(R u52 Z2662 52),Z6237,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3388,(R (R Z7281 u10 10) u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R Z7786 u99 99),(R u65 Z65 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4532,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u108 Z2144 108),Z5184,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2943 121),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4010 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1422 91),(R Z4660 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,Z5691,Z2329,Z2329⟩,⟨Z3174,(R Z6992 u99 99),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z674 16),Z4162,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1572 27),(R Z4783 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2473 108),Z6063,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3291,Z7170,Z3291,Z3291⟩⟩,⟨⟨(R Z906 u22 22),Z4310,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u108 Z1859 108),(R (R Z4899 u8 8) u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2732 101),(R Z6369 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3489,(R Z7354 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,Z7835,(R u65 Z117 65)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z4564,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2203 108),Z5342,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2976 121),Z6805,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4044 u8 8),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1483,(R Z4694 u56 56),Z1483,Z1483⟩,⟨Z2368,(R Z5770 u56 56),Z2368,Z2368⟩,⟨Z3196,(R Z7015 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z721 u80 80),Z4206,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u24 Z1621 24),(R Z4820 u8 8),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2566,Z6130,Z2566,Z2566⟩,⟨Z3308,(R (R Z7210 u10 10) u74 74),Z3308,Z3308⟩⟩,⟨⟨Z933,Z4424,Z933,Z933⟩,⟨(R u101 Z1898 101),Z5059,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2790,(R Z6538 u104 104),Z2790,Z2790⟩,⟨Z3564,Z7516,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,Z7691,(R u1 Z11 1)⟩,⟨(R u52 (R u24 Z1002 24) 52),Z4468,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u37 Z1972 37),Z5116,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,(R Z6600 u99 99),Z2850,Z2850⟩⟩,⟨⟨Z181,Z3873,Z181,Z181⟩,⟨(R u27 Z1372 27),Z4602,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2268 108),Z5405,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3090 108),Z6891,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z560,Z4096,Z560,Z560⟩,⟨Z1527,(R Z4739 u8 8),Z1527,Z1527⟩,⟨Z2411,Z5854,Z2411,Z2411⟩,⟨Z3239,Z7065,Z3239,Z3239⟩⟩,⟨⟨(R Z773 u80 80),Z4248,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1733 u38 38),(R Z4853 u8 8),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R (R Z6201 u10 10) u74 74) u104 104),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3353,(R (R (R Z7259 u10 10) u74 74) u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,Z7756,(R u65 Z31 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4504,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2100 121),Z5154,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2930 121),(R Z6723 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z3978 u8 8),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1393 91),(R Z4636 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2296 37),(R Z5583 u56 56),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3142 121),(R (R Z6915 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z645,Z4134,Z645,Z645⟩,⟨Z1545,(R Z4763 u8 8),Z1545,Z1545⟩,⟨Z2438,(R Z5996 u99 99),Z2438,Z2438⟩,⟨Z3267,(R (R Z7137 u99 99) u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4288,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1789,(R Z4876 u8 8),Z1789,Z1789⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z6258 u99 99),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3437,(R (R Z7290 u10 10) u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3752,(R Z7794 u99 99),Z88⟩,⟨(R u21 Z1164 21),(R Z4540 u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2155 108),Z5191,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2947 57),(R (R Z6762 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R Z4022 u8 8),Z334,Z334⟩,⟨(R u91 Z1426 91),Z4668,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2345,Z5733,Z2345,Z2345⟩,⟨Z3180,Z6999,Z3180,Z3180⟩⟩,⟨⟨Z681,(R Z4174 u56 56),Z681,Z681⟩,⟨(R u91 Z1586 91),(R Z4788 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),(R Z6070 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3296,(R (R (R Z7179 u10 10) u74 74) u99 99),Z3296,Z3296⟩⟩,⟨⟨Z911,Z4384,Z911,Z911⟩,⟨(R u37 Z1880 37),(R Z4903 u8 8),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2748 u85 85),Z6382,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3517,Z7360,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4572,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2252 108),Z5366,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2980 121),(R Z6840 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4052,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1498 u85 85),Z4704,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2376,Z5776,Z2376,Z2376⟩,⟨Z3200,Z7034,Z3200,Z3200⟩⟩,⟨⟨(R u16 Z725 16),Z4214,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1645,(R Z4824 u8 8),Z1645,Z1645⟩,⟨Z2584,Z6146,Z2584,Z2584⟩,⟨Z3312,(R (R Z7238 u10 10) u74 74),Z3312,Z3312⟩⟩,⟨⟨(R u27 Z945 27),Z4432,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1903 101),(R Z5069 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u86 Z2795 86),Z6548,(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3572,Z7526,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3649,Z7721,(R (R u1 Z18 1) u5 5)⟩,⟨Z1018,Z4476,Z1018,Z1018⟩,⟨(R u101 Z1999 101),Z5127,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2856,(R Z6612 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z187,Z3879,Z187,Z187⟩,⟨(R u91 Z1380 91),Z4612,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2272 108),(R Z5414 u56 56),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3105,Z6898,Z3105,Z3105⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4104,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u86 Z1531 86),(R Z4748 u8 8),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2418,(R Z5870 u56 56),Z2418,Z2418⟩,⟨Z3246,(R Z7086 u99 99),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z778 16),Z4262,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1750,(R Z4857 u8 8),Z1750,Z1750⟩,⟨(R Z2646 u99 99),(R (R Z6209 u10 10) u74 74),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3373,(R (R (R Z7264 u10 10) u74 74) u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R (R Z7770 u99 99) u104 104),(R u1 Z36 1)⟩,⟨(R u86 Z1141 86),Z4516,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2117,(R Z5174 u56 56),Z2117,Z2117⟩,⟨(R u121 Z2934 121),Z6734,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u86 Z287 86),(R Z3984 u8 8),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u27 Z1397 27),Z4646,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),(R Z5604 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3150 121),(R Z6924 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z660,Z4144,Z660,Z660⟩,⟨(R u27 Z1558 27),(R Z4767 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u16 Z2445 16),Z6029,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3274,(R Z7143 u99 99),Z3274,Z3274⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4296,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1822,(R (R Z4885 u8 8) u56 56),Z1822,Z1822⟩,⟨(R u37 Z2706 37),(R Z6263 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3445,Z7315,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R Z7805 u104 104),(R u1 Z92 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4548,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2170,Z5236,Z2170,Z2170⟩,⟨(R u57 Z2951 57),(R Z6771 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z349,(R Z4032 u8 8),Z349,Z349⟩,⟨(R u91 Z1430 91),(R Z4678 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2353 u38 38),Z5737,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3184,(R Z7004 u99 99),Z3184,Z3184⟩⟩,⟨⟨Z691,Z4182,Z691,Z691⟩,⟨(R u91 Z1596 91),(R (R Z4795 u8 8) u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2541,Z6095,Z2541,Z2541⟩,⟨Z3300,(R (R Z7185 u10 10) u74 74),Z3300,Z3300⟩⟩,⟨⟨(R u86 Z920 86),Z4400,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u101 Z1890 101),Z4988,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6494,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3525,(R Z7367 u99 99),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3837,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4580,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2256 108),Z5377,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6850 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4068,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1503,(R Z4711 u56 56),Z1503,Z1503⟩,⟨Z2380,Z5782,Z2380,Z2380⟩,⟨Z3205,(R (R Z7042 u10 10) u74 74),Z3205,Z3205⟩⟩,⟨⟨(R u16 Z732 16),Z4222,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z4828 u8 8),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2588 u116 116),Z6166,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3316,(R (R Z7243 u10 10) u74 74),Z3316,Z3316⟩⟩,⟨⟨(R u91 Z967 91),Z4442,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1938 101),Z5077,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2800,Z6561,Z2800,Z2800⟩,⟨Z3579,(R Z7533 u99 99),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R Z7739 u99 99),(R u65 Z23 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4486,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5138,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6654,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z191,Z3883,Z191,Z191⟩,⟨(R u91 Z1384 91),Z4620,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,(R Z5528 u56 56),Z2276,Z2276⟩,⟨(R u57 Z3112 57),(R (R Z6903 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z618,Z4114,Z618,Z618⟩,⟨(R u86 Z1537 86),(R Z4754 u8 8),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2429,(R (R Z5962 u10 10) u74 74),Z2429,Z2429⟩,⟨Z3257,Z7118,Z3257,Z3257⟩⟩,⟨⟨(R u16 Z784 16),Z4272,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1761,(R Z4863 u8 8),Z1761,Z1761⟩,⟨(R u52 Z2655 52),(R (R Z6223 u10 10) u74 74),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3380,(R (R (R Z7270 u10 10) u74 74) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,(R (R Z7775 u99 99) u104 104),(R u1 Z42 1)⟩,⟨(R (R u86 (R Z1145 u85 85) 86) u88 88),Z4524,(R (R u86 (R Z1145 u85 85) 86) u88 88),(R (R u86 (R Z1145 u85 85) 86) u88 88)⟩,⟨(R (R Z2139 u10 10) u44 44),Z5178,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z2939 121),(R (R Z6750 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z300,(R Z4000 u8 8),Z300,Z300⟩,⟨(R u27 Z1401 27),Z4654,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),Z5656,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3162,(R Z6951 u104 104),Z3162,Z3162⟩⟩,⟨⟨Z669,Z4152,Z669,Z669⟩,⟨(R u27 Z1565 27),(R Z4773 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u16 Z2455 16),(R (R Z6033 u10 10) u74 74),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3283,(R Z7149 u104 104),Z3283,Z3283⟩⟩,⟨⟨Z883,Z4302,Z883,Z883⟩,⟨(R u52 Z1830 52),(R (R Z4890 u8 8) u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6362,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3470,(R Z7344 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3814,(R Z7810 u104 104),(R u1 Z103 1)⟩,⟨(R Z1200 u85 85),Z4556,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2194 u44 44),(R Z5294 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2956 57),Z6800,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4038 u8 8),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u21 Z1461 21),Z4686,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2359,(R Z5749 u56 56),Z2359,Z2359⟩,⟨Z3192,(R Z7010 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z717,Z4190,Z717,Z717⟩,⟨(R u16 Z1609 16),(R Z4813 u8 8),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u52 Z2554 52),Z6099,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3304,(R (R Z7205 u10 10) u74 74),Z3304,Z3304⟩⟩,⟨⟨Z925,(R Z4408 u56 56),Z925,Z925⟩,⟨(R u101 Z1894 101),(R Z5038 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2781,Z6509,Z2781,Z2781⟩,⟨Z3548,(R Z7375 u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z173,Z3858,Z173,Z173⟩,⟨Z1329,Z4587,Z1329,Z1329⟩,⟨(R u108 Z2260 108),Z5381,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6855 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4080,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1510,(R Z4718 u56 56),Z1510,Z1510⟩,⟨Z2389,Z5829,Z2389,Z2389⟩,⟨Z3209,(R (R Z7047 u10 10) u74 74),Z3209,Z3209⟩⟩,⟨⟨Z761,Z4232,Z761,Z761⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4838 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2592,(R (R Z6189 u10 10) u74 74),Z2592,Z2592⟩,⟨Z3322,(R (R (R Z7248 u10 10) u74 74) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u91 Z977 91),Z4450,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1958,Z5083,Z1958,Z1958⟩,⟨(R Z2829 u56 56),(R Z6578 u99 99),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3596,(R Z7538 u99 99),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R Z7545 u104 104),(R u1 Z7 1)⟩,⟨(R u24 Z995 24),Z4460,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1969 37),Z5107,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2839,(R Z6592 u99 99),Z2839,Z2839⟩⟩,⟨⟨Z178,Z3864,Z178,Z178⟩,⟨(R Z1356 u74 74),Z4596,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2265 108),Z5402,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u52 Z3063 52),Z6873,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R u91 Z555 91),Z4090,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1521 u22 22),Z4730,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2403,Z5851,Z2403,Z2403⟩,⟨Z3233,Z7058,Z3233,Z3233⟩⟩,⟨⟨Z770,Z4242,Z770,Z770⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4850 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2600 52),(R (R Z6195 u10 10) u74 74),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3341,(R (R Z7255 u10 10) u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R Z7746 u104 104),(R u65 Z28 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4498 u56 56),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u57 Z2074 57),Z5147,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2917 57),Z6710,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3891,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1390 91),Z4630,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2290 37),(R Z5555 u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3136 121),(R (R Z6911 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4124,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1542,(R Z4759 u8 8),Z1542,Z1542⟩,⟨Z2434,Z5986,Z2434,Z2434⟩,⟨Z3263,Z7134,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z796 16),Z4282,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1786,(R Z4869 u8 8),Z1786,Z1786⟩,⟨(R u52 Z2663 52),Z6238,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3390,(R (R Z7282 u10 10) u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3747,(R Z7788 u99 99),(R u65 Z67 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4534,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u108 Z2145 108),(R Z5187 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2944 121),(R (R Z6758 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4012 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1423 91),Z4662,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2335,(R Z5713 u56 56),Z2335,Z2335⟩,⟨Z3175,(R Z6993 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u16 Z675 16),Z4164,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1580 91),(R Z4785 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6065 u99 99),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3292,(R (R Z7174 u10 10) u74 74),Z3292,Z3292⟩⟩,⟨⟨(R Z908 u22 22),Z4312,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R Z4900 u8 8) u56 56),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u101 Z2734 101),(R Z6371 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3491,Z7356,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,Z7836,(R u65 Z125 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z4566,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2222 u99 99),Z5352,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2977 121),Z6829,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z406,(R Z4046 u8 8),Z406,Z406⟩,⟨(R Z1494 u85 85),(R Z4696 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2369,Z5773,Z2369,Z2369⟩,⟨Z3197,Z7022,Z3197,Z3197⟩⟩,⟨⟨(R Z722 u74 74),Z4208,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z4821 u8 8),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2573,(R Z6134 u99 99),Z2573,Z2573⟩,⟨Z3309,(R (R Z7212 u10 10) u74 74),Z3309,Z3309⟩⟩,⟨⟨Z936,Z4426,Z936,Z936⟩,⟨(R u101 Z1899 101),Z5062,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2791,(R Z6540 u104 104),Z2791,Z2791⟩,⟨Z3566,(R Z7522 u99 99),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,Z7695,(R u1 Z15 1)⟩,⟨(R u52 Z1005 52),Z4470,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1973 37),Z5117,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2853,(R Z6608 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z184,Z3874,Z184,Z184⟩,⟨(R u27 Z1377 27),Z4604,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2269 108),(R Z5408 u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3094 108),(R Z6892 u99 99),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z565,Z4098,Z565,Z565⟩,⟨(R u86 Z1528 86),(R Z4740 u8 8),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2412,(R Z5857 u56 56),Z2412,Z2412⟩,⟨Z3240,Z7066,Z3240,Z3240⟩⟩,⟨⟨(R Z774 u80 80),Z4250,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1734 u38 38),(R Z4854 u8 8),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2642 u116 116),(R (R (R Z6202 u10 10) u74 74) u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3357,(R (R (R Z7260 u10 10) u74 74) u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z7757,(R u65 Z32 65)⟩,⟨(R u86 Z1138 86),Z4508,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u121 Z2106 121),Z5155,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),Z6729,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z3979 u8 8),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1394,Z4640,Z1394,Z1394⟩,⟨Z2299,Z5588,Z2299,Z2299⟩,⟨(R u121 Z3143 121),(R (R Z6916 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z647,Z4138,Z647,Z647⟩,⟨(R u86 Z1546 86),(R (R Z4764 u8 8) u56 56),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u16 Z2439 16),(R Z5998 u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3268,(R Z7139 u99 99),Z3268,Z3268⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4290,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1818,(R (R Z4879 u8 8) u56 56),Z1818,Z1818⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z6260 u99 99),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3439,Z7309,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R Z7795 u99 99),(R u1 Z89 1)⟩,⟨Z1193,Z4542,Z1193,Z1193⟩,⟨(R u108 Z2157 108),Z5192,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2948 57),Z6765,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z343,(R Z4024 u8 8),Z343,Z343⟩,⟨(R u91 Z1427 91),Z4670,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2348,(R Z5734 u56 56),Z2348,Z2348⟩,⟨Z3181,Z7000,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z685 16),(R Z4176 u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1590 91),(R Z4789 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2523 121),(R Z6072 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3297,(R (R (R Z7180 u10 10) u74 74) u104 104),Z3297,Z3297⟩⟩,⟨⟨Z913,Z4390,Z913,Z913⟩,⟨(R u37 Z1885 37),Z4910,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2753,Z6384,Z2753,Z2753⟩,⟨Z3519,(R (R Z7362 u99 99) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z161,Z3825,Z161,Z161⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4574 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2253 108),Z5367,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2981 121),Z6845,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4056,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1499 u85 85),Z4706,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2377,Z5778,Z2377,Z2377⟩,⟨Z3201,Z7036,Z3201,Z3201⟩⟩,⟨⟨(R u16 Z726 16),Z4216,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z4825 u8 8),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2585,Z6150,Z2585,Z2585⟩,⟨Z3313,(R (R (R Z7239 u10 10) u74 74) u99 99),Z3313,Z3313⟩⟩,⟨⟨(R u27 Z947 27),Z4436,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1904 101),Z5070,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u86 Z2797 86),Z6550,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3574,Z7528,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R (R Z7733 u99 99) u104 104),(R u65 Z19 65)⟩,⟨Z1029,Z4480,Z1029,Z1029⟩,⟨(R u101 Z2000 101),Z5128,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2857,(R Z6620 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z188,Z3880,Z188,Z188⟩,⟨(R u91 Z1381 91),Z4614,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2273 108),Z5510,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3106 57),Z6899,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4106 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u86 Z1534 86),(R Z4749 u8 8),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2424,(R Z5871 u56 56),Z2424,Z2424⟩,⟨Z3247,(R Z7087 u104 104),Z3247,Z3247⟩⟩,⟨⟨(R u16 Z780 16),Z4264,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1752,(R Z4858 u8 8),Z1752,Z1752⟩,⟨(R u52 Z2649 52),(R (R Z6211 u10 10) u74 74),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3375,(R (R (R Z7266 u10 10) u74 74) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R (R Z7771 u99 99) u104 104),(R u1 Z38 1)⟩,⟨(R (R u86 (R Z1142 u85 85) 86) u88 88),Z4518,(R (R u86 (R Z1142 u85 85) 86) u88 88),(R (R u86 (R Z1142 u85 85) 86) u88 88)⟩,⟨Z2122,Z5175,Z2122,Z2122⟩,⟨(R u121 Z2935 121),(R Z6739 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u86 Z289 86),(R Z3986 u8 8),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u27 Z1398 27),Z4648,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),Z5615,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3155,Z6926,Z3155,Z3155⟩⟩,⟨⟨Z665,Z4146,Z665,Z665⟩,⟨(R u27 Z1559 27),(R Z4768 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2449,Z6030,Z2449,Z2449⟩,⟨Z3276,(R Z7144 u99 99),Z3276,Z3276⟩⟩,⟨⟨(R u65 Z859 65),(R Z4298 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u52 Z1824 52),(R Z4886 u8 8),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u37 Z2708 37),(R Z6264 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3446,Z7317,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R Z7806 u104 104),(R u1 Z99 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4550,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2181,Z5247,Z2181,Z2181⟩,⟨(R u57 Z2952 57),Z6796,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z350,(R (R Z4034 u8 8) u56 56),Z350,Z350⟩,⟨Z1446,(R Z4679 u56 56),Z1446,Z1446⟩,⟨(R Z2354 u38 38),(R Z5739 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3186,(R Z7006 u99 99),Z3186,Z3186⟩⟩,⟨⟨Z705,Z4184,Z705,Z705⟩,⟨(R u91 Z1597 91),(R Z4796 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2544 52),Z6096,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3301,(R (R Z7186 u10 10) u74 74),Z3301,Z3301⟩⟩,⟨⟨(R u86 Z921 86),Z4402,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u101 Z1891 101),Z5005,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6496,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3545,(R Z7371 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3840,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4582,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2257 108),(R Z5378 u56 56),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6851 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4070,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1504,(R Z4712 u56 56),Z1504,Z1504⟩,⟨Z2381,(R Z5783 u56 56),Z2381,Z2381⟩,⟨Z3206,(R (R Z7043 u10 10) u74 74),Z3206,Z3206⟩⟩,⟨⟨(R u16 Z733 16),Z4224,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z4834 u8 8) u56 56),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2589 u116 116),(R (R Z6177 u10 10) u74 74),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3317,(R (R Z7245 u10 10) u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z970 91),Z4444,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1939 101),Z5078,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,Z6562,Z2806,Z2806⟩,⟨Z3589,(R Z7534 u99 99),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R Z7740 u99 99),(R u65 Z24 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4488,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5141,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6666,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z192,Z3885,Z192,Z192⟩,⟨(R u91 Z1385 91),Z4622,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2278 37),Z5529,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3117 57),(R (R Z6906 u10 10) u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z621,Z4116,Z621,Z621⟩,⟨Z1538,(R Z4755 u8 8),Z1538,Z1538⟩,⟨Z2430,(R (R Z5963 u10 10) u74 74),Z2430,Z2430⟩,⟨Z3258,(R Z7119 u99 99),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z787 16),Z4274,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1762,(R (R Z4864 u8 8) u56 56),Z1762,Z1762⟩,⟨(R u52 Z2656 52),(R (R Z6224 u10 10) u74 74),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3382,(R (R (R Z7271 u10 10) u74 74) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R Z7782 u99 99),(R u1 Z45 1)⟩,⟨(R (R u86 Z1147 86) u88 88),Z4526,(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z5179 u56 56),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2940 121),(R (R Z6753 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4004 u8 8),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1403 27),Z4656,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),(R Z5659 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3166,Z6982,Z3166,Z3166⟩⟩,⟨⟨Z670,Z4154,Z670,Z670⟩,⟨(R u27 Z1566 27),(R Z4776 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2462 108),(R (R Z6034 u10 10) u74 74),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R Z3288 u56 56),(R Z7150 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z898,Z4304,Z898,Z898⟩,⟨Z1831,(R Z4892 u8 8),Z1831,Z1831⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6365 u99 99),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3472,Z7347,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R Z7811 u104 104),(R u1 Z104 1)⟩,⟨(R u24 Z1206 24),Z4558,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2195 u44 44),(R Z5299 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2973 121),Z6801,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4039 u8 8),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u21 Z1467 21),Z4688,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2361,Z5760,Z2361,Z2361⟩,⟨Z3193,(R Z7011 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4192,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z4814 u8 8),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u52 Z2555 52),Z6106,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3305,(R (R (R Z7206 u10 10) u74 74) u99 99),Z3305,Z3305⟩⟩,⟨⟨(R u86 Z926 86),Z4412,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u101 Z1895 101),(R Z5047 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u86 Z2783 86),(R Z6533 u99 99),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3550,(R Z7376 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z174,Z3859,Z174,Z174⟩,⟨(R Z1330 u10 10),Z4588,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2261 108),(R Z5386 u56 56),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6857 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4082,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1512,(R Z4720 u56 56),Z1512,Z1512⟩,⟨Z2392,(R Z5847 u56 56),Z2392,Z2392⟩,⟨Z3210,(R (R Z7048 u10 10) u74 74),Z3210,Z3210⟩⟩,⟨⟨Z764,Z4234,Z764,Z764⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4839 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2593 u116 116),(R (R Z6190 u10 10) u74 74),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3326,(R (R (R Z7249 u10 10) u74 74) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u91 Z980 91),Z4452,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1959 37),(R Z5084 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2830 u56 56),(R Z6580 u99 99),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3599,(R Z7540 u104 104),Z3599,Z3599⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33011 ok33011)
