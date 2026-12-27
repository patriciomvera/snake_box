import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s23836 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 900827140743299136) (lf 1204359) (lf 1204359)) (node (lf 33538661720085) (lf 936847139521822752) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867253129368) (lf 7305793462074738245692) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70927023808625)) (node (node (lf 10403111059) (lf 1008893187614048286) (lf 10403111059) (lf 10403111059)) (node (lf 33539064504349) (lf 6936669400828223897608) (lf 33539064504349) (lf 33539064504349)) (lf 13134604253569890156580) (lf 3506487)) (node (node (lf 33537051025429) (lf 9371846801737359360040) (lf 33537051025429) (lf 33537051025429)) (node (lf 6778593349) (lf 693631317019148300) (lf 6778593349) (lf 6778593349)) (lf 1639378441600868452) (lf 3375485)) (node (node (lf 810742502202319010) (lf 882803942382665736) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1513271052884099144) (lf 8707800032884510294036) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16712114389) (lf 963877533244899358))) (node (node (node (lf 565285) (lf 1117002671837872200) (lf 565285) (lf 565285)) (node (lf 93696104730989123072213014) (lf 1112496872717058108) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16980386005) (lf 891820486949388356) (lf 16980386005) (lf 16980386005)) (lf 116061638510497148659695680)) (node (node (lf 2080579607) (lf 1080969473349779520) (lf 2080579607) (lf 2080579607)) (node (lf 139101174472885) (lf 7231862342004387381256) (lf 139101174472885) (lf 139101174472885)) (lf 134705543946405) (lf 3162443)) (node (node (lf 10805829783) (lf 1080973873275338824) (lf 10805829783) (lf 10805829783)) (node (lf 1035945575395639430) (lf 891789696731316236) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17114734827) (lf 107214464483380)) (node (node (lf 1384489) (lf 693631316415168524) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 7674737332057157451802) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023639) (lf 1026927928699289640))) (node (node (node (lf 900803498022609030) (lf 1144031966183538774) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3825639465) (lf 135802840416324) (lf 3825639465) (lf 3825639465)) (lf 140202833862815) (lf 3277083)) (node (node (lf 10330428900450345598984) (lf 7822284261949826400280) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8523341871) (lf 8191201120230085984264) (lf 8523341871) (lf 8523341871)) (lf 16175128777) (lf 3539287)) (node (node (lf 53330676293657) (lf 9371846805035894243374) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490495625) (lf 891789700623810572) (lf 13490495625) (lf 13490495625)) (lf 1974509) (lf 878300893584719896)) (node (node (lf 19999309870) (lf 1112497969007476748) (lf 19999309870) (lf 19999309870)) (node (lf 16443416725) (lf 7674728328156437577760) (lf 16443416725) (lf 16443416725)) (lf 17114816747) (lf 136352529481848))) (node (node (node (lf 11678236816) (lf 1117024662070427760) (lf 11678236816) (lf 11678236816)) (node (lf 12416524441) (lf 7231754255613330292744) (lf 12416524441) (lf 12416524441)) (lf 15101321377) (lf 3195179)) (node (node (lf 1269787) (lf 1080969471201902620) (lf 1269787) (lf 1269787)) (node (lf 70922862567457) (lf 1062924287440945160) (lf 70922862567457) (lf 70922862567457)) (lf 1117024664420122792) (lf 3309933)) (node (node (lf 1008894837821472912) (lf 135798813253640) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1712333) (lf 882786895388868628) (lf 1712333) (lf 1712333)) (lf 2056403) (lf 107215269134364)) (node (node (lf 1564847) (lf 936847138716516372) (lf 1564847) (lf 1564847)) (node (lf 15101255833) (lf 7674728330355460833316) (lf 15101255833) (lf 15101255833)) (lf 16980549821) (lf 1008913530995081268)))) (node (node (node (node (lf 1597587) (lf 1026927930309902400) (lf 1597587) (lf 1597587)) (node (lf 103916265447589) (lf 936847139790258212) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586587) (lf 7674737350748855124028) (lf 6107586587) (lf 6107586587)) (lf 70927023743041)) (node (node (lf 29139004497941) (lf 963862688898400296) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723839311901) (lf 8707556831907562078216) (lf 68723839311901) (lf 68723839311901)) (lf 15369789605) (lf 3440955)) (node (node (lf 33537319477261) (lf 864793394579767354) (lf 33537319477261) (lf 33537319477261)) (node (lf 1026932878649893058) (lf 7305631306099873546252) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 132507057823917) (lf 3539325)) (node (node (lf 1026919682631073957) (lf 1112497968739041288) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 123709085524113) (lf 7305631313796454940698) (lf 123709085524113) (lf 123709085524113)) (lf 16980549813) (lf 1116999920575774750))) (node (node (node (lf 13355786375) (lf 1008922877850550356) (lf 13355786375) (lf 13355786375)) (node (lf 1515671) (lf 103366106546236) (lf 1515671) (lf 1515671)) (node (lf 138553499271380) (lf 8707863109667572662340) (lf 138553499271380) (lf 138553499271380)) (lf 3547567)) (node (node (lf 10268893319) (lf 1144024266179592264) (lf 10268893319) (lf 10268893319)) (node (lf 1135012671898730676) (lf 8707601867903835865096) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 13208400238163494748198) (lf 3211601)) (node (node (lf 12819095707) (lf 1117009267364134996) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 7305757406889440149516) (lf 44535120453641) (lf 44535120453641)) (lf 17114685671) (lf 116561319952468)) (node (node (lf 10920724715757726105608) (lf 738667308125552652) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1745107) (lf 8191291202118238208026) (lf 1745107) (lf 1745107)) (lf 1693423836756623416) (lf 1135014319756378152))) (node (node (node (lf 1155085) (lf 1117015865977405536) (lf 1155085) (lf 1155085)) (node (lf 4362543129) (lf 1062958375723958342) (lf 4362543129) (lf 4362543129)) (lf 1144037465621479638) (lf 3359007)) (node (node (lf 10805780631) (lf 98967589650460) (lf 10805780631) (lf 10805780631)) (node (lf 12953575583) (lf 7674728314962298044424) (lf 12953575583) (lf 12953575583)) (lf 15503794345) (lf 3375461)) (node (node (lf 10625756967207516225560) (lf 8855301948771138011194) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1646729) (lf 8707863078881247084556) (lf 1646729) (lf 1646729)) (lf 974965) (lf 1008913529116033048)) (node (node (lf 130304812884133) (lf 1112511163147206668) (lf 130304812884133) (lf 130304812884133)) (node (lf 12618104422856248573974) (lf 8191246169420499304480) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9372081034554964132026) (lf 900827139535339566))) (node (node (node (lf 14026940557) (lf 1144050657881211000) (lf 14026940557) (lf 14026940557)) (node (lf 4094124059) (lf 8707493781512778776584) (lf 4094124059) (lf 4094124059)) (lf 1843361) (lf 3309873)) (node (node (lf 1270064574955225115) (lf 774711505487986718) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 869299194305118368) (lf 6936642381429482881036) (lf 869299194305118368) (lf 869299194305118368)) (lf 1925227) (lf 3391859)) (node (node (lf 11208532131) (lf 630578722608611336) (lf 11208532131) (lf 11208532131)) (node (lf 15906480325) (lf 7231970434992514236436) (lf 15906480325) (lf 15906480325)) (lf 8389599349) (lf 123158389325852)) (node (node (lf 62126769446953) (lf 882803943590625306) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101239449) (lf 7674737337554715590692) (lf 15101239449) (lf 15101239449)) (lf 70927023595583) (lf 1116999922052169780)))) (node (node (node (node (lf 172041) (lf 1135014321366990912) (lf 172041) (lf 172041)) (node (lf 134702859460757) (lf 103366105989168) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056411) (lf 8191291220809935880252) (lf 2056411) (lf 2056411)) (lf 70926889590849)) (node (node (lf 99516071190675) (lf 105564660170816) (lf 99516071190675) (lf 99516071190675)) (node (lf 11658900736126696718364) (lf 6936696422425988169736) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 16443613413) (lf 3277117)) (node (node (lf 1302559) (lf 1144016571477246010) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 720652914783420428) (lf 56630687899719) (lf 56630687899719)) (lf 139104127393965) (lf 3211649)) (node (node (lf 6912598055) (lf 1062924286098300936) (lf 6912598055) (lf 6912598055)) (node (lf 1008921229187940496) (lf 999883785980215322) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2023543) (lf 878297596123529256))) (node (node (node (lf 1122313) (lf 1117009268907638868) (lf 1122313) (lf 1122313)) (node (lf 1466519) (lf 936856486645727300) (lf 1466519) (lf 1466519)) (node (lf 1826911) (lf 8707800060372300988486) (lf 1826911) (lf 1826911)) (lf 3260685)) (node (node (lf 14429642887) (lf 1144031962760986710) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 891787497708060680) (lf 1564735) (lf 1564735)) (lf 1892551) (lf 3342673)) (node (node (lf 8191210140627843104918) (lf 1080987067414872160) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512069) (lf 7305793435686459179020) (lf 13490512069) (lf 13490512069)) (lf 131957100691630) (lf 126456924602470)) (node (node (lf 11342766217) (lf 98415686320140) (lf 11342766217) (lf 11342766217)) (node (lf 14295916693) (lf 7305649331493499338784) (lf 14295916693) (lf 14295916693)) (lf 8523849851) (lf 107214867365946))) (node (node (node (lf 13691388045) (lf 1080989267981631588) (lf 13691388045) (lf 13691388045)) (node (lf 8120639513) (lf 1112511167710609488) (lf 8120639513) (lf 8120639513)) (lf 1144036915530088606) (lf 3211553)) (node (node (lf 101715094446217) (lf 138550008840220) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325179) (lf 7674737322161552801800) (lf 17114325179) (lf 17114325179)) (lf 16711983305) (lf 3539301)) (node (node (lf 123705863954585) (lf 9371900862525073948744) (lf 123705863954585) (lf 123705863954585)) (node (lf 181426532859982) (lf 7674539170375017906196) (lf 181426532859982) (lf 181426532859982)) (lf 811091) (lf 1135014318682636312)) (node (node (lf 129754989961380) (lf 135799082319884) (lf 129754989961380) (lf 129754989961380)) (node (lf 14430036119) (lf 8707800039481580060704) (lf 14430036119) (lf 14430036119)) (lf 70926889492541) (lf 1080971124630487086))) (node (node (node (lf 88520417976457) (lf 98965710602268) (lf 88520417976457) (lf 88520417976457)) (node (lf 855787295844221082) (lf 6936642379230459625480) (lf 855787295844221082) (lf 855787295844221082)) (lf 8634112179769926238370) (lf 3424565)) (node (node (lf 119857371898002) (lf 1135001674701570078) (lf 119857371898002) (lf 119857371898002)) (node (lf 106115624272032) (lf 8707529812508821061644) (lf 106115624272032) (lf 106115624272032)) (lf 1941739) (lf 3408249)) (node (node (lf 55528894308389) (lf 1112477078017802248) (lf 55528894308389) (lf 55528894308389)) (node (lf 15906480269) (lf 7305793440084505690132) (lf 15906480269) (lf 15906480269)) (lf 8389566565) (lf 136352529055772)) (node (node (lf 1466419) (lf 1112511164086730778) (lf 1466419) (lf 1466419)) (node (lf 16711950537) (lf 882808885621522480) (lf 16711950537) (lf 16711950537)) (lf 17114816735) (lf 900827140340645946)))) (node (node (node (node (lf 303117) (lf 1008916280780783688) (lf 303117) (lf 303117)) (node (lf 9002857885867424759956) (lf 135802974158896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846119067) (lf 1062952874743267388) (lf 16846119067) (lf 16846119067)) (lf 70926621089889)) (node (node (lf 954862087250813074) (lf 1008908580776837178) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103916399665325) (lf 8191075019440519381000) (lf 103916399665325) (lf 103916399665325)) (lf 16443547813) (lf 3195205)) (node (node (lf 10551960982613844549654) (lf 1135012670757371968) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1468229558850879559) (lf 7674584201973245181964) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 9298240007368015970476) (lf 107212988088350)) (node (node (lf 15503532199) (lf 666609714087493644) (lf 15503532199) (lf 15503532199)) (node (lf 5839167571) (lf 7305793443383040573466) (lf 5839167571) (lf 5839167571)) (lf 974935) (lf 900827139132686376))) (node (node (node (lf 92919001391241) (lf 1026938375871692886) (lf 92919001391241) (lf 92919001391241)) (node (lf 2023591) (lf 1062957276212330564) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 1062958372301406278) (lf 69825364418591) (lf 69825364418591)) (lf 3490073)) (node (node (lf 18143619751945) (lf 1144037460319125600) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228341807) (lf 74775381016584) (lf 4228341807) (lf 4228341807)) (lf 16711999717) (lf 3408215)) (node (node (lf 53328528793629) (lf 1144046258291196016) (lf 53328528793629) (lf 53328528793629)) (node (lf 13490512009) (lf 882782501369053196) (lf 13490512009) (lf 13490512009)) (lf 70926084186193) (lf 139651064135806)) (node (node (lf 12416524425) (lf 882782497342382092) (lf 12416524425) (lf 12416524425)) (node (lf 16443416773) (lf 7231970441589584003104) (lf 16443416773) (lf 16443416773)) (lf 17114833147) (lf 123158389948512))) (node (node (node (lf 11745353873) (lf 1080990367493259366) (lf 11745353873) (lf 11745353873)) (node (lf 16711622837) (lf 5682227753418909384712) (lf 16711622837) (lf 16711622837)) (lf 70925010329633) (lf 3408169)) (node (node (lf 10805780617) (lf 900825483422728220) (lf 10805780617) (lf 10805780617)) (node (lf 1581121) (lf 8191291192222633558024) (lf 1581121) (lf 1581121)) (lf 16712081577) (lf 3539303)) (node (node (lf 106113677861009) (lf 9371972920119112007752) (lf 106113677861009) (lf 106113677861009)) (node (lf 1794243) (lf 6936714443421567451156) (lf 1794243) (lf 1794243)) (lf 2007219) (lf 13087637532)) (node (node (lf 1433647) (lf 135799618535444) (lf 1433647) (lf 1433647)) (node (lf 16711868629) (lf 891802890870849572) (lf 16711868629) (lf 16711868629)) (lf 139105067180221) (lf 878304193998700596))) (node (node (node (lf 936836693155217544) (lf 136349106503708) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1126004372998078618) (lf 8707529810309797806088) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 59930162274341) (lf 3359031)) (node (node (lf 18143888236565) (lf 837764099965665320) (lf 18143888236565) (lf 18143888236565)) (node (lf 1728707) (lf 7231817308207136849932) (lf 1728707) (lf 1728707)) (lf 2056427) (lf 3506553)) (node (node (lf 99517413531813) (lf 135798813229064) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712209) (lf 7674737328758622568468) (lf 1712209) (lf 1712209)) (lf 7852564533) (lf 878300893987373086)) (node (node (lf 1532083) (lf 882793495881351200) (lf 1532083) (lf 1532083)) (node (lf 1117015867253227720) (lf 999906875724562480) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023841401) (lf 1080971125435793466))))) (node (node (node (node (node (lf 1335431) (lf 954870336271843392) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337380) (lf 882803944261713956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867118911640) (lf 7674728343549600366652) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023808609)) (node (node (lf 14161240211) (lf 1116979578671136798) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 7231817306008113594376) (lf 68723570860085) (lf 68723570860085)) (lf 13134604257418382180388) (lf 3522871)) (node (node (lf 33537051025421) (lf 837768498280611892) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459221260487163973) (lf 6051252709085342334988) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 139104396091627) (lf 3391869)) (node (node (lf 1026915284316102818) (lf 1112496869227397128) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1513271053890756686) (lf 936830094944108564) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16712114357) (lf 1008913529518686238))) (node (node (node (lf 1122439) (lf 1135017070347386952) (lf 1122439) (lf 1122439)) (node (lf 1515699) (lf 891816092325429308) (lf 1515699) (lf 1515699)) (node (lf 16980385997) (lf 8191291225207982391364) (lf 16980385997) (lf 16980385997)) (lf 116061638510497148122693696)) (node (node (lf 5838675991) (lf 1135012668878323776) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472877) (lf 7305649318299359805448) (lf 139101174472877) (lf 139101174472877)) (lf 9003074083391570215076) (lf 3195211)) (node (node (lf 12819112095) (lf 1117002670294368328) (lf 12819112095) (lf 12819112095)) (node (lf 1646665) (lf 999876089398820876) (lf 1646665) (lf 1646665)) (lf 17114734823) (lf 107214867136570)) (node (node (lf 26940786663433) (lf 1112473779751305228) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 8191246166121964421146) (lf 1744981) (lf 1744981)) (lf 2039929) (lf 1035935127954047016))) (node (node (node (lf 900812294115631238) (lf 1026943873429831776) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3825639449) (lf 936857586157355078) (lf 3825639449) (lf 3825639449)) (lf 140202699612375) (lf 3293467)) (node (node (lf 84122774184073) (lf 9371846792941266337816) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341855) (lf 8707709954294892953608) (lf 8523341855) (lf 8523341855)) (lf 16175128745) (lf 3162463)) (node (node (lf 10625612834976808796184) (lf 7822284277342989189172) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1712329) (lf 8191291194421656813580) (lf 1712329) (lf 1712329)) (lf 16175177937) (lf 878307490654584856)) (node (node (lf 163834346553390) (lf 936847138179645452) (lf 163834346553390) (lf 163834346553390)) (node (lf 1761367) (lf 8707745996286051516448) (lf 1761367) (lf 1761367)) (lf 17114816731) (lf 138551552737404))) (node (node (node (lf 11678236806) (lf 1135039060579942512) (lf 11678236806) (lf 11678236806)) (node (lf 16711622825) (lf 7305541231908302716936) (lf 16711622825) (lf 16711622825)) (lf 15101321425) (lf 3309867)) (node (node (lf 32437673631771) (lf 1116998268757737500) (lf 32437673631771) (lf 32437673631771)) (node (lf 70922862469153) (lf 5903624713299868942348) (lf 70922862469153) (lf 70922862469153)) (lf 1117019166727536808) (lf 3342701)) (node (node (lf 1008911880453079192) (lf 98415686901772) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15906513101) (lf 999880487445331988) (lf 15906513101) (lf 15906513101)) (lf 1859763) (lf 109964249595932)) (node (node (lf 35737416622121) (lf 806232304564568090) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868569) (lf 8191237164420267802660) (lf 16711868569) (lf 16711868569)) (lf 16980484285) (lf 1026927929504596020)))) (node (node (node (node (lf 1597603) (lf 1035935129564659776) (lf 1597603) (lf 1597603)) (node (lf 101716973625493) (lf 1112503468176310308) (lf 101716973625493) (lf 101716973625493)) (node (lf 8255135771) (lf 8191246184813662093372) (lf 8255135771) (lf 8255135771)) (lf 70927023611969)) (node (node (lf 46731190542357) (lf 1008898685172187176) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570810909) (lf 693629117995892744) (lf 68723570810909) (lf 68723570810909)) (lf 130307497681093) (lf 3506491)) (node (node (lf 33537050976269) (lf 954865387127341114) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026937276964839618) (lf 7674566187574735667212) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 139104396091565) (lf 3359103)) (node (node (lf 1368103) (lf 936847137911209992) (lf 1368103) (lf 1368103)) (node (lf 132505178546321) (lf 7674566195271317061658) (lf 132505178546321) (lf 132505178546321)) (lf 16443547861) (lf 1135014319085289502))) (node (node (node (lf 1237127) (lf 1026937276360065108) (lf 1237127) (lf 1237127)) (node (lf 2023609) (lf 135802303545404) (lf 2023609) (lf 2023609)) (node (lf 138553499271372) (lf 999906878006476868) (lf 138553499271372) (lf 138553499271372)) (lf 3383707)) (node (node (lf 10671546515) (lf 1008923973939626070) (lf 10671546515) (lf 10671546515)) (node (lf 1135012671898730668) (lf 738665114269679624) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 1612353544697462822) (lf 3244369)) (node (node (lf 14966579355) (lf 1135023665873649748) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 7674692288364302270476) (lf 44535120437257) (lf 44535120437257)) (lf 17114685615) (lf 117660831580246)) (node (node (lf 10920724719606218145800) (lf 806234502648332300) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14295916741) (lf 8707800036183045177370) (lf 14295916741) (lf 14295916741)) (lf 2040053) (lf 1144021519011135528))) (node (node (node (lf 17985404941) (lf 1135030264486920288) (lf 17985404941) (lf 17985404941)) (node (lf 8120705081) (lf 108863664685126) (lf 8120705081) (lf 8120705081)) (lf 1008928926708973726) (lf 3408159)) (node (node (lf 10268893321) (lf 102266124582940) (lf 10268893321) (lf 10268893321)) (node (lf 17114341567) (lf 8191237149027105013768) (lf 17114341567) (lf 17114341567)) (lf 16712081637) (lf 3391845)) (node (node (lf 10625756967207516209176) (lf 9371846811632964010042) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 745551) (lf 999876091680899084) (lf 745551) (lf 745551)) (lf 1007733) (lf 1026927927625547800)) (node (node (lf 130303739076749) (lf 1062947927746248716) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038163) (lf 8707755003485306273824) (lf 14967038163) (lf 14967038163)) (lf 2072701) (lf 954870335063883822))) (node (node (node (lf 10805715081) (lf 1144052856904466556) (lf 10805715081) (lf 10805715081)) (node (lf 8254890043) (lf 630578723212591112) (lf 8254890043) (lf 8254890043)) (lf 15101206689) (lf 3326257)) (node (node (lf 10404369013426501156891) (lf 900814494077878302) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115624304824) (lf 7231790286609372577804) (lf 106115624304824) (lf 106115624304824)) (lf 893035) (lf 3539315)) (node (node (lf 15235063971) (lf 806225706286743560) (lf 15235063971) (lf 15235063971)) (node (lf 13758931085) (lf 7305757411287486660628) (lf 13758931085) (lf 13758931085)) (lf 8121131109) (lf 125357412614172)) (node (node (lf 1369155862660497448) (lf 1112496870435356698) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16711852233) (lf 8707755005684329529380) (lf 16711852233) (lf 16711852233)) (lf 14093889002893577470014) (lf 1135014320561684532)))) (node (node (node (node (lf 303113) (lf 1144021520621748288) (lf 303113) (lf 303113)) (node (lf 134702322458773) (lf 135802302988336) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794203) (lf 8707800054874742849596) (lf 1794203) (lf 1794203)) (lf 70926889525345)) (node (node (lf 117110136316053) (lf 131952939237488) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115557187765) (lf 7231844327605877866504) (lf 106115557187765) (lf 106115557187765)) (lf 15906676933) (lf 3309885)) (node (node (lf 52229017165851) (lf 1008911881190768704) (lf 52229017165851) (lf 52229017165851)) (node (lf 56630687948871) (lf 738667307924226060) (lf 56630687948871) (lf 56630687948871)) (lf 9298240007368016167116) (lf 3309953)) (node (node (lf 11342766243) (lf 1062947927477813256) (lf 11342766243) (lf 11342766243)) (node (lf 1080978823225868432) (lf 7231970438291049119770) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 991351) (lf 878300894658461736))) (node (node (node (lf 40134926082057) (lf 1135023667417153620) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564839) (lf 1112503470323793988) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 936857582734803014) (lf 69825498701911) (lf 69825498701911)) (lf 3293453)) (node (node (lf 7895918115861830975622) (lf 1035951069262037088) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592315) (lf 936823494652854280) (lf 4362592315) (lf 4362592315)) (lf 1892519) (lf 3391829)) (node (node (lf 1318945) (lf 1117015864433901664) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 7674728317161321299980) (lf 110514274869385) (lf 110514274869385)) (lf 139654084772014) (lf 131954482741360)) (node (node (lf 101716168319113) (lf 135799081664524) (lf 101716168319113) (lf 101716168319113)) (node (lf 1745093) (lf 738678308409212960) (lf 1745093) (lf 1745093)) (lf 8389615707) (lf 107215270019136))) (node (node (node (lf 112161729937549) (lf 1117018065000661092) (lf 112161729937549) (lf 112161729937549)) (node (lf 12953526453) (lf 1062963873282097232) (lf 12953526453) (lf 12953526453)) (lf 1843297) (lf 3277089)) (node (node (lf 10268876937) (lf 139649520484380) (lf 10268876937) (lf 10268876937)) (node (lf 12819226783) (lf 8191246156226359771144) (lf 12819226783) (lf 12819226783)) (lf 16711983273) (lf 3359079)) (node (node (lf 106113677910161) (lf 9371909869724328706120) (lf 106113677910161) (lf 106113677910161)) (node (lf 1679555) (lf 7231844334202947633172) (lf 1679555) (lf 1679555)) (lf 111830139851395718072385586) (lf 1144021517937393688)) (node (node (lf 129753983254668) (lf 806229005626982420) (lf 129753983254668) (lf 129753983254668)) (node (lf 9076798001593970114710) (lf 936836692013875232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020102025499227619388) (lf 1116999921649516590))) (node (node (node (lf 114908697043081) (lf 102264245534748) (lf 114908697043081) (lf 114908697043081)) (node (lf 1126004373065261234) (lf 7231790284410349322248) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1876069) (lf 3473717)) (node (node (lf 119859250970779) (lf 1144008873956327454) (lf 119859250970779) (lf 119859250970779)) (node (lf 106115490054304) (lf 666609719254876172) (lf 106115490054304) (lf 106115490054304)) (lf 15906726115) (lf 3424633)) (node (node (lf 95119098552483) (lf 806234502379896840) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436465223) (lf 7674728321559367811092) (lf 5436465223) (lf 5436465223)) (lf 8389566549) (lf 138551552344092)) (node (node (lf 434227) (lf 1112518860668239898) (lf 434227) (lf 434227)) (node (lf 15101141145) (lf 103362683437104) (lf 15101141145) (lf 15101141145)) (lf 17114816703) (lf 954870335869190202)))) (node (node (node (node (lf 565261) (lf 1026930679290298440) (lf 565261) (lf 565261)) (node (lf 9002839869819446395028) (lf 135804584968240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101288661) (lf 7674737355146901635140) (lf 15101288661) (lf 15101288661)) (lf 70926621089857)) (node (node (lf 116560313360530) (lf 1116994971833925690) (lf 116560313360530) (lf 116560313360530)) (node (lf 139100906021045) (lf 8707583853505326350344) (lf 139100906021045) (lf 139100906021045)) (lf 15369543845) (lf 3162439)) (node (node (lf 88521357615255) (lf 1144019870012129344) (lf 88521357615255) (lf 88521357615255)) (node (lf 963880284776317062) (lf 8707601870102859120652) (lf 963880284776317062) (lf 963880284776317062)) (lf 9298226494919463764140) (lf 107213659177000)) (node (node (lf 11745419427) (lf 806225706555179020) (lf 11745419427) (lf 11745419427)) (node (lf 6107619411) (lf 7674728324857902694426) (lf 6107619411) (lf 6107619411)) (lf 2040055) (lf 954870334661230632))) (node (node (node (lf 110511187435657) (lf 1080981571400237142) (lf 110511187435657) (lf 110511187435657)) (node (lf 9076653869361316282518) (lf 1062957272185798724) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 8707863116264642429008) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522841)) (node (node (lf 84626873552489231146975240) (lf 864774695634042904) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4228341791) (lf 7231970428395444469768) (lf 4228341791) (lf 4228341791)) (lf 15504023753) (lf 3424599)) (node (node (lf 35736342749209) (lf 1135043457082949752) (lf 35736342749209) (lf 35736342749209)) (node (lf 14027399365) (lf 7674737324360576057356) (lf 14027399365) (lf 14027399365)) (lf 70926084186161) (lf 107212584484888)) (node (node (lf 828755251310133384) (lf 882803942651101196) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14295802005) (lf 7305757417884556427296) (lf 14295802005) (lf 14295802005)) (lf 16980599019) (lf 125357413204068))) (node (node (node (lf 95668115996806) (lf 1117019164512288870) (lf 95668115996806) (lf 95668115996806)) (node (lf 12953526441) (lf 5903588682303826657288) (lf 12953526441) (lf 12953526441)) (lf 70925010214945) (lf 3457321)) (node (node (lf 12416458905) (lf 954868679756480540) (lf 12416458905) (lf 12416458905)) (node (lf 70922862583857) (lf 8707800026287440527368) (lf 70922862583857) (lf 70922862583857)) (lf 16174882985) (lf 3178861)) (node (node (lf 123705863905425) (lf 9371981927318366765128) (lf 123705863905425) (lf 123705863905425)) (node (lf 1925315) (lf 7231862348601457147924) (lf 1925315) (lf 1925315)) (lf 2056439) (lf 107214061027356)) (node (node (lf 3288719399) (lf 882803943187972116) (lf 3288719399) (lf 3288719399)) (node (lf 14430150809) (lf 7231970443788607258660) (lf 14430150809) (lf 14430150809)) (lf 16980598973) (lf 878307492533633076))) (node (node (node (lf 10134659219) (lf 138548129792028) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 5903651732698609958920) (lf 1548349) (lf 1548349)) (lf 13134604257418382426180) (lf 3408183)) (node (node (lf 18143888236557) (lf 954857690277511208) (lf 18143888236557) (lf 18143888236557)) (node (lf 1859779) (lf 7305604284502109274124) (lf 1859779) (lf 1859779)) (lf 1941613) (lf 3539321)) (node (node (lf 125905692598437) (lf 846775145363636232) (lf 125905692598437) (lf 125905692598437)) (node (lf 62128917192777) (lf 8191246162823429537812) (lf 62128917192777) (lf 62128917192777)) (lf 7852433461) (lf 878307491057238046)) (node (node (lf 1466531) (lf 1112496870838009888) (lf 1466531) (lf 1466531)) (node (lf 1008923978503880856) (lf 1062957271447273520) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023841393) (lf 1116999922454822970))))) (node (node (node (node (node (lf 1597575) (lf 963877535526600768) (lf 1597575) (lf 1597575)) (node (lf 93091568025198314593337364) (lf 1112496871106445348) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 8707746011679214305340) (lf 1794139) (lf 1794139)) (lf 70927023808577)) (node (node (lf 7748434236364146507923) (lf 1134993977180651550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 7305604282303086018568) (lf 68723570860061) (lf 68723570860061)) (lf 15906676963) (lf 3359035)) (node (node (lf 18143888187405) (lf 864790096044884020) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377215173) (lf 720652909414711308) (lf 125908377215173) (lf 125908377215173)) (lf 139104127639725) (lf 3416479)) (node (node (lf 1026919682362613922) (lf 891787497708085256) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1513271053890756680) (lf 6051252716781923729434) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16980549861) (lf 1026927928028200990))) (node (node (node (lf 10134560903) (lf 1144024269602144328) (lf 10134560903) (lf 10134560903)) (node (lf 1564857) (lf 936852088599216188) (lf 1564857) (lf 1564857)) (node (lf 1135030266031145164) (lf 8707800059272789360708) (lf 1135030266031145164) (lf 1135030266031145164)) (lf 3318163)) (node (node (lf 5838725143) (lf 1008916277358231624) (lf 5838725143) (lf 5838725143)) (node (lf 139100905971885) (lf 7674584199774221926408) (lf 139100905971885) (lf 139100905971885)) (lf 1892455) (lf 3260747)) (node (node (lf 14966595743) (lf 1144024268058640456) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 76974404272140) (lf 44535120453701) (lf 44535120453701)) (lf 16175128751) (lf 107215269789760)) (node (node (lf 26940786647049) (lf 806232303625043980) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531287650685304900) (lf 8707755000186771390490) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 13872528070710259515448) (lf 1080971124227833896))) (node (node (node (lf 900812294652502150) (lf 1035951072684589152) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8120639541) (lf 1112503470458011718) (lf 8120639541) (lf 8120639541)) (lf 140202699612319) (lf 3391773)) (node (node (lf 10268893333) (lf 94569274605596) (lf 10268893333) (lf 10268893333)) (node (lf 12953575611) (lf 846751505326768136) (lf 12953575611) (lf 12953575611)) (lf 16711999689) (lf 3318163)) (node (node (lf 10625756950164884652056) (lf 9371846808334429126708) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14027399305) (lf 8707800028486463782924) (lf 14027399305) (lf 14027399305)) (lf 1974481) (lf 900827138058944536)) (node (node (lf 19999309882) (lf 1112503466565697548) (lf 19999309882) (lf 19999309882)) (node (lf 12618104422856248672278) (lf 882793496485330976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114816699) (lf 139651064365182))) (node (node (node (lf 9731940489) (lf 1144046259834699888) (lf 9731940489) (lf 9731940489)) (node (lf 9150449853405299277976) (lf 7674476113383164837896) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15101321377) (lf 3178801)) (node (node (lf 50031738724379) (lf 1135012667535654940) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421857) (lf 6051198665889813790732) (lf 106115691421857) (lf 106115691421857)) (lf 1117024664419893416) (lf 3285391)) (node (node (lf 1008911880453079184) (lf 630578718045208584) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14027432077) (lf 1062930883168043028) (lf 14027432077) (lf 14027432077)) (lf 9224480056518695862450) (lf 116561319460892)) (node (node (lf 62125695688745) (lf 1112477079225761818) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101239497) (lf 8707745998485074772004) (lf 15101239497) (lf 15101239497)) (lf 1139548161054703804) (lf 1035935128759353396)))) (node (node (node (node (lf 106663500726406) (lf 1080971125838446656) (lf 106663500726406) (lf 106663500726406)) (node (lf 103915996881045) (lf 1112511164757819428) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827035) (lf 8707755018878469062716) (lf 1827035) (lf 1827035)) (lf 70926889590897)) (node (node (lf 46732801155093) (lf 1080956279210246184) (lf 46732801155093) (lf 46732801155093)) (node (lf 11658900736126696767540) (lf 6051252706886319079432) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 130307497681061) (lf 3178813)) (node (node (lf 10478020867438799962132) (lf 1116994973712973882) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1630279) (lf 8191075021639542636556) (lf 1630279) (lf 1630279)) (lf 132507057627309) (lf 3383707)) (node (node (lf 3154452519) (lf 1112503466297262088) (lf 3154452519) (lf 3154452519)) (node (lf 132506252353681) (lf 7231862351899992031258) (lf 132506252353681) (lf 132506252353681)) (lf 16443547829) (lf 1144021518340046878))) (node (node (node (lf 1368199) (lf 1035944475614822484) (lf 1368199) (lf 1368199)) (node (lf 1564851) (lf 891820490371940420) (lf 1564851) (lf 1564851)) (node (lf 138553096569036) (lf 1062957272789778500) (lf 138553096569036) (lf 138553096569036)) (lf 3178765)) (node (node (lf 14429642899) (lf 1117010364996714582) (lf 14429642899) (lf 14429642899)) (node (lf 1135011022429913260) (lf 846751500763267080) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1892579) (lf 3260753)) (node (node (lf 14966579351) (lf 1144030865128407124) (lf 14966579351) (lf 14966579351)) (node (lf 1477224663142137864) (lf 8707709956493916209164) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 17114652847) (lf 123158389719136)) (node (node (lf 92919941079177) (lf 738667312688955404) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295916693) (lf 936833393478991898) (lf 14295916693) (lf 14295916693)) (lf 2039993) (lf 107214062059566))) (node (node (node (lf 112711552868493) (lf 1144037463741677664) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825541145) (lf 135802974634054) (lf 3825541145) (lf 3825541145)) (lf 1144037465621479582) (lf 3440927)) (node (node (lf 88520954912905) (lf 105564659515420) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819325103) (lf 8707745983091911983112) (lf 12819325103) (lf 12819325103)) (lf 16175112393) (lf 3457381)) (node (node (lf 88521357598865) (lf 8855446067257749012544) (lf 88521357598865) (lf 88521357598865)) (node (lf 876623) (lf 7231817312605183361044) (lf 876623) (lf 876623)) (lf 958563) (lf 1080971123154092056)) (node (node (lf 130304812884109) (lf 1112518859728715788) (lf 130304812884109) (lf 130304812884109)) (node (lf 14967038151) (lf 891800695740088352) (lf 14967038151) (lf 14967038151)) (lf 70926889607277) (lf 1008913530592428078))) (node (node (node (lf 14026940553) (lf 1080947483117223960) (lf 14026940553) (lf 14026940553)) (node (lf 94905178124558541550665754) (lf 6051198663690790535176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15101206689) (lf 3375413)) (node (node (lf 1270064576834273307) (lf 954857689606422558) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 869299194305118368) (lf 7305577262904345001996) (lf 869299194305118368) (lf 869299194305118368)) (lf 876643) (lf 3252619)) (node (node (lf 1017911383462019235) (lf 806229004821676040) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1941709) (lf 7674692292762348781588) (lf 1941709) (lf 1941709)) (lf 8121131093) (lf 126456924258332)) (node (node (lf 1369155863667154990) (lf 891811142845382682) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14295834777) (lf 891802894763343908) (lf 14295834777) (lf 14295834777)) (lf 115457138711704186634616894) (lf 1144021519816441908)))) (node (node (node (node (lf 565257) (lf 954873085252239432) (lf 565257) (lf 565257)) (node (lf 6936804533563976614036) (lf 107764152565808) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16846151899) (lf 936852085176664124) (lf 16846151899) (lf 16846151899)) (lf 70926889525313)) (node (node (lf 98966248267922) (lf 864790094165835828) (lf 98966248267922) (lf 98966248267922)) (node (lf 106115557187757) (lf 7305631303900850290696) (lf 106115557187757) (lf 106115557187757)) (lf 15906676901) (lf 3350935)) (node (node (lf 10551816850933027127318) (lf 1080969475228827712) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12027736550504854519879) (lf 7231862344203410636812) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 9298240007368016167084) (lf 107212585435160)) (node (node (lf 11745435815) (lf 1062924286836965384) (lf 11745435815) (lf 11745435815)) (node (lf 1080987069898653840) (lf 7305757414586021543962) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1040503) (lf 878304193193394216))) (node (node (node (lf 84122371432583) (lf 1144030866671910996) (lf 84122371432583) (lf 84122371432583)) (node (lf 1564823) (lf 1112511166905303108) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 8707863110767084290118) (lf 53332690001951) (lf 53332690001951)) (lf 3375385)) (node (node (lf 1253401) (lf 1117015862554853472) (lf 1253401) (lf 1253401)) (node (lf 4362592303) (lf 999873890375565320) (lf 4362592303) (lf 4362592303)) (lf 15503777959) (lf 3490133)) (node (node (lf 18144022470681) (lf 1144037462198173792) (lf 18144022470681) (lf 18144022470681)) (node (lf 1646791) (lf 8191237151226128269324) (lf 1646791) (lf 1646791)) (lf 139653682086062) (lf 136352529252472)) (node (node (lf 12416524453) (lf 846775145632071692) (lf 12416524453) (lf 12416524453)) (node (lf 2007253) (lf 882793492458635296) (lf 2007253) (lf 2007253)) (lf 8389615675) (lf 109964250415176))) (node (node (node (lf 13691617421) (lf 1135032463510175844) (lf 13691617421) (lf 13691617421)) (node (lf 12416622761) (lf 135804585246814) (lf 12416622761) (lf 12416622761)) (lf 70925010329681) (lf 3326241)) (node (node (lf 12416393365) (lf 864790088797028380) (lf 12416393365) (lf 12416393365)) (node (lf 17114325167) (lf 8707754990291166740488) (lf 17114325167) (lf 17114325167)) (lf 15369576617) (lf 3408231)) (node (node (lf 123705863954577) (lf 8412724213885960978504) (lf 123705863954577) (lf 123705863954577)) (node (lf 1794253) (lf 7305631310497920057364) (lf 1794253) (lf 1794253)) (lf 2056437) (lf 107212987154460)) (node (node (lf 129754989961356) (lf 806232304161914900) (lf 129754989961356) (lf 129754989961356)) (node (lf 15101255893) (lf 1062937481580478496) (lf 15101255893) (lf 15101255893)) (lf 14020088513050675347516) (lf 1135014320159031342))) (node (node (node (lf 114909770817677) (lf 105562780467228) (lf 114909770817677) (lf 114909770817677)) (node (lf 9224227824150620029082) (lf 7305577260705321746440) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 59930162520133) (lf 3506485)) (node (node (lf 119859250946194) (lf 8855301933377975222302) (lf 119859250946194) (lf 119859250946194)) (node (lf 1614019) (lf 5903651734897633214476) (lf 1614019) (lf 1614019)) (lf 16846266603) (lf 3449251)) (node (node (lf 99517145063587) (lf 1112479277041090568) (lf 99517145063587) (lf 99517145063587)) (node (lf 6376005711) (lf 8707745989688981749780) (lf 6376005711) (lf 6376005711)) (lf 8389566517) (lf 139651063988252)) (node (node (lf 483379) (lf 882793492458659872) (lf 483379) (lf 483379)) (node (lf 16711950489) (lf 891820483057057840) (lf 16711950489) (lf 16711950489)) (lf 17114587327) (lf 1008913531397734458)))) (node (node (node (node (lf 303125) (lf 1035937878545055816) (lf 303125) (lf 303125)) (node (lf 9002857884217955877012) (lf 135805524607024) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980386011) (lf 8191246189211708604484) (lf 16980386011) (lf 16980386011)) (lf 70926620958785)) (node (node (lf 116560313385109) (lf 1135009370343440442) (lf 116560313385109) (lf 116560313385109)) (node (lf 139100906021037) (lf 720650715760164872) (lf 139100906021037) (lf 139100906021037)) (lf 134706081079493) (lf 3227975)) (node (node (lf 10805829787) (lf 1008916279237279816) (lf 10805829787) (lf 10805829787)) (node (lf 1035937878814244998) (lf 846753699786522636) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9298240007367613317292) (lf 13087637648)) (node (node (lf 15503581351) (lf 666609718650896396) (lf 15503581351) (lf 15503581351)) (node (lf 14295916691) (lf 8707745992987516633114) (lf 14295916691) (lf 14295916691)) (lf 2089207) (lf 963877533915988008))) (node (node (node (lf 110512261177481) (lf 1117010368419266646) (lf 110512261177481) (lf 110512261177481)) (node (lf 1515577) (lf 1112518863486812228) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 999913475076243536) (lf 140202833862871) (lf 140202833862871)) (lf 3162395)) (node (node (lf 10330428900450345598996) (lf 900814493675225112) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8523341883) (lf 7305757404690416893960) (lf 8523341883) (lf 8523341883)) (lf 15504023721) (lf 3473751)) (node (node (lf 53328528793625) (lf 1144050656337707128) (lf 53328528793625) (lf 53328528793625)) (node (lf 114912455598217) (lf 8191246158425383026700) (lf 114912455598217) (lf 114912455598217)) (lf 62129722499121) (lf 878294296514854936)) (node (node (lf 7181131823) (lf 1112496869495832588) (lf 7181131823) (lf 7181131823)) (node (lf 16443416773) (lf 7674692299359418548256) (lf 16443416773) (lf 16443416773)) (lf 16980599003) (lf 126456924831846))) (node (node (node (lf 10604380294) (lf 1135033563021803622) (lf 10604380294) (lf 10604380294)) (node (lf 12953526425) (lf 6051162634893771505672) (lf 12953526425) (lf 12953526425)) (lf 1843423) (lf 3522857)) (node (node (lf 12416393353) (lf 1008911876090232860) (lf 12416393353) (lf 12416393353)) (node (lf 35738221944865) (lf 936823497874341896) (lf 35738221944865) (lf 35738221944865)) (lf 16711753897) (lf 3195245)) (node (node (lf 123708011454617) (lf 9372081006510169096264) (lf 123708011454617) (lf 123708011454617)) (node (lf 1925339) (lf 8191093040436098662420) (lf 1925339) (lf 1925339)) (lf 2023603) (lf 107214463729692)) (node (node (lf 4228259887) (lf 1112496870032703508) (lf 4228259887) (lf 4228259887)) (node (lf 15101255881) (lf 7305757420083579682852) (lf 15101255881) (lf 15101255881)) (lf 16980549869) (lf 900827139937992756))) (node (node (node (lf 10403094675) (lf 94568604368926) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026805) (lf 6051225685288554807304) (lf 35738222026805) (lf 35738222026805)) (lf 13134604257418382426148) (lf 3424567)) (node (node (lf 33537319477275) (lf 1135001675372658728) (lf 33537319477275) (lf 33537319477275)) (node (lf 1613893) (lf 7674539165976971395084) (lf 1613893) (lf 1613893)) (lf 1639371844329750628) (lf 3187075)) (node (node (lf 125906229469349) (lf 1112492471180820488) (lf 125906229469349) (lf 125906229469349)) (node (lf 12396716473473078771784) (lf 891794098670321684) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980582645) (lf 900827138461597726)) (node (node (lf 1466515) (lf 891811143248035872) (lf 1466515) (lf 1466515)) (node (lf 1117015867253227672) (lf 107760730013744) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023841377) (lf 1135014320964337722))))) (node (node (node (node (node (lf 1335443) (lf 1008913531800387648) (lf 1335443) (lf 1335443)) (node (lf 93091568007182266614972436) (lf 891811143516471332) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376087579) (lf 882808889648119868) (lf 6376087579) (lf 6376087579)) (lf 70927023743073)) (node (node (lf 1220629) (lf 1144001176435408926) (lf 1220629) (lf 1220629)) (node (lf 35738221977629) (lf 7674539163777948139528) (lf 35738221977629) (lf 35738221977629)) (lf 15369789637) (lf 3391803)) (node (node (lf 33537319477269) (lf 900818893063913524) (lf 33537319477269) (lf 33537319477269)) (node (lf 954875284611965122) (lf 7231844329804901122060) (lf 954875284611965122) (lf 954875284611965122)) (lf 139104396091621) (lf 3441021)) (node (node (lf 1026919682631049378) (lf 891811141637423112) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 132505178579089) (lf 7231844337501482516506) (lf 132505178579089) (lf 132505178579089)) (lf 16980549845) (lf 1080971123556745246))) (node (node (node (lf 11208302727) (lf 963886881576763476) (lf 11208302727) (lf 11208302727)) (node (lf 1515687) (lf 1112503469786923068) (lf 1515687) (lf 1515687)) (node (lf 123159933780172) (lf 936856483223175236) (lf 123159933780172) (lf 123159933780172)) (lf 3514795)) (node (node (lf 10671562903) (lf 1080973871396290632) (lf 10671562903) (lf 10671562903)) (node (lf 864795044787683500) (lf 8191093033839028895752) (lf 864795044787683500) (lf 864795044787683500)) (lf 1612353544697692198) (lf 3178833)) (node (node (lf 10671579287) (lf 963886880033259604) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 7231970430594467725324) (lf 40136939708425) (lf 40136939708425)) (lf 17114734767) (lf 109964250185800)) (node (node (lf 31339370061833) (lf 1112477078286237708) (lf 31339370061833) (lf 31339370061833)) (node (lf 1531287650685304852) (lf 891797397205205018) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1693419988264583224) (lf 1116999921246863400))) (node (node (node (lf 900812294652559497) (lf 1080987068958376032) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4362543145) (lf 999907980940656710) (lf 4362543145) (lf 4362543145)) (lf 140202699579551) (lf 3490077)) (node (node (lf 88520954929289) (lf 95669054717980) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575599) (lf 7305793433487435923464) (lf 12953575599) (lf 12953575599)) (lf 16711999657) (lf 3514795)) (node (node (lf 10625756967207516225564) (lf 8855446060660679245876) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14027399305) (lf 936825696897597452) (lf 14027399305) (lf 14027399305)) (lf 16175177937) (lf 954870333587488792)) (node (node (lf 103915460010125) (lf 999897532962947084) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104419007622332438) (lf 7674737335355692335136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16846250171) (lf 878307492130979886))) (node (node (node (lf 10805715085) (lf 1135043458626453624) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 8190984947447971807240) (lf 1531963) (lf 1531963)) (lf 1843409) (lf 3211569)) (node (node (lf 1270046982769180699) (lf 1144024264971190300) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 106115557171361) (lf 666609713886167052) (lf 106115557171361) (lf 106115557171361)) (lf 1117024664285675688) (lf 3482023)) (node (node (lf 1008911880453030032) (lf 806221308240166920) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1679557) (lf 81372450783252) (lf 1679557) (lf 1679557)) (lf 2007157) (lf 117660831105052)) (node (node (lf 62126769446959) (lf 135800021188634) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711950549) (lf 882795695508586532) (lf 16711950549) (lf 16711950549)) (lf 2089087) (lf 1080971125033140276)))) (node (node (node (node (lf 106505) (lf 1116999922857476160) (lf 106505) (lf 106505)) (node (lf 134702859460773) (lf 1062947929356861476) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794259) (lf 891816088902877244) (lf 1794259) (lf 1794259)) (lf 70926889590881)) (node (node (lf 46732801187861) (lf 102266125287482) (lf 46732801187861) (lf 46732801187861)) (node (lf 11658900736126696767516) (lf 720650710391455752) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 125909316706469) (lf 3195197)) (node (node (lf 10478020867438799962124) (lf 1135009372222488634) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 56630151028807) (lf 8707583855704349605900) (lf 56630151028807) (lf 56630151028807)) (lf 139104127590573) (lf 3441023)) (node (node (lf 6912548903) (lf 999897532694511624) (lf 6912548903) (lf 6912548903)) (node (lf 1080987069898653896) (lf 882790193923751962) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16443416757) (lf 107213927809064))) (node (node (node (lf 1630343) (lf 1080980471888609364) (lf 1630343) (lf 1630343)) (node (lf 1466535) (lf 1112497972765573188) (lf 1466535) (lf 1466535)) (node (lf 138553499222220) (lf 8191291226307494019142) (lf 138553499222220) (lf 138553499222220)) (lf 3195149)) (node (node (lf 14429708439) (lf 1135024763506229334) (lf 14429708439) (lf 14429708439)) (node (lf 1135012671898681516) (lf 882780298319101960) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 15504007367) (lf 3293521)) (node (node (lf 14966841503) (lf 1117010366875762774) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 846753704350023692) (lf 13490512069) (lf 13490512069)) (lf 139654084772070) (lf 125357412974692)) (node (node (lf 11342766245) (lf 1112479277309526028) (lf 11342766245) (lf 11342766245)) (node (lf 14295916741) (lf 7231862355198526914592) (lf 14295916741) (lf 14295916741)) (lf 2056315) (lf 107214464712756))) (node (node (node (lf 11543904397) (lf 1035953271707844708) (lf 11543904397) (lf 11543904397)) (node (lf 8120639529) (lf 999913478498795600) (lf 8120639529) (lf 8120639529)) (lf 1144037465621446814) (lf 3178785)) (node (node (lf 10805780629) (lf 136350985551900) (lf 10805780629) (lf 10805780629)) (node (lf 12819325087) (lf 882780302345797640) (lf 12819325087) (lf 12819325087)) (lf 16175112361) (lf 3506533)) (node (node (lf 106113677910169) (lf 9298239982621621616704) (lf 106113677910169) (lf 106113677910169)) (node (lf 876635) (lf 7305604288900155785236) (lf 876635) (lf 876635)) (lf 1007699) (lf 1116999920173121560)) (node (node (lf 103365704188044) (lf 98415686975500) (lf 103365704188044) (lf 103365704188044)) (node (lf 14967038103) (lf 8191291205416773091360) (lf 14967038103) (lf 14967038103)) (lf 70926889558077) (lf 1026927929101942830))) (node (node (node (lf 14027071633) (lf 11543904284) (lf 14027071633) (lf 14027071633)) (node (lf 138001394393243) (lf 666607514862911496) (lf 138001394393243) (lf 138001394393243)) (lf 6913040483) (lf 3391797)) (node (node (lf 102265185853586) (lf 1116987276192055326) (lf 102265185853586) (lf 102265185853586)) (node (lf 106115624304800) (lf 7674512144379207122956) (lf 106115624304800) (lf 106115624304800)) (lf 1007723) (lf 3375481)) (node (node (lf 1351717) (lf 806232303356608520) (lf 1351717) (lf 1351717)) (node (lf 1679501) (lf 846758102396534804) (lf 1679501) (lf 1679501)) (lf 8121131061) (lf 131954482479132)) (node (node (lf 1369155863667154984) (lf 936847139119169562) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 16711852185) (lf 936838891037130788) (lf 16711852185) (lf 16711852185)) (lf 14093889002893308837950) (lf 878307492936286266)))) (node (node (node (node (lf 172045) (lf 963880284506996808) (lf 172045) (lf 172045)) (node (lf 9002857885867424759972) (lf 135802839924784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070875) (lf 999902479959965756) (lf 14967070875) (lf 14967070875)) (lf 70926889394241)) (node (node (lf 116558434312338) (lf 864793392700719162) (lf 116558434312338) (lf 116558434312338)) (node (lf 139101174472891) (lf 7674566185375712411656) (lf 139101174472891) (lf 139101174472891)) (lf 16443547845) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 1116998272247857216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468220762757857351) (lf 7305649320498383061004) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 8855504637150434525356) (lf 13087408156)) (node (node (lf 11342766215) (lf 1112518859460280328) (lf 11342766215) (lf 11342766215)) (node (lf 1080987069898621072) (lf 7674692296060883664922) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 974951) (lf 878307491728326696))) (node (node (node (lf 92919001325703) (lf 1008923977362178134) (lf 92919001325703) (lf 92919001325703)) (node (lf 2023615) (lf 1062957271447273523) (lf 2023615) (lf 2023615)) (node (lf 69825498701855) (lf 999907977518104646) (lf 69825498701855) (lf 69825498701855)) (lf 3408153)) (node (node (lf 18143619768329) (lf 1135030261064368224) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592287) (lf 1062924286098276360) (lf 4362592287) (lf 4362592287)) (lf 16175128805) (lf 3359063)) (node (node (lf 35736342749213) (lf 1117024660526923888) (lf 35736342749213) (lf 35736342749213)) (node (lf 13490512009) (lf 8707745985290935238668) (lf 13490512009) (lf 13490512009)) (lf 1974385) (lf 138551552508028)) (node (node (lf 11342749833) (lf 1112492471449255948) (lf 11342749833) (lf 11342749833)) (node (lf 1745045) (lf 936836688792387616) (lf 1745045) (lf 1745045)) (lf 8523833403) (lf 116561320181844))) (node (node (node (lf 10671497351) (lf 1144039662764933220) (lf 10671497351) (lf 10671497351)) (node (lf 12416622745) (lf 5460866824533992112136) (lf 12416622745) (lf 12416622745)) (lf 53332689952801) (lf 3375401)) (node (node (lf 101715631349897) (lf 864793387331960860) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325151) (lf 891787501600555016) (lf 17114325151) (lf 17114325151)) (lf 16712081609) (lf 3457383)) (node (node (lf 123708011454623) (lf 9371954905720602493000) (lf 123708011454623) (lf 123708011454623)) (node (lf 1925325) (lf 7674566191972782178324) (lf 1925325) (lf 1925325)) (lf 2007267) (lf 107213658325020)) (node (node (lf 1062952877763625100) (lf 98416223191060) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150857) (lf 882795691481890852) (lf 14430150857) (lf 14430150857)) (lf 16980599021) (lf 1144021519413788718))) (node (node (node (lf 114909770817673) (lf 123154966773788) (lf 114909770817673) (lf 114909770817673)) (node (lf 1126003273486450842) (lf 7674512142180183867400) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 64328745918533) (lf 3522869)) (node (node (lf 981886983952621714) (lf 9371846796239801221150) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1630403) (lf 693631311650439180) (lf 1630403) (lf 1630403)) (lf 1925347) (lf 3473785)) (node (node (lf 125906229436579) (lf 98415417884680) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989319) (lf 882786899415564308) (lf 6375989319) (lf 6375989319)) (lf 7852564565) (lf 878294296917508126)) (node (node (lf 1482931) (lf 882803943993278496) (lf 1482931) (lf 1482931)) (node (lf 16711753881) (lf 936856480001851440) (lf 16711753881) (lf 16711753881)) (lf 1148555360443547838) (lf 1026927929907249210)))) (node (node (node (node (lf 565269) (lf 1080973874818842696) (lf 565269) (lf 565269)) (node (lf 319511) (lf 882808893070671932) (lf 319511) (lf 319511)) (node (lf 15101239501) (lf 8707755023276515573828) (lf 15101239501) (lf 15101239501)) (lf 70926084087873)) (node (node (lf 1237015) (lf 1008911879311720512) (lf 1237015) (lf 1237015)) (node (lf 106115557138605) (lf 738665108900970504) (lf 106115557138605) (lf 106115557138605)) (lf 130307497435301) (lf 3490121)) (node (node (lf 105014166282395) (lf 1026930677746794568) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486466154191170060422) (lf 882782497342357516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175161575) (lf 107214061830190)) (node (node (lf 8486285992611741450374) (lf 693631311851765772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430134419) (lf 882790197950447642) (lf 14430134419) (lf 14430134419)) (lf 2023655) (lf 1008913530189774888))) (node (node (node (lf 756688309946753158) (lf 1135024766928781398) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 4362543157) (lf 107764153057348) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 1062963869859545168) (lf 123710025162911) (lf 123710025162911)) (lf 3195163)) (node (node (lf 10330428896601853558792) (lf 7084360455804573614104) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228243487) (lf 7674692286165279014920) (lf 4228243487) (lf 4228243487)) (lf 16712081639) (lf 3490135)) (node (node (lf 35736342732825) (lf 1144052855360962684) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646789) (lf 8707754992490189996044) (lf 1646789) (lf 1646789)) (lf 70926083956785) (lf 107213927677976)) (node (node (lf 19998916654) (lf 891811141905858572) (lf 19998916654) (lf 19998916654)) (node (lf 14295802005) (lf 7305793446681575456800) (lf 14295802005) (lf 14295802005)) (lf 16980598971) (lf 131954482970736))) (node (node (node (lf 11678122118) (lf 1144040762276560998) (lf 11678122118) (lf 11678122118)) (node (lf 16711688377) (lf 630578717843881992) (lf 16711688377) (lf 16711688377)) (lf 15101321425) (lf 3162411)) (node (node (lf 6789122479188201341064) (lf 1026926274868150300) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 70922862567473) (lf 8707863076682223829000) (lf 70922862567473) (lf 70922862567473)) (lf 1117024664420122824) (lf 3260781)) (node (node (lf 123708011454609) (lf 9150621006130030886998) (lf 123708011454609) (lf 123708011454609)) (node (lf 128657491853506) (lf 846758097833033748) (lf 128657491853506) (lf 128657491853506)) (lf 2056419) (lf 107214866432028)) (node (node (lf 1433767) (lf 1112497969544347668) (lf 1433767) (lf 1433767)) (node (lf 16711950551) (lf 7305793448880598712356) (lf 16711950551) (lf 16711950551)) (lf 139104664527037) (lf 954870335466537012))) (node (node (node (lf 14161191059) (lf 963857191340261406) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026781) (lf 693629112627183624) (lf 35738222026781) (lf 35738222026781)) (lf 13134568224772871192612) (lf 3473719)) (node (node (lf 15944730714125) (lf 1144008874627416104) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 8707556834106585333772) (lf 55531042054213) (lf 55531042054213)) (lf 1639378441600868458) (lf 3219847)) (node (node (lf 125906229502117) (lf 882780298319126536) (lf 125906229502117) (lf 125906229502117)) (node (lf 1513262256791076936) (lf 8191291198819703324692) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114405) (lf 954870333990141982)) (node (node (lf 1482805) (lf 1112497970349654048) (lf 1482805) (lf 1482805)) (node (lf 1117010369560772760) (lf 936857579513495600) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023841345) (lf 1144021520219095098))))))
set_option maxRecDepth 524288 in
private def p23836 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fac36280030d2634c269cc0311a3e1bfc333834d09fe003c36d86df16122bec37e86e505ba03f432f869103de34fc0d081a500be2c5c4a4c0031a61112e2258c0f0896252469b8ad71292112c6938d1b801e2d024a4c44b06ea30dc6a082dd089634e41a6836f081a30e417784ff0dba1bfc33381ed03b2018c000800506be13e468d8a4b0bea33a4139894901ee09a45d34d4188962f3269fc34d03b209a40e14d3d881a113269cc379179a0b7469686ff0cce07b40ec8d2f80c2018c01180789a5b0d3436e84ff1a5d27f6232836f081a1134213842b0be2227e2c385e4889734b41a6889f09fe1b7437f866708962f7455e82df03da0764030806705de27f25eec02300ca01724fec66705be07b40ec806100c601940008005152a116c1ba8ad308ba27f2225cd2d1a4e34b41a6889f09fe1b7437f86a90cce112c5dd845b05c60e140f78323065606946008bdd1a6b0bd41b58d3888970bbc1a6889f09fe1b7437f8d2d0cce0b7c0f781ed034207640318001000a1c44354837506de112c1c28323065627f422e8c83183927f61b788dd023e34d45e480fd1745112e229845b179227f44ff840d06be113422584f909ee179c6748529079618844a785650b4616142704d3989360c22696c34d113e13fc37086c50c661b7437f866706f234e46968d3714c62af40258103002e2a1453a8d3b80fa047a69bc02300d60172696cd37004634b40314d39869a227c27f86df0dca1a4436e86ff0cce0dd41bc80311a6e003c5948b3d05be07bc0f681a1034a076458b80630002000c016802b1a6211944e089bf081a047c2268afb0bea040411d8aed01b6333269bc07900c234b60ec81ed05be0b8c5dd489f981a0b7c6998d27181a0b7c6998d2d06ea30d41778bcb08b6227c4038913009a34d62068d209a67303459f8d2f0dfe199c0f681d900c6008c0078ad49a630a440ff81d5030134be59f862f1a3e012c011810900ba01ac5e54d2d86ea117461a4d2b8212012a694c34d09fe30d2693c36f1a4b019c0284d23869a13fc5e54d21889a33a44a64d1f8dba0d3427f8ad5001e2cfa68eccf70d5d346e22e844c88a316842ce845098af114c215801b18ad34662d0859d0891345e0d9804498af345c1a9802f18ad345e1b9837506ce3074610845b06de2efc59881251a3201740358d169a33008c68bc00f158d3456092812b1711190637286409a27012c688c62d1a1f1bf431e826901d5343619a83cc9a171b6c37e863d01d1342627f8c4d989a012a683c3531a0b07f40fd800c9a07313427f4d018d8a1b8427f4cff99de018a67ec4b106620c7262bc33518ad33ee0d081ee99f3172c27f4cf78d8a19a267ac37100a933ce0dc80d1008933c61b383bf060d33be0908123047533b60c78c4099d71b143704ce98a420d7a64ac59d05a232522fbc59d0bed339e14e85bf0bc909c60fc827099cb1184215419f8966067a671c5410a253386234842a84e30b3c1384cdf84be32aa1c8c3430721337637f86dc99b713642004cd98596097c178426d83ea038c1364cd783ea09b2385c70d0e15335611a82f08d331bfc34c4cd38a8a0e3a668c0e9189e18b2667c3b7084d33361db80968ce31bd43384ccb811a0812342c70d0d0916a62c985a899930a6c6374cc796a62bac07d8b4c998b12142b24cc3814a0e641e34cc1993e081265fc59d087a17dc11a83d2992f325c1024cbd898e14ba65dc343071d32e606c8040994307cc2b78ca0996f0ea42b24ca18b2609146504cb5819e0252659c2d50a6132c612d8cab85960baa35bc5930ada31242d3867799561ada314c6290ced08160f982048d671c143594caf96122c1c1928b0a995b07dc15082530b120862655c70d0ddd32a62c98ca8994b093c2c98ca48cb71b9c32d467983f2171413c462b844219e43158ca98dde169a379c6f50de508760fb821c994f16e42f24ca58356169c651c65b0dce1bda650c5a70406327e33786f08d6b0edc04d46278732189c35a83a6993b0b2c1784c9b88ce109a35ec6bd0daf1b9c36b4c97992e02f264ccc750c69325e31b866f8e0a19ba64ac5c50bed324e315867904411b4e38686d2992302f462cc22118b218d2647c58d043532361a480d90089322e1928986991306042514c8788ce0e3a31cc6270c7132165528325154131160fc8c4499070ecc1834c8183f216742e28564842f07dc10b421b83ee086a63fc0d3008931162e28c4498fb074c14f818498f70d240224c7989d6070a63bc4eb09fd31d638686b698e72994530832514c531c623480cf02cd156e0b4819e823f104c078411b823e046c07a81f904e6156c11d421583ee0852637c1f90b7e09da179c1f904e10bbe179822505dd31b61df842698d701f40784c69859617da1e6c3cd0635014e0e5837100a50f262cc83c898cf0dbc028431d85ee0c72055c1fd01560662632c6fd0cbd1896312866298c713c41af46618dfe1982630c41706bd317e2a2839298bb0974178469b8dfa1a6a62dc4eb09f93166386867898af12c418e4c55836e010a629c3630a860e4a628c2d70b72311a063c0c70475313e37e863c989b1b843628632989715cc2e94c4987320f12623c59d088217da0ccc59f033208ea622c2d104f109d616885c504e9310e1b5830888fb11bc23e495f8b2e16644af4c4188de129a0b9c1730019) (ReplayFast.packedGroup 6 0x34ce61885d1186534c662b86330c5e1b1437f86690ca234a60f6814703b204440314d1f83aa233248ac2ef0a4e075448a4d1b8db613fa653c40d194e113268ac00906bd343e2fa844c9a030d9c6364cd18b7e09ca626c2fb0ac92e962a28cba8d1f1bfc3474ba384b60baa225c20b01310cf61a580e885230cf46938290867b0a442258ba316523024007806f157a006c00b802318022dac19e80cd00812e8e148844b17462e941c8c06f06c211ac1c84ba596762e940818d37023a2e825d2cb3b001e2b425d1c291069a0d2c5d18111023a313427f8b3f1a262e92626c6e11a8e1b1457d863300952e8e1488d011a6e0b7c449cd1b15ad197e0ea88928523112c1488d0f0522112c32f8c4d05ba353c083834d186235345d18b78989b353c5e3465f88960a4432f8c4d0222353c16e834d186213fc36e8d470dfe2e843288143028e114c1b78413084e0edc5bc805101723452626c65f05ba112c1488d4f069a30c427f86dd0dbe313437f86e51742199c34881ed051e07641338063000203ba32fc44b05222f1c03482ef179a0b7c43a429188960d341488c0d1652302400784ff157a1b6c011806d0dfa017c32f8b9583b20702148c44b069a0a445ca82dd1a9604240838b3f15da2e8e27f807d08261b7c07a86e504ce1a4414681ff0d692e565e38b090216003c5aa8a9500362efc17a833d19e10a465ca834d17460b7468081111a3e33441488d2909fe2cfc025862f0dfe1944698814685230b7436e86ff0ca2199c0a181ed03b20a44696c02300bd347e2258d2d172a2e8c16e8d0102220d34668806d1a3e1bfc3288143028e0a4469484ff1a63116461c4291816a0b7436f86e10dca1b1434886330522012c0ff8afb14c602e4576807d012934b61a68c311a122cea680c34d1a5a1bfc33381ed03de07640318003004634cc0d086df0dc21b9436286910c66012c53181a51a622c5a668cba3172a0d340708d510222340459f8cd109fd354616e834d19a234ce27f8d3299a31b84362863300962cf40898d46972b112c6688b951a1f353c6044b95972a33442258d0f0256353c6a6cbc701fa2e82687cb9519a2112c6a680fd020e343c6a7c06906ca0142687cba11a762de25caccd10896343c6048069181a0d3427f86db0dfa197c6a78b950256105c02e80610002076407b82670385353e1a68d0f181a13fc36e86ff0cce1b6c37e863d19a2112c604806917760d2c60782e303da0764030811101d1343e668844b069a353c088812f0256343c16e8d51174a2e8427f806906ca1b7437f8651028e114c1c84d5185ba112c1a68d4709fe30c403482f31a4709a417788969a2b01940348ad09a1f353c088834b1a46343c68a4d4f99a2353416e844b069a353c6a884ff149230c45d2806906ca105c02e80610002001407b835f059a171c1394d518dba1b7c37f86e50cce1a440f6828f03b2099c030806300d200045d0841701ed353e1a68c4d09fe30c4034806103b207b433386ff0d1e2f226a6ccd108962f1c69180690dba018437f81d90cce07b416f8bcc99a333446a18bbb165203ec0828b9516d635160958d3a9a87350c0958d4b1712040c5844d439a862c246a58107082e31ac5764d438212040c0858b891a762d52668c34d19a230346848b2899a30d341a58cd1022204ac6808afb167e342e68584fe9a030d341a5804b0c6618b436286fd0dc218f427f80e9174933465d182dd069a34b466886ff0cce07b40ec80630002340457d8b3f082e03dc27f82671a831b7c14786e50d21340669686ff0cce07b40ec806300460d34025800f0c66340456a4cd1869a34b437f866717460b740f681d900c6008c6688a631a122b52668c34d001e2cfc27f8c4d8dbe1b943488bc984d20a3a5d1cd23189a2c225bdc3b3084d112e225811106ea0d2c5bd8125023a302c6948ba31a4e350c59e4b7b889604441ba834d16f6302c6068bbb025613fc5ca8bc9157a33445948d3f80ca319a668c34b01f6342a5e4c34d09fe1b7437f86a90cce1944607845b05c635025bdc37519a22f2469482dd0dba1b8437f86c50cce18cc0f681d916f62b4c011805f00ca34ac59e4b7b99a20dd45e48d290dbe1b9416e86dd0dfe1a443288a47089604440078b3d06de34fc07e810700aa2e8c5bd812900fa104c07a82730aaa171c673835f05de204269fc143052202d405c81ff16f634e61db809c99a3112c088834d0256334469c82dd1a7e03f45d28ba709fe116c36e86ff0ca2199c3548d41829207bc01983849a7f0b741a68d3f174a2e9c27f845b0dbe051c329c6e50ca534fe1a6834b1a7e343c27f4d3f85ba0d2c61c845b028e194437f863f01d134e6668844b025634e4088834b1a46345436d840d06de1bf431e826901d611740808d4099a3112c088812b1a8a0b746688d4d01fa34fa6a6c34d174a2a1427f802300ca1b7402f86ff03b2199c0f64d3f85ba0d346a384ff15aa008c032805f03b234fc0f6865f0dfa1992668c44b022233446a5c10901fa2bea668c34d19a22bec6848ba499a30d341a58d4709fe2cfc668804a9a930edc04c4d478696343e68786da9a8b112c088834b1a462a5468a86db00461bf432f8d3f00be01945848d438206342a6a0cccf16a934e601883791a3e01e437f86671a722f2c59f82dd021207b40f7804b03b206840d2863300be)) (q (ReplayFast.packedGroup 6 0xd2e1b983771822049469b833d801e2afa0a1c49b0309042e0418d27021504e626681848217020c148837706e6042c0888125023a2ea45a181030696344a085c29101060ddc1b98d37028604e4532810302162a1c69d8a76827304e419e8b430206042c5d48d3b16fd0cf631e8461081a1144687834d067918f65a2810302162eac69d8b80869b0d342e884ff001e1b8c31e86950cd505960b2816104ba0baa31ec9c303da07bc0ec81a1034a018c58c8001000600b401580f104762bf40ea81010302082c577433d968e040c08586e0827334dc16f8add05be04e20a1c0831a6e0a441b9814314ca2b6c69b834d15ba174468441438522050c1b9833d001e2d1219ec373069a0cf400784ff0dba1b7c37f86e50cce1a440f681ef03b206840d2806312922c6219ec3730ba204e20a1c291010634dc16f837315ba0b7c1b98139801e2d1a041c63d05220dcc0418bbd18260ddc608834d027210341b781430b9613fc36e86ff0cce0cf40958b9701f22db4331c45d199d0cf61b7840d177a305417782e308ba1c420a1c37306ee3544608413981060a441b98377182204e40958b970222304c1a6834b0286172c68541438c7a0a441bb837301063044206813902562e5c0888bbd144e28941a68c1505de0b8c36d8b6d067a190c362866302862afc5ca8c36827318f4148808306e62ef41bb8c11081a0dbc60a82ef05c6117409c463d85220dcc0418bbd06ee3044595863d01f604145cb8d4516d918f6148837301062cac1bb8c110696012c319862d0d8a1bf431e8a51022204ac0748b968dd31ba42a94a51869a198c5ca8d2e949f09a4346c34b0d19253e03e809a922b09a45d648f58006060a334c2df17a5020e148837706e60d3404184530cd20dbc48a8c3d18762f3c2e882df09fe1b7436f86ff0dca1944333869111ea04440a380fd020e2ea45bf841300fa0edc07a8055085a026c2c48ce6922b117404146e1970634ec5d646db86de3392334c4530db60dcc60582dd0dc22d1408486691a551b861b984530db6302c16e834d122a04440958d110ba213fc36e86e10dfe1b1432886331a56224c07e8afc922b0bbc68f810901fa041c57e8d3b15dd1b6e1bb837316862f3c08482dd165219a6319862f0d8a1bfc334865103da051c327c1d9022234ba041c083052114a63b0835e810724541b782ef06ee0dcc1a68529187a30ec5e785d105be13fc36d86dd0dbe1bf437f86e50c7a199c34888f50222020c07e81070c9e2ea45bf841300fa109c02a80f50b0e339a041c37706e60d2c1478083082603a45d4408384ce2944527836f04d22ea4472876101ea109c1af80830b0e2f2a47ac1ed03b2018c00088f501fa047c5d448f596a20a3a294c91505de0dcc2948bd105ba0dcc206836f069604e4088812b175603f431085cb04d21a3614780eb189e1a32310c36f085504e622681390a4e14ac406835e8a53103448a836f05de0dcc1a6852905ba188427f86dd0dfe199c388812b129e03f447a842718ce0efc0328b9b002a2a1a4a7c2dd06de23943b0842706be161c27c85e48e23302409cc44d00c600146908ce9027118861b785cb085514a6206891505de0dcc1a68bd30ba20b7c27f86dd0dbe1bfc37286670e221a44294812b17160dcc1b781ed03b22f2461b8101152e109c5ab83bf002a2f02294c40d06de11342f386210b46103422681ef03da06840ec8063000a0d7c6748529129e13842c28ca6922b24541bb8373069a30f461d85d11a062ca248ac373081a302c16e8915168a34ac31986c50cd207b40ec8d2f022204ac5dd8baa922b0b741b9834d122a04440958d110ba213fc36f86e10dca1b1434886331a562bf407e8bc89a232d1c5dd8bac922b0b7469789150899302e1a68bd117a62c2c2e884ff0dc21b14319804b0206042c5c58d4516ad2eee07e834b1a2234aa5a8c2dd03da07640318001023e09a45d448f581fa041c5a8413991ea04e44704b2986ee0dcc5a18d2b179d193e07e842b08262ea2148c29107222ca2148cb2908ce193c5dd82910b962ca46ab8c0b181e0bbc17184590a8a25326abc36108be35326aac00506bd354e36e86ff0d5130260ec81ec9653193c604837518160a442e58b291aa311741b78d4d881a10aa594c64f18120dd4605845d0c9e30245948d4d06ea302c0928d37001e2af26a6cc0f18122eec17782e308b6244e0ea89129a970ef41d78bca8c9f193c233864f1a8f0d845d24d33802e007c59846bb8dea1aea139c1f904e5197e011806d00b9193e148865f1a65050e05c833d028618f437e864e986f008c032805e8cbf0dd4148865f186d350e0118065008534c635886558d2a1952672c42d0ec20f041d88c5786be2f2e27c84f70ac9197e206865f06de0a442e5845d0855224e16e81468cbf0a445e5865f1126352c69948938b961034672465f852235345e5846106aa224c0928061089a149c32f489386ce224c59f801b183d224e14885d100d6224a5e5c2911a9a0a446998c5717960b7469880791a8d34c65e58b3f0522172c0118d3098af0a442e88d511a86103414885cb179a2d0416e8d2b0c6618bc36286ff0cd219440f681d918ae01826a8c2910ba2172c03c8023179a2d04698c2dd1a8610346988d2a98af044462b81469a9b34cc1488d4b86ea30de61a85d1186d351e17781d51121) (q (ReplayFast.packedGroup 6 0x35ee04680bc9af314f41474d778b7217da6bac54706c60e3a6b9c40d06bd1a7634e828e8d571aac6b8c0151559346e3408d1a9adf06440e04d6d97161ba26b5c65b0ce535a61ae85169abb0d7421340db882603d2064c0db019208ea68bc6610dba13ac350804b01ca0712601c59b09c12afe092805c8d570cfc5f8469d8d3a1aaa513c0d11a2d28960008044914b05fc04e433d8646343a0b9c4f10a65013e19e8a25144e22946018abf00460194028804f06a60dc46ae8d69007e05cc0e84d6998062afc06988a482e706cc0d681731ab301ec11d4c039ab20054601468381a61a0a6b3c36b19d9359620a835e9ac733743284663881a198a676c33f19d9358619f8b289abf01940218041019618946aecbdd05a630da661c0f5198603c26adc1b70309343601482f7066e0f3237fc0290dfd2db621584270b0e16ec2b248b3805e0bdc68648a59ab2300c00f8b6c893b229445583111165122e245849d0ac9356619e8d5786d635361d9833f060d1bfe19c86fe86670ccc5944625836218926a3c0dd019608ea69bc25704312cae17f8808867b0cf45958c029a43008c0db8c7e9657006c5954d1f83be078411d4d13825a04bc11d433d8dbe0cf22e3c07d01e909ce1af80f50b8e09ca1d5c3070612121c1d54d1182ee0032687c02f0dfd342e089840701d1112e06a844a9a1307846974d03805600b411d468d82521a3267ec41300fa31ac1db8cc499e3160c2d6821699db0eec1834ce79926195c0d54ce581aa031411d4cd180fa333e1db80d3012d331621680f519870b3c34b449f893e2e02641c37118f3072c02a411b8236047a634c3c307460ffa627c1750019312604a858f012d310e16382ea9883049469b4c3f80d61b946778d3689eb14ac2b284f506bd30d62a084f1186930ee1b48c3a987b001c0c14c3b893e0c2219ec33d165530d624a8b7f182b0db428986db8bba175c29586db0ac9304e1b68491090a14ac21584270bae32da166c2cd0d2d30462498026981b0ff426283fa981712446624c098dae19fa5e8c05d005608ea5e7c64106a10ee627885410a2d0eae1d583b90ac9031e06b80c697930c8c65c4bbd892a060a5ddc69b06312eae0db803e9753126c013c36f004d2e5e014800c972b13ac3504b7f82d62dfa5c5c6cb0da9128624784a10ac92e061b383bf06152dfe24484ad08e12dee08f841301e60004133806303b231e25a8c4eb03811c4e0db80448e1b1134168c5c505a209ca382c4611a791c0e01784b189620cd619a831c8dff12c418e46fd805e33f237ac02f00b91bb61b38308869707e41a5428f86e60a3a375c59919851ba62cb8cec8dcf165c62044a98b2e12a2255c5970955129e2cb84a6878b16641e246c78b3231222d2c5930b49169e2c985a6878f16641e345ed8b2a17b22f7c5950bdd17ae2ca85ea840707cc101420783e6081a34bc1f919a1197634b865c8c771a5c31d467d8dea19f2350c6ff0d411afe36386be8d3f1b1c34f46478d8e191a366c6e70d991b2e38286e88d8b1c1438146c38e0a1b2a343c7050d0d191638286448c931c3432446a58d8a1c4a34ec6ed0d391a0637e86808d471bf436145538dd6154a1a8c6a506a11a8635183508d031a841a842218d02088233fc67f044119f633e82208cf719ec1104b4580a20d540784b438b3a31a2190c2f7064109e60fc827884ef07e413b43a185f20e82183c2f5060d02160fe8084843307dc10c431f85ee0c7a18dc2f7063511c617d847086170bd4185416d83f605b21e9c5a107a5293e17a8a4e96530bd4678495f8b26257a57ec2f5188529462098948949f0d9c1de84a10615252623489188a571044295491b85ee0cbc678491986ce2dea48bc487092e1592013c2f507660c2a012c025004d01c60388c66804f009c11d462f87021aa437f862f009524562e584730a011b861b38050851f0ca41c0416585ea0d9c6414083810605941478c130a763052147c08306e614f460641658106059414786e106ee30ec29d8c3c922706d411d46e5805a077c02f468d824e08ea295c40f0ac90a3e1b983750a7a30d20b2c28f024a14ac0b2468386920102312c1b90475070e0e186250c8518fe11086970d05188637f863e8a57020c147806700d61b841b9852b168a003c56d452b81061b841b9853b168e003c56e428f81060a3c37083730a5611741b982dd081a18842e58913022204ac34680fd175614ec5d6468d8d1a14ec372468d975a2454346491386de103465386e38b0e109a147c0830dc60dcc295828f02122d1429d8b46851f1174147452b97a214ec5e9428f85de1b8c1b98083051e2f4461f82dd0a56181c309861903aa246448d89170be21a4e2be85e48a570b74489428f85de1b8c1b9840d010614ec5a38bd300960b7431986c50d262524527828f03aa1ecc48a835f025611342958d2e949f172c6a6494986ce0dcc5a387118036309a372ca4f17551b8e04186e18dc230c429f8c388dc314ec29e8c328dbf0bd41b3834119051b7637f862e8db70be41af430985ea0c2213ac1f904e91a5640388130c06203a348c40d084d19ae000805c8c7b047469d44518b8617da1a6c023007d0d2e668842a8107020c2338d4701050a462b28bcb05f60d7a085c2dd03d9020e148837706e6020c0858c11024a0d2c595806702cb01840f0846502c9) (ReplayFast.packedGroup 6 0x1bc2a183949bbb01f4106809a98a701b46294d1588ae34526edc35506ba146a030c12500c1376600581809baf0b1434b4bd199de2f426eac5a1015e08ea601c59f1805314e1a38c5287570cfc1d54dd38ad6169a08ec067023917b615e85ec9b0309146c04d7f857a35fa331c36f0cc537461b78d0c946f0a8451b4dcf86d60c2a6cbc2571b2d2dfe27b8b7e9b9b07d40e24dcb8b9610b26e4c2e303d932ce659852e9b8f1034230842699730dcc1948318980f104c2164b2f868e0d92562cd4700890d2e069834a9457008c0358cb894530cbc5628c071452006c597437d8d520df2514ca29065e0d245624a29865e2b145158a291abd37166268dc39b3a23326b7c6f30d11301e36f8c06998b0d0c6294c5f972a1aa220ec41d06bd31361ba8c5e98331514281c3430a05305e1af8c0f85f231325b7c36f00fa104c6628c6a865f0cbc00a8c06919b03e4685433b8396146a197c33b009e0cbc1948dc4865f233419d804f06ea0dcc60b832f181d23366b786a90926306419d804f119a13ac66e8493183213f42398b8100222dba6b7c49318320cec02788cd0701315e6b7828e8677370c19d8da915fa125c1b58a2b145215141c7841b85ea0ebc20d8c569b8b1bf4607432f805e0cba6e1c00f165d124e24986ec9b8311b46ba4c5f88ae0dfa1b2c5450a050b361d98da880e701cc1a3836518bd0a7614e82cc8ba716d42e94db98af208126dac4351b5536962c780931a6d362e0c886e68b4b15ac12785a49a5b093c2d44d1d876e0862632c3ef01292d1601981aa947715d41024a3784a6085e2c48216944f16d466b41bf98ca06fa362c5a50ba61b1437848e38d5e0e0a2f6c5b70bd9237e12a858d02fa086a46ccc5901811bd612c82188cbf0a9421643459aa613fa139c72d0019047608e866b168902de51c8a3d016e2b3413980230cbe01b4696834507a30b4c6c5426184c208ea1a5ca25199d09ce05b8acd04e634fc59b433780ca0142139cc2504e614dc19b8bc3069630a41e8812b173a03ec02586dd0d5236d41c143d1984a09cc05b8acd066e2f0c0118bfb0a6e018c61681d908b60b8c1c18d1d03d90d2e13980b7159a14dc22b83830d521b7400b804b16ea03ec6688b9c866f02dc5668a39147a01ac61f80d7069a06cc00c8be484e702dc5668373066e307a05bc0b7001e2cda0d3c5e10ac9068e206845f089902de05b8bc308d20d2a05bc34b08a62fec29b8a3b146e04cc1b780550dea071c6a78c05184a0b7451383850d5e1ac467b865507a236c40ec81dd05de236426084cd09ae02dc1398da4816f069c0a588df11c602dc2b581a284e7301409980fd1b722e74209812b025201f407a8273192a36fe1ad853491b3301409988d9100203f46d28db9173a104c094807d04e5289e61283230652289a686c1c700a90d2e6338dbf06de019c5e18069184a1bd402a81c7180a370468680fd173a104c094807d069603d2686cd0d178537065e18bfb038e301416e8da5185a0bbc22d88dc9b7f0dbc63386f500aa019c5e18069184a071c6dc8d0d9b6a34326dccc05178603f46dc8da49a1b2f0c5fd8c0505ba0bbc46e4a279a1e307a37ac01317c90f465fd8537038e042c6024337805e0f44292833706390f461e8806d184a01ac5e18d0d00ca2cdc0178537147228f403186f51b7e370411d8129025e2e7461480fb06ea289c1c14dc1805e0ce425a831c9b7f00bc09380af025a2e7418d8c2901f60c8c1c28a278d52188468546f5805e0f440328337166e006400b8be5144e2dd21e8c02f147228f46be86f505a60cdc18d831d07a2067411d8d471b7b06e40234dbb885a0f942154db99a762e726dbc35b001936d622d8c2c9b671aa41c14d0d88ae34346144d6980c6055402f4d1586ea0e0a320c3551ad117be0fa82bb0c7d12a60c7835085870b0c2f7435188de12a2107c41904de34520c4c183031205ac107856481db13ac13483510c8203b26d8c2dd03dd36be29e84eb070635be6a984fc9abf008c6af46ed867e1bb2643cd6f0dcd140e1b08c86879b0db41ae850308590cbe17b832f079936b60f381469af7090c6bd4dab814a1b1a6d4c36b060d369e01c826101bd2526206894892871bec2d348d58a4e33a4460c00500c50e9e1cc83a6917f35ac10348bb91aa22ec0458089128522ee45f88ba8c57314403141a3834618aa45fc8bf011e23026d2cc051786041c5ba48db91b2236c17f88de83a306140e84d159a2a03d25f9c34317e50996177826491ab22ec46a808d11b5368e2338cd297e70d8462f490586de0152481c59304a2028433e48cd8a7a14e45f944a189420c2a464c903120a232413e88cc920b240c13f8281120924260fb81fd0d690cd601783349207232c48182871211365e0498d969b430efc04d4d9f802a004c5014d9d8c821ab26cdc6a907013666242852a815b02b40064d978b1e086a6cac6850e01364e1b983809b23167c2ce852e9ab3027404b81f71ab1363e29e8382885f114c214c42906aa10ba6c6c0fb0095362e0208043032a351a6c4c4eb038914760c781a88a2b14541ab851c9b0f16e42f5c43d1685066e0068d05033608ea09ec0a1027a03022ddc5bb0b7a0d7a160c2c10bd536160f0812300c1360e192837e88d70bd41b3835e872b0d8423583949b0315bc2d34d7f8b6e335a6bec02f00bd)))) (q (q (ReplayFast.packedGroup 6 0x526171845b0291267e0fb81fb0309190e203866481870d246af407b818601ec04b41458a7e3722074c14501d2008458d434f89b214ca074c1451396008c07481df03c206dc46d40e9828a2c3c37f8b3f1396008c0018063022206dc6fd899f069e190c5a48c4d0d5218841a4865f1a122bc40748afe933f06dc1b989cb0046190c5a48c4d0d4e379c57f812911b5190e0db89cb004604be09788da836706cc0d6823a828b0514321891380422c4a32fc34918fd190e0db86ff028a2c841b98b051362008c0018349008a010c4898643189a2c8a321c6a7036e008c1a48043008a26c4684891315ee381459141458006190c0a2865e93330f042b2465f86e614f46f186a900421a9c34d89a9135a197a0a2c1450c860dcc29e8de30d4e06dc0118349008a010c4d28d0912262bd47008b0c828b190c4cc8144933b19845a8499986e614f46f186a919ba06dc0118349008a077c0f08d4703ee07ec4a7c18508e6316a470c20b1a910516011806300be190c0018145036e008c1a48c7f06e614f46f186a70d361aa44ce89990cbd05160db80230692011405a83730a7a378c3548cdd18b611cc08886b10caa1a9c34d89a1030a07dc6848913129e051447080f9133d26860db80230692011405a83730a7a378c35481110d621954353869b0cc207ec6c48d09122607d4470894f88b6115c5a548e18cbe051407c89a08c871bfc58b86ff0c8606dc4df802303be078446dc3491589190e37f8b090a7a008c031805f11b606dc4df80231a2a2cf43218c7a91b713ac37f86a7036e26fc01183491a12011457d89131bd22cf2346cbbb0d4d19ae089831e8cbf198466e84eb18b61a842adc4ff0b6611d423b831706320e6c5c58c868a3f06cc6fc44b3841a027218fc0fd1125000e001831f064212cc4c68327148912ce195832513110c7e001831f1a7e271218fc5a10b3e0c8c011831f064a27040328683003e277a1aac12b0cd603da074c0f901d1035622d8ad68007000c06a89c30296262c1938a43067b0bdc0178d048297008c0328d0700a10356191832b064a0354687898681ab158c2ac82fd0046343c4df8a4900ca350c68281b7140e128c23c872e80070cf4001855b157a147c0a580d509660c9c5e3865f06aa198c5bc8ba101f2374402782dd09d609a43868c328cbf04ac32f83548967147c06a814b05fa2b4454b84b30a3e1a3454386631ba229dc02780f905ba13ac1348add0e1b14ec2e88d4109fd1a36095865f882e11746e8870d1be9147e618832715b5035617e80d50a3d14a603d807f07a5147e1aa83270967008464243ad929e0dbc20989050cbe2dba1aac02117d1047e1db8dd116dd03560a580d506aa0c9c54b8ad9023e2a1a1aacbc7185e2e8408fc4071ba2013c041866481ab052c06a800106de047c02b805084cb1a3469d414b95660c9c5ff40d586462bb419384eb04ca02d40a580d514ed052e54b8dd1009e2b746f582dd020e14ec2e8814b1ac613fa132cb7f04ca29dc03e8c491a92025c10583ad06aa159402a8051083205e42598c6a84cb2a5c1b78dd100a2013c16e810715ba37ac177853b0ba2238446e826511ca133c21088da84cb0dbc2098dd100aa013c16e810704ca12cc03180f103c2077c040823a84cb16b428f817f04c9147e27384e30a3e0bbc29444b38d1a12cc09640d581aa0d546868aef876e2dba1aac07d06a60d540068c6b02d21a32576c01515a12af653283271675156e1918d5f0ab525360f0812f00c5244e3218d2f03c2077c6a34643836e008c09780591bf6351a2adc3230006008c10481be89fb0b8c22c8146841306dc63f801f15dd06fe0108b18825b1a3402c855a80070cf417e832b064a13f45768c73025a380c0018021154500ae22e836f0d21000e56a8ab1150a14f40df81d90c8600140018ab108ba0dbc2068dd1089a2af456b82ef19d20b7422d894c800700b4015800300ae04bc489823b1a46071c10481809a472a145588abd05e60b7469146438c86018a0dfc53d037e34ca321cad50222190c3318a748c8714f454280f909d6374455e826901ce190c67584ff0b963542489c1af1225380e192832b082e04ac635801f14e934ce6e88abc95db0c9419e83231abe2bb458bc021162d2bb619283231abe008c0db8c7f15da0bf41928d3289fb0c94195833d05fa13f4639812d15aa2ac41e78e0315a538162758de69c0714f468a86a91c0a380c5514e0588ae11e46d74e0399ba14f427584ff1ba22af42e88ad689fb13f41918d5e89fb0c9419e832305fa32bc59f8b3d164214f468a86a709fa2bec700c4eb1bd113f6590853d1a2a13f43544dff820e052a684c0231a1113f666e8b210a7a008c27584fd162e37f60db8d09808a06dc0118d0903be37ee259855a9a1303746a3868d1a1137e61058180979f101c5e788cc8ccb03f407641bf85ba09a40f681bf0cc937de343867a9beb104c07944fd88f213f25b6cb6d06bd37ce6f884270bc214aa6f8c42b08520ed42954def8826171a6f6c0231a0937ae54b8ad908b22b7228acad708aa2b4a190c59f0b4200bc19043cd86da14541e6851a819b03341a643cf86e60dd4569412d86560c9454a40b3805604b41e7807b018a02ca27ac36d09e937a61ba8de7880e1a02075c407022603aa6f2c1fd03f203d26f1c325070137860d9803e9bbf) (q (ReplayFast.packedGroup 6 0x7e40fe80f6828707ec0fb8142935707dc0fe8da0935325dc4c08329145925de1958c8a90eb24244eb8875135234fc4bb49a9921200444eb4875802e26c220bc2f703f607f45cb4355882e0d52439c023123d21c60fc81f710e621c413e88749343000c4cbc1cd19e913d62098de484df124427a407d80fa09bc07a49958b1a15924c8c4911b3125f6239802692eb355c566496186460b324aac33f1b51248e24d86ec924309a45cd491f85ea341248ec45b0705244e5e78af8920f1ebc0b887ba91d7235c575801d1629235e00c801716b523262eb85dd0a0a305a1fec3fd081e0f4a2edc5a107f9173e2f1836d180e0f942f185ce834f176c0d348939126041407d8b4e917b05c46504893971203fc5aa470d85e62322360c3b100fe025a35ec5e30ab51a961db8c9a8d430dcc6c146998686118c6ba464386c6190a1aec35d08591a4622f86908d1f178c1b6851a879b178c1e6468383221b9c35e8db48d030b2c29944ed83fa13b2328c59f0b361392321c3431b450e5e1a18463072d020e0fb808284cf099c6c4402d805a37ea31ec2691b1118963128c33064e2b72312c32506562b5a311ca43064e262a1dac3b5196d173e209842a8b23008c0368c5481af008c03580d7187d158e06987128ab711a41db8428813b033c234842902c628dc04e45298ab214a41fd4559819e333227fc469085113be12885a689db07dc04c44b38a76372207bc41301ed11e607d8d0a88eb16142514303864a30e211dc0d51529020e129823a8007006c0018d270006020c091830286fb149c29684e086ef082c04e4215972a0df2041c0031a4e020a109c5a10b3a113a09ec1790139048e1a48a2a8107000c041832b064a0c8c17e8d0f064631cc4e089bf00d603640914083802a020a091cdbd187d020e041800314be01ac01189b1136630fc06b8912819b078467f4083802a0334041802114b9020e0668a690a7a000c23481230c7a033c04183b714b210a404e8213027a299c1ba840702c32e546cd413d824a329a091c0cd003e295a06bc0d71bc1033600180d9019a14f4035802308d20ddc09181d70d060d2410a80471242247445e8243037206c426c84cf0802248c48f85a10ad6169c23c86f9135618e4677813d11d5048e1bb800308d20364066806b02c2059c1738121024603640358c4105fa0d2402381b108ea12cc2ac85631356273c251847908aa2552259c1b1069218946ea84778b36100223ac9c9138e33ba066c377000601ac06c846908ea075c23b80cd18e20edc12d8429042e027223bcb1b165a2bc410082158692011c48381b9042911d623480d913962734035816705ce30fa1bbc003007701ac01180d91755000e01d800306ee11d2075c0fd01d510be2e5842e81d719ac328862101d50dde00a8477003e29dc331870315b20ddc568447795b62a5c010847715b2007c53b8aa51ba20edc1d6804f0c862a1a23bc01f0cc629da23ac00300760c0e00a8a6481070edc25940038076000c2ad80150e06020c181847500422a7a23acab106e611dc23a8de287970f2c2b2447795620dcc35384eb09da2ad46f38a7f023e11da276c66308ef007c53744758a722ae2181c083002a2ada135c0fd01d709a407541ed8a7e2f520edc5ef0d81071667c81c482d705ac2384083802a020a085c26901fa235a041c083132e25c4190898906e614f41c086a70d361abc67b86a90cc23374010897512c216446e8897d0216076c2758c5b1b120c5c18c86810dce11dc23a826b037b0e6c5c54083837a020c0108a8c81072a6c6e881ed01050a3616f870c81072a6c29e838106ea020c4598a9883db13ac6e88a910a7a1aa466e84ff0ba22a720dec1bd051a008400f8a6d004214f418186a70d52198466e836f12e613ac27f85cb09da0f041d88bcb1b12099c6f78a7d1bd22a9c2068d7303da303a276c3ad038a29f42068de9154d0c0e1c2845b15550a360108aa8837b06f429e828d06060e02146c1bd051a0c0e6e8870301050a3600f86a90cc213ac6c486a1080a14f43548cdd09d613fc2e582670d621954353828d04d20a142e88a8b06de37d4088842b08a6224a146cdd114e225ec6f781c516fe2a041e083b11bd22f2c2b28ac103db17c42e441c586de10b20dec70315aa06f41b981c51bc506f60de81c58a7e2b820dec6a70d361abc3528cf70d521a6456a8373132a26440e284e909da13bc18b8319094a06f418183991ba22b0c16e8db103da063c0ec85350bce129c36a8ae10d96116c2e78622837b1abc67b86a90d1e05bc6e88ac305ba36c40f6818f037a11f42b88579051907160e28ad48b8f198c56f41c58d520dcc35084050cc2007c53c8dd11586071413382690b8e2a222adc03b0ab6005452f49698b4a238636b86f68ab700ec4708003002a1c0c2ad49658da632a22adc53d12d2259453183731bc613ac35486a70d023374330869b0ab6316a470c03b002a29a223ec47d0dce1b4c364403b807623844e289a10042282a470cd3f007627344d9832113820dcc29e8de30d5200844d78cdd0b36167c62d8473036e0d24271403b9a7e00ea0dfc06500461a0a074c5e70a69034606888e0807703a40df8023007608261a48c54807703a401189a9007608224d4c0230e270d2438940e99a7e03a24d0c349038706dc6a140e78386039a040c0810019) (ReplayFast.packedGroup 6 0x2204307888490f321e444d80e31105146e1a9835b0a3529a60ae82f094cf0d4c0c94a5f86b6064a136c2bb04d9174e14285d294b31d8c0064a578de634b2529ca5714a632b202dc02300b5295e4558da50851294e06782ee9493328c523c24f031a06a2511c04f15760ca460048b1859237d2455c15d05dd221e1b8851290ff00e427145579156155c443843310fd155e21a8437116105b62ab816c9427053c1648130942304240818b86941f05a40c14a0b86a60d642134a078b3e138a1aec35706b922e621c8daa915722e4455843911010e861d085c90ac928062ce82cb01051aae163859f033a020a0cbc24f0d6d064e0cb8192858316dc38582c0869b03641a6439788da013a130c261072e2fc46b886ab1426284402046ab872e2fc41a48d70872f1b7c35586df155a0b340078b1c86c713e41af426186c62fc41308b1d059a1aac130806516390d8e1308b1d00ca35c2130c04904c20d8c5af801716390d8e36f86ab1651098600d8bf083470d8c2a38cba80c304940d1806f00c2149c1cb40a9996635da020c0230dca010402180810152098210bc179042d064e0c9800c93db0d5c6ae49df97b609a45c649d784d22e1a2afc5550abe128a4e6c0a7139711040984233846608940dd49c199062eca339c3b71b8d0eee1db83ac87570eec1a483aa87770eec5fe801515710eee19f83ab93822c941d58b670ce6019455c83bb002a2ff2339c9c118ce2c9203dc3b708d201ec36083d30ce527064e086df00362ff24e0c00f15710eae00f8bfd139627344e0425584aa0dac1d549cd803e355c5fe445f88be0e3a4e5c6df157127060078b24936b0f4c200498f86460d921d5c2f51aca0eaa12ac357131d07860f08062842f095410b425984b234724d9c17919e100b60d7802c813b0edc04e48d780d2000a44bc57b112d164600d88d6868f0d1c2c849a581de280220fc19b14a5106e20f841a8313267c0c4499d933a3064027499d936230144ce8d57165926764ce800f158526764d886df1809266e05a871293270d0469a405380060194029426f890a09ba4c7c4f9075525ee0e5851692e70b8c514441984b6310a0b3c2e702cd01f620c807c92db36a40d9cd4b0365253e0118062928702842f78942923f081408686470ce9228e1018d6b0351225e121808d040d0b4e2cb846f1ad902a605380a900b906ce17a83671ae5020602f82d300b900960c1825503660094040489581de28c234ec69d1971144616285c8863b00bc18e41fb819e34e20cdc1fb0a22066c0778897112a26ea44bc19b03f6005c44b48a19aaa018a44bc9db01de1c3606781f703fa02520fdc70d0a22225c24a81fb03ee225c0c381cb002a006c4b34897804200544b9489586e23492438c4f106da35ca386c12301dd19ce1a483fa8abb0dbc6e34511833626c451c419b892621cc4c9819b0026283a197c0670dc1066e4398993001e2ea44e540ef865e066c1bc8003147221cc4c9800f01dd066e43a832f06f2000c0fd81f70a7a066c2888873140615743198ceb036e253a2aec511065e0de400188731bda0d644fb80ef1b1a37944f4451181de0cbc1bc800303ee07f400b800f12d636844c045058dae19ca0cdc01901df03bc19789cb10ea14f41bc8003137613ac0cd8d2f0a0a35f402f89bf0046259c62b847300222e044cd450580ae247a0cdc0ef065e272c0ec850501de21d41978379000626ec17a89cb045a088c2ae823103fa37b44b3819b1af200bc4df4505933a1aa220bc03700190da62a0880c86ab14b4272432f865e08b411181f903ee0bc42f182a8865f21d4116822305d20da40778379065e073c20b82dd0a0a0d5417b822d04460ba40fc81f71bda01e444a8897050221c21aac87506d20b74077837903f226fc084804b0dba1aa4386807912f6225c6268269148e0d544f64505882e03bc19781cf045a088c174870d061a21d41b4841705ba03bc19781cf045a088c174837903f207dc03c87251146225444b85050a161444450897b050209a443a853f01de273c02586dd0d5225b24bdc323187626a24b6c369189a003c4b68c61131d1c3643a836905ba07ec0fc81f71bda1f6c3f782831022143c6ad441781de26d420b8023123e006c50f441781de26d4007897a865f0de443a80ef06d21c34116822305d2105c03c897b065e224220bc1fb03fa008c20b800d123e288c50f832506921ed2386c87506d208b411182e903ee0b743d9870d08260db4631436981de26941b4801b13ed0da607789a506d233b400b89d492df0d2439340ef829603bc633432f85c60cba0c0c50f094503be6ab887506f208b411181f9136603bc0c0896d12de260400181cd05d227044bd41819aae06046cf40ef83f207f40778de500ae0d6468249b399ea26ca4e3c2dd0f6526ce0c08d5706f2000c5018013130106066ab887506f237440c08d051366015c482822d04460ba40fc81fd0396000c07789f7143e27a44e0c2dd021526ce43a822d044637441748d5703f226cc4fb8a1f05ba225c27a826913d126ce02989b186f2000a0c0c8751ba2355c1bc80050302072c1ac822d04460ba46f2800313ee27a450f80fd135b0b743b041819aae07ec0fe800d05ee26a443a837903ee061c0c084cf092a135440f80030a7a28e2451c1f903ee225444b828311450eee1dd8da881ef))) (q (ReplayFast.packedGroup 6 0x7521e5c0e3079511de14084718ade02246608d8087f7094c14f82ea879702242ba828b123d0ad615a818d048e339a1e0c4f10a8214ba1d8c40307f616ac1e540a7814e284a148c3b107820a42235c3610d49114623f854d0905113e1218c08888f168423b442389e20db46c88c0f0a56318a20ec26f18c5104620885bb0859106e0018a8282cf2f440648166875337c46f983a9034d0ebe1d784178a562db21e8c53d03350f3629583af179611aa1e2c08f040909be207826e877b094c12d8184874b0d6c1a981cd03d614621d0ccc318dd0e764b286e687370fc4400435d86b60d642e48813181e17e42c1880e83d717642ef8c0e8287050c0f542198b12086219cc5bb113d00a6014833900890d5e2da826c86830e1c1af431b80fe08341d8809a85cb150c299407398c61044207848b004d01060208b85063601cc00a8a7a80e701045c282e500e6264c0298b8685cb2bd400d82e48637248c5c34041808200845c340418082004c53d404180322bd4032834113ca278c02042e58dbe2e1a160c3bd083501761e8805c8467108c20e4213859611420fec87700f107c60c18cf08383105422440c18146030205dc033017502c62c186f4815b02c405640bf81460e6404683c7193202fa0d6c57902e222fc0d4419f810a140a0c9c15700b9062e23081251a7905f628585f9102105d639c814b8c0a1cd20a1c6670cc20702042c5370a82151404281430296349c077414b8a6e15042a280850286000c6ab8a308287107c00187030286052c4e1800f1315052e0f8814b137e258c4b3837306521a7414784eb0d521a9c62b8cdd0cc22e5434d8c8708de31dc2d983170daa15c41cd86ca8297003c0fb81fd1b42005c4b541439302003c4dd40858a82151404281b70286267c266800314562252042c14b0109037e6a98d8e810b15042a280df10e6021206fc1d301de008c035871d1a0902160018a308107111c16b80af0bee15841e9405b857e02846494037846e0bc2012cd6f0b4d0036006808302ea0094529829f05260a8413d82570852365c04980df07b605640a78df5026610a41d4817d0b1a07dc01b84890aca16bc43e888f10de038c13686890de6016c45a88b71116093c2b485a680b70aec08b8889115a22bc127860f0b51003606c800c806b2dd459b81051785003602d803504ae294c0c5820d0106009414982a105e208dc165800d08520e74458808480b7095c02d417786a610aa006c1770b1a07dc6888db7001a03ca02dc05b05e1062e012825701a6323a079c5c9181d00de2ce80368107009407988df01a60094079825702fa0574041418985ea0d4c28c84a281e705d4529829f05260a8412b80f302ba05b446388c51196234446782f10596234c2fc82c1032505b616382f081e70fa40ba8a53053e0a4c150827b04ae03cc47e893b1256243c2b6815d05e23274164893f11e216dc0d640f382ea294c14f818b01e605b41f0892e82db05d4529829f04ae0a4c48685b50426057413d80c7127a23bc13686890d7622e2079c18b02ba294c14f829304ae03cc47c816d193a24420b6ca5304f617e42d8819e81e7062c2b98a53053e0a4c13d82570b6a05b410988ff0bf203cc62587010d0a1c2c0c4421382ba32720b6c5b50ae6294c13d816d035b09b434486f30333093c2d3416d94a60a7c13d8257033205b40ae80c711e5067e0d68c4a83170fa40ba8a53053e0a4c47d89291216093c2da818b125a17e4109418b87d2294c149829f121607d40ba89290b2609ec12b8a0107c2067c0c5892711da0aec13680a51bed084e1f48a5305260a7c4858175125215a42e981ad94ae1c1a079c8f901e623a20cfc15d018d06660ae82571939064e3778d2c831335fc2f680e10862284a0baca5305420fbc1fa8428822f029421a81170c9a192c35d8687078a153c136416d8ae616d412785f90d89016e16482c700b505a637b86f10d9a1acc2408551074903ce2da826d1b2a174a055c34300f102460018bfa801b0d6400640258122034c0798413081a284c1ac802501220fd405583f302d2138c355894e82d3095c0db8193082e05b410d40f3804a0574529829304ae05a406380f282d3009422e8025142602440ae825705e2008c1638062818f0b2417840ab8826103c042409194a60a84012815d07d20d74149825703ee037c1f98091041a08441fa83e101060bc411b82cb015612b427140ab8a560e82041c23305e1009652982930542095c0fb84291b2e024c01280df07520fbc1f683db02b2053c1728df5010a02ac0ba8199010608e452f8a6708e237c2055c2931bea0b9415080ab01072804041844f0aad02ae14f88f502d2067c35584e2804b294c15084291b2e0a7c01281ad141d009652982a1052607dc500802502b2053c17280c71bea00de1098556804b294c15084291b2e024c14f83a907de0fb401283590826104404280370311009652982a10852095c04983ed07de0ea41d983db1402365c1e6829f052607dc215835306ae0d8422485c910f203d40798001000e30f4164831b004a369c0558003146a28cc51789fb08ae127243cca53053e021443c8189940e062243cc353006f00dc62743cd94a60a7c1508ddb079a0db41f4842a90ef00d403145578b3616842ab89f114aa21e4440888301c621dc307887a9107227430788989103) (q (ReplayFast.packedGroup 6 0x4142a48b9f16ee0a4424c8c06868f0c0c2a781d305ea2ce461682f71842155c5678347184e0dcc2ddc53d0c5d155e17a8303001e2ce22a7c2f506062ce403681c900322f9a2a4c2f506062ce42368bc506b60d4c07d820f173d01b62a4806d0a6e140a036c3ab08da153c2a482f50b76155c3998bc500da2a741938343103d16ee2a483030a8e07522a7c2f706062934525854f03a9152623682f50a9216ec00d8bc48b7715242368a2902120eac17789ac8a9f30d40e7454985ea0c0c59c854905ee2d04192846d162228a41d582ef05ba1c94400834900f11526181854f168d0c0e6a7830300061522181c46d0606353c5e983ab0b76073451482ef05ba1d8407e8107175a2bbc5c145bb87560c0c6a7846d17a6265c51482ef138d16de3f78761082a0a0410b87da8b5301a439243a186b200243b0828b074220422b0cb2b1005152617a83031a9e309a272c7b304fa1eba181c3ab08da0c0c1a984e5066e2a72272c46d06060bd400a8bc48607152418182f506a615840284303860611b451482ef05ba13942d4454986f2152400145a988da09ec16e82ef1002133426d84c109ae20243cb880b101e25a437445498a920c0c192846d132e0bbc51482dd10020d641a980550a1636ea2a4c2f7190600845f64303860616a42a489970aad152623682f5178a16a40108549176516a61bc846d05ea16a40018bc48b530de400183030e66155c1a982f50ac334345f3806500262b3a2abc46d14520bbc16e880c86070bd417b853d0aae16a42b08303185916a623682f505ee2f341928bc48ac311b4077851f074a0bbc514855705ba13963b08a2905ee03f408384e50ac20c945778ba68ac30bd45778b9e8aaf147c29e846d01de0d6c1ac835305f60bd42b08bc5185a0e9451482ef05ba1ecc2ab88008ac300844d8846d01de147c1d282ef1452270416e880106b60d641a982fb0f66155e60a88c90976105416883c08a930d6c1a9849512f5147e1ad8d9088db11b4033851f0a9211b4035801514d5154639f875901121eba2a4c01b0a3f0bd4236851f00ce2ce228fc2f508da003c0358ace852f0d6414b446d88da152428f8c67168d147e2a4855118ce29ac28f896e8aa300542a482f518ce2ce228fc46d05ea0bdc28f862518420ca456745498a92003c17a801b159d153e17a87108a9325bc28fc0051791139617a82f716ee0c945be446d88da0d4c5d2449985f60bd417c8a3f1482069a20ac7610fde0a144084363882a0d8a245c22919a90fe600480f085cb13c4172429786da175c670421f843e0a5c49a860112650e4e2cd83f8852f181c30c893c843f24dc49c86031261081e1c9803909c9076e2dc8692835b0234221417984b6327208bc2a104a6310a08ac7d50c221f4a068c51f000e034205dc2430af205c410381ad0cea087c31c80ba818f15b42d340c5924a045c08a80c51186097c17782a3052a0a7c4ae88e71296251404484430cda1a141ab80c711ed045e13d82ef022b031446181331152054c08b817904f604546eb894a822b23dc05088e705020aec0718945124a32b428680871202093405e86350c9204520bcc117018a230c454815311ee0284473813303b625146568a37010e0a5c4a580e3091602f412681791201122e31b8645021d0a5e69d8cc883b7031446181331152239c0a988f7022e0a5c050825f03e6090c04480bd0c6a18dc33782051b7215244ac81db09150a5e05082a1052e25144a58243011202f431a86370d0a19bc24c4117818a230c454815311ee02840af895711ce04cc12f895d0a9625142a785510526252c15d80e3021a045c045895307b225422a8c8a911ce257406288c30266054c47b80a10a9625142ad80b08a9f09ec142894b058a0baa2a5c243011215d41458c9688fb15e40c8847c83b70bac62182b11282063464940c58a960fd40ed8945001a0fbc0628cad0851076e0ed8551120209042a7825f07de0bb41f1895104f6254c2bd82050a43189c33a41db8aa2240412083f512ae0b1c16482c5128223dc4a5818d07de0f8c290895112a636d42cc81da8aa30fd44ab825f07de134c26383e312a225644ad895305e20b1c16489410d0623da2a7c3ef12a2023c473454b82b222a22a1c0a31af5148605080a511860f8c4a9414389d6050a0bcc179124914361528216893b038c08a864d0c9619c43438499840a152c136448b89a6240223fc15f05dd04360868a268273149c23f804d02720b9c165859d010a340c03144458066122a086c68b0c8e0432221c24314750e2e3458647021f043c00b810c8683057c0bb4213811e022c3a0404d868204e4026852111aa0d646b98212870f1d5c3ae81710ed50d0609c83870682084c5a185c10a4e22821a0c2cb08fe0a8c24082f104be0e1c222838b0682110c1c6840086830d041ad8ce886830e340bb8340888b04e4222438782720e1c222c5271a5d04e60a982cb05e2096c114848108fe0a8c14a83fb0b3a015c09c85f7088a110424c842a8913331c00b8489160d12661c3804d00f2096c113808511b5122e2bc81711145122607c8af8827314842e185f1026203d41078007070e0134286807903a604e402244838b2e064402d448182b2317223fc4810b72170c177815f08fe10aa240c54105960bbc2fb815313fa07521decc0f09320ef223fc04d0a1a) (ReplayFast.packedGroup 6 0xcee103833b0f650d3e1288dd28677081c3cb811b003e142c406833b0606131c1e0433b840e046c3cb850d0fb6143c404857900de13ec17a859d0a5a0b542dc880b1aee11bc23d86c30de23604407857d181e079e34c86868237081c00f81e7023615042a742e590d217fc43342d185ea0bdc5fa82df1801079e103801f05a21e5a037c207003e01bc3cb81e705a31ea430a82d083cf007c103806f0f2e0b942cd879105ea15f419d87a50c12079c3d58a150c590cee037866685cb1e5c3d3861b05a315043d242cf8b360d920bec80f0606204c0be880c84e31844302886b0a162192037c06f040e007c1ad868304e20d3c1674271800a09c403142cf860606bc1b4427189f60d6c17a859d03d6150429886a50d0d06be18181af0c0a218428587c0835f219428587c480df01bc341411b86b60d4c26c84d30a2501be002806f0d2e0b3c031406f80de007c103811b06a6015400f835b06a60bec17a850b035e11f42db41af803e0bd45f881af101a14fc2d4804e835f007c17a82e3177206bc0338732835f007c30f853f03ce0e5c3e6411b800a073c33a837b0f661f0430e86050f7218ac3e2406f80de0b4417281b5067606bc0db8359000a0024031805f04e2046c03c433b86a631e2037c207003e320c19d81b5035e06dc24a84fb06b60d4c2a0851700de0e5223ec2df142a085e50b86da80df0d6c24a83530a2e085c0b784fb05ea0014031805f00de1a9423e86ab8d262fc41718bb888fb1f6c3e3880908fa202a352c4c902e631446ba469385be0b845da439585ea0014343806300be01e46778a1714420b7c2db433b836a06bc0db849506b60d4c17a800505ee0cec28980850a8e136c26c85c31446017c03c800500c60bd4677841505be285a103c39504b6081c621864b05dd1a0e1ad83530a8214c425e8512840f19141ca820706f60a5412d801f06b60d641a982f90d060bc411682cb0b92302c671468386b60d4c00285410a26134c24c819382be064a322c59f0b3a0f021bdc35b06a61464267851a840f0e5412d801f0c8a0bac17882a10546150433a84fb06b60d4c17a8517092a135425e837b03d608bc38689db0d0e06ec103855086f716741bd467586b60d4c26c84d30a2d191616382cb0a8205ca1cac6450cce1a0c3d586750c8a007c3d286070c021e7c3d3859b072a0b1c0b9439589f60bd417582f103d6057c1ca8687833628c2341c6750c8a0b2c17582a30f1d19d6322801f0456088c112825f03d61e9c17786670f4a180430c87ab0f3e11946bb46678a161e3a322c01f0a821ea43d2860d0bf6184c3d387ab0f3e097c3228c9c8c73199c31c87a88ccf1e9412d880c8c9b184430b88488c97001402f815300c519160af871a8c7318343d3463782be1cca231c4630bed18d62ce862d8b72303a313c35b02f2096c0b685348bdb208441185f91049045608a87c68bb317643d445df8fa21f4c30687d48ba7174c42e45d98f2e18443d345d390b6184440545c39002208430888228b830c0c43288610c0a20321b2c35b06a60d922d2c35b06a60be428b837b0b72302a2abc35906a60fbc1fa84248a9f049c43188610c22203224cc4991092212c30688468a931dcc3b784bb8c1a1dc224cc49910c6186443344998c26183c430446d9032208c309881e87f3209441185fb103d0f0e18188650c0a21821bfc7e10c161fb21bdc7c50f7e18043e0436585f61b6a181c3030c12186c4344347868e182430a886a868f21942ff8862861f00cc3a643039026180440742c380661d42093c1271022183440741278c36185443340ab8c36212202ec7350c1a1cda00fc01f08da0c0c02e871d00f2263c02e87b5003e0c0c23680ab0e39007e18181270012333c57982f50606007c59c41278012333c17a801b002e2dda036c25b02d9017603682fb05f20c0c09389d1139e069c1ac8353085610b417b8b4108da2c4402e82c316020f9423383b7168e2bcc19280f90ec50b0e03682fb05f20c0c09389d1139e069c1ac8353085a0d6c10783b485230d641a9842c833b0d641fc41278036017609384a500da0a4417a8303167229042368bc505ee308451f835b06b20d4c17c805d033a309c1b9862f009614dc1d5862d0dba14f434d86a9185a0c54626837f03d60f0c61584530a2611242f88c0a833b017403682910686002c002800914b10176191836500da0a4419182c30dba1aa43188653033a044417a8a4108da2f1417b8c21147e309c1b9832907562b3c02e875b061e36b41c1430f85ea290451f835305f6114c1d4405d800a016402e42c385ea0c0c0258b38833b049c036829108da0bd45e28359000a002438b80f10eaa2e7c0898c2b00c60674296852503c21dd43b782c30e1e1bcc1878763099212ec26287570ed616943b8430f86a60c8c22f83ab05ea290451f830308da0d6c1a98005184e01e429e8c2d03d6144c25e88da824f01b414882f5068e049c5cf82f508da2f1438b82f7184212642a48755022630ac00280630eda0c3c19183530a9e10f4293876919a61dbc1bd8c268a9f0bd41818b3906b60d64226852f0782114c29b8545185a309c68b8db28a930bdc02c80831b7d049e1ac800901e20bd4036829105ee308417c812b024e0f4c24cc76d06221d9a1a3c3ab00da0d1c148c2f506062ce4520846d178a28fc1ac835301f6))))) (q (q (q (ReplayFast.packedGroup 6 0x20c40242db85ea0bdc120857502e22f7c5f083291145085e2cd828b05aa072403784fb05ea085c0f581f118a61a1a10bc11b101a0a2c16a81c9008601bc0d0801f06b60d4c17a800505ee20442898613042e134440382c307ea2f7c02281a5158d0b5608d87b28517046c14587b2853b002c5de428b8516073c08d82d510220a74145806f09f6007c1ad8353000a05bc0bf88090a261144368865d061e1f1c39282db101e183c523880700620e346b4807885b70d6c16a8353053a05fc28984bf05b50c3e14e817f06b60b541a985130a4a0b6e08d829d02fe2024037816f09f6114436486d30dd2202a16ac29d0086046c03784fb003e143c2858809101a079429f82d50f8e05bc22886c90d9e1b4c34f86e9101614b40be8813098a181c4008807065a0fd40198742853b01bc0d081e7039e0a2e021811b00de007c1ad835305ea0bdc0e58541101a07943e3876105aa1f6c14e85131022085c14582c318010a761ac82f50012143c14e8cc310121fbc0b889de85ab007c1ad82fb03ee33c42a783030a1e167460a41af9242013a0a7c0e31725010e1ad83530086338c17a8a17142a0d92021c2f5142e285408d806f0342007c02181eb0a0e143c3d985a505de13440d787b480870bd450a8a1705f2302c17b8bf5023601bc00f814f008620441618547099612dc5fb880f0ba60ca42b4818f19490b0e408801f0a9e203425c86131016201c18883df1009010e17a806f034206bc5da8a17142a007c1ad835906a6002417780430a320e9414a8b1f01ea17245c782cb01f60bc43b7825f05861262021c06f03420bd40d7832305ee2fd41ad8359000a151c5fb8329155e010c022825d09023274288414f8236007c10b814f05aa14243da42d5803e046c17a8217029e285450b82f918160d6c1a98519103e0fe423682cb0586097c1f384ff05e1053e17a8a15142e0be46058491003e0d6c1ac835305f6002426884cd0a321264161886110c617e443282cb19020fec3fc87e705062fc40e68b1f0ede03d400b8b8f16c203ec0718095176a053c3c342c3803e0d6c1a982f505860bbc5da81cd041e2c7c5c780fb09761dca161c15f00b9085e400821709a2153a0d7c2f5064606bc6e08bf6835f0bd417b8bf5065206ba138c2170a9e134440f4217899a132c2e141af842e2aba08dc11b06b60d4c671801f05ea06bc17b8bf5023601bc16c81a1000a12545eb82710a8e13342658bf70b860ca4557865f003a2d82138c2f5035e046c16c806f0342007c002854f09a209c40228aaf04fa1854187881e84fb0b0c4114271803e046c16c85570a9d06be08d82d900de068400f82fb05ea0be400282df05c607a40d78bb904e209f424a8491175e32040d28a9305aa153c43184d10c2e01141fa884685ab1424155427d86b60d4c67142718a820d1a0d7c06f03d2046c27d801f035e0d1c13882e509ae12fc265827d05a30b44435860b10950b4630b85ff109909f6168815504f90b4639b85ff0e7109f616d82e3048e068417a800504fa1cdc435882310ba1e2c0ad8595031e1d440228033014225fc46c427d85b6091c0d082f5000a17fc39c882510be215c3c6815b0b2e063c2b8846f0ea6011423d803301421b0c4bf867a835f01bc0f4811b05b2068400f835b06b20d4c17d82f505f2001400485410a26153c43187330922134430b8c81103e211c3fc815502b61dbc07887870e9a011407180331505065632688670c3a212a08dc01f05ea046c0ca81f70b1209f41688c0f0b720b640d742718c0a09c43e242d1942e0b7c510427d83ee19140f5419580de068400f82f503ce06540f8827d05a207ac50a82e313ed0b4650b82e313f509f60d0821683e30bd419d81eb142e260c0d28a04832b01bc0d081e7003e0bd416a819503e22fc41718bb9042f00146464195803e0d6c1a982fb05ea0b7c10b411b8b360d6c1a982fb023607dc36d411b8afa166c03781a109f6007c17a80090236079c0ca83f107ee0d241a180990d0e07ac60781f10b720b7c1bf8b6104022f5a0cac06f0342079c08d801f0b360b4417a8005001206541fa8099008a09f40f881eb067728544c081a5140509f617a869305be37045fb8aaf16c22f5c19482010fb907c65f88abb034a2f6a0f3c00b092a06120cac4fb05ea07c208dc4fb05ea09f2037c4fb003e0bd4037811b0676079c0ca827d87ce0fac0f8cd750d0e0b3a0cac1f10b360b440ca879b09b21374263882f102a20b430f831110520f7c41341f18afa166c00581f703d6303c67885b9092a09f40f887ab0a1618243d2427d936619d20cac59b0b5a15f417a827d098e19d40ca82d5181e16e41e042d5942a0b7c50f4195832a13ec17a81eb03921a1c62981ba85a30bd417b8a2d03d60b4213ec59b05ea00243c982d50f3e0fd439e8099011a09f416f8b6085ab187c30587a50a4e1eaa13ec2f516d2276c0f5420784fa02345b441e78676046c03784fb003e0d6c1a981e7040e149c29682d50a2e138426f8d770a1a10c41b4824b0c3a186c4238c51087a1e1c41d80a50d6e0f9441743698862214c430885b0fd2187c2378579109211ec628843d0d921e2441e8c7507ca36ac418420783ce0cec103801f060615041ad83530a2e09c443041e78676046c103801f0a0e0f0c08d806f09f60bd417c859d05aa16e46bb81e71815) (q (ReplayFast.packedGroup 6 0x23c3f6437d85f60bd417c89dd06f903fe0e38043003e0bec17a82f90012203c1d28421106203fc3f4809b050e023c4ee89db04ad03fe00f81c70086203c1d28421106200fc1ac82fb05ea0be400481f7053603d43fd827f077a03fc3a7808b13ba095e0d38b6881ff16240fb835305f60bd417c82571a6e086c0d38d0d13d6277407f89bc877b00241de8096853716242df829b0bc90ef61d2835905ea002407a87fb04fe0ef45c980e30f120f0e0a886aa877b0a943e043a586b20d4c1cb88490b3a16e41d280850dc6303a1d4c19505ea11a43554395872a187c304884c81570e940558846874b187c30e8860872f0e5c426860510910e5e30e860b10d10e56432860b108d0dfe0d3819f11290dee36984aa86bb0c441ef883885b70014293805e840f0b8413041c780861d8400f8005038e081c3b8861d0c0a186c3b487750ede149c315420780861d840e3803f003e0bec17c859b040e1da430f860b0ede1dd404281a703b5081e0218761038e15f42cd82fb05ea0be4004842107ea025c3b2873b08d2119c44a81a7181e02c42df875d040e1d7a0e3c01f06b20d4c2158773085a18441f387708087071c2348042853b218443285f910c5087e301886080870a740e3803f06b20d4c0bb84270b0e17942dc821f00ce010a10fc35902ee0a7401f8353084e161c2f285b918ce010e14e8043007e007c16d81d5043d0b6e14e80430532097c175429d838e007c1ae829d05460d641a9817702be10b41f3805c82ef0d640bb429d853a071c0048cb5053a071c1ae801f06b20d4c17d82f505f20dec16d842706760fbc2cd855106fb276c0d3437b838e0d7400f87c30c260b6c3dc429d838e0a741ae804306b20024150829301ea0dec0fb801f06a60bec17a80a10eb2166c1078df086f70a8400f800901421f0c30980cf0f720da61f3809686bb010c3df81c700860a8c1ac83530c6e10aa19dc7b90c321f02196c34308bd089e1f3842c838f010c16c803f003e0d6417a800905de089c14f8295054603d414c82f104be096c12e85490c7202542448c67038e0cb419d853b17862e7407c8b748677002404a82f50e9a1f9c0448b5b034a0194539432d976a2e3c07c8b6085330d6c14c422780860d6c11382f105330b1c340422785de010c00f822b0446097c17380a18f861f0430687be8087089c4828043044e319c24582ef0532007c00280a105e20b240f040a1854604e408d8009052a0d6407a829f04f60014112823d04ba028403182d588ba04c2050c05905aa0cb42fc87fd0f161fac3a88773057a0284044813509390cb6004835901ea1dc43fd8789052e1d3a16ac00906b203d43ff87750ea61e3414bc0e3026a0102113c29900860bd400f835900120bbc113816d04ba094c16a8295054603d404a84890ee61dc42fc877502720a5a16ac043044e05b4115829905de021400f87c105ce1f0c2fc82d485cf0bec17c81a6844f010c01f829905de021417d82f9000a017c03182c905e208ac113825b05ce1f0419681a70f850cb6042801f000a183c3dc838d11b601e2173c22b010a0d6c1ac800b052a0a8c09c85c9077a074a14cc04304be05b425f8c9d1b7d010e1968c6705320b9c25f825f0b3602141ad8359027214d4621829505461724021432d85ce00fc14c81d50016132c26c8c7c85cf0a642cd82e7097e097c66f830f988636fa173c08506a60bec38e815f07510b6e0af871c85330a6400f864b00de1f043dc860305ab149c3e2429d86a6015214cc299007e349c0ea429982660a7c14a82a30532057c0ab815d0e6a1c5c39b87230e421c5438c824507950a661ac82a302ed0a5e17a80090e6a1cdc38b85f909121ce404a828b84ba327210bc4411929083e234848883e3002404a83e90135064e483878e82fb0ab416282f0807f150401f4173920a01e208dc11b02e621342fc884a82e7180c307886a8237219c43485fd109101be0028192808716ac607403f823613ec1ad835305ea010c289803f04be1344037822d0d0e3704178406f86b60d4c0218513092200fc08d859b0a320bec60781731be20a7c1fa806e82e7097c1ad835919be1444175406f84be0d6c1ac82950b923274099815f02ae1cdc39087150e2e07c438c403f86b60d4c02185130922125408d801f05f212640be803f00de147c605406f841e05ca01fc11b00de068427d82f5000a08b4343833b05e201dc0ae803e841f0d6c1a98519052a0a7c00f849906b2172416582f1026605740af815700ba218c3f3874d0ede1e1c0f8c0a10a9505f61ad83530a32046c00f82f5001208ac111825d04a6303c0b981cd05ce083c04a84890a9105ce14b82ee8087007c0b9817d008608ac11185a48087046c021806f0f7e007c0f287c10f5a1c7430c816d02be1ee20bec35b06a605cc28b806f03420a7408d8043000a097c25c84d10f7e07943d6871d1966310c240804503e105ce08d82a300de06842878c0306b60d4c17d821702e605f4621421780de06842878c0302360a8c1ad835305f60b2c175817d84461b6a08dc043023601bc0d0801f05aa085c0be8541101a153c0f2850f06fa1f1a10bc28b05aa072413d811b00de13ec00f82f70b36085c042850b0a12151c26b84bf10222024400880b031e11bc16d857108f61f6c364829906ba1b4c34287ef0ec212a41ab83110ef6) (ReplayFast.packedGroup 6 0x148c10a82ff0f9e1e84427874b107206bc3fb42158f961e6c4168747104e1fcc0d7c1e30b2e00cc05181ae838f0fc426c81c7103d084e412885705fe20d2107c01f0c2e0bdc16881270f9a020c41b84d9003e049c3cf8247031a078c25f84cb09ae21144218819041e0c441f783510e921b6432e8b44835f07d415a413787e2207a08cc7bb05fe1eda080c78505fe1dfa05ec81d09861e62049c01f0c221dc2043c01f0c2e184416c80090202021c05e854f032a03fc0b48093012a1d3c04b81af049204fc3fd81f505660f542918527107a174c4af82148127007c30b80bd032a03fc0b48087051218440a88789026e095c15b809307b61fa4109883d047e28ec3fd80a50cda325432484310231095e09b80870512002404d81af0ff60acc071810c817b02f41f783f507ee083c40c40bd810e007c17d82f90012312404b83e707d60f6416881270e92336c41b8c81097e092409f879f0b32028c3fa8845031e02f40fa82b318b1085608a80a303223242109c087051200243f48095047e28ec336868506ae1e240a8c2d702a22732081c2d7188d0406081814f0522007c0ca80ff02d2184416c803f05ee0404234846707d20f94449874f0b8604fc1928b56841f00fc00f81271052132c0e8c2ff1085071e01f84d309b2056e42882ff105d040e0a7801f0c22005c080c01f032a0b642a7803f06b20d4c17a82f7085a11a423383e907ca1d3c2e1813f195e01442a088d6816f084c3ef80890e8d00fe05b803f029d010e1688813102217f4403403f842a083c0ad80b70b36071c021803f003e0d641a982fb05ea002c17c80090afa040c12b8275181e069c2df80f50202015413f84d90996074213fc3951026181c4064275810a0e541d24103816e166c17d82f505f211a41bf8469084202dc1fa857d042a083c0e38043007e007c1ac82f5001217942df80f502061aac45d410396d22d3407e8b528203040c00b8b2702022be2081cb69169a040c5754257842a083c0ad80b70b36071c021801f06b20d4c17d82f505f2109c40387e107de0e541438749010a022412b4215841e02dc0048214844f00241fa8368841f083c05b858303ee166c1ac835305f60be400481a70162096404b83f5084d0856632809a82b7083c05b81c7007e007c1ac835305ea15f431a81f7045a021451c8d771212117443a89db084e14ec1f7815a841f053c05b415b8fce02243a6414f86b20d4c113842a824f049c431861f1095049e30a8617108d043e2c4863481cb0e5c34a40b78086007c06f814f101e20442fc860f1026201c0b48c45038e010c0a7801f01be2044407860f100e17e44098169007e0bd42a780b70b9a1744093835906a60bdc3f7810f0ef6020c2a28523100a202c216815b05ea0bdc5c98c01009e039418883130429056e0e3804301be0aa40a78811003e203c2fc8813007e0bd42a780b70ba21734307880702d2043c3bd82d7088217dc2aa8353076e11a40ad81311a1a0a6a087c7ef06b20d4c071826d0d1610b4323810f026a0fa43a1414f803e010c06f854f010a071c1ac8353032a03fc2ce8169041e0144622814f055209fc2f98274829f065417a814f02aa1aaa13fc01f01be03fc0ca8169041e0d4c62280430a9e014429383590552343413f85550be223040aa8131085a0edc14dc229043509fe02182a9003e153c2ce808506b20d4c13acc0f0423163c216420f803e037c0ca80ff02d2311410880df00860aa41074211838e007c06f819501fe05a4021803f02b606bc10782ab041a074a107c01f01be0ea20a7c2f5041e18443fd814f0f11083e17a87fd029e1e2a0d7c2fb05f209d41088c8082d30d6400480f5042e03c207fc2e50c22181443540df838e00fc00f835905ea002407f827f03ee162414d80f50c6a037c0b48605072e1ffc10781f70b1218d41a982f500aa0144152814f0d5605543c6416983ee162431a8043003e0d4c4098603100e06bc02a850d054a1e5c10e824f084205bc0bf88031012031c2b68168835f010c00f81f70b1218d44098603100e00240e38359007e0a6c07a815b85ea083a06fc03f0536071c021801f03ee162431a830300120d6407a85cb05ea0b8440987ef101a180c05b88070842025c06f82a50f65037e403880d06a60bd417b837d00a2056c1c681af07422e645c7837301be31da1d0c2f505ee03941d08c0106e613ac68d43a181fa275a1bec2f506fa0e845088b0701fa2be21d0c15b0e490df617a8b93164e038c07d877b02a22ee2170c1f70b1218d4004835901ea0bd430283970ffe108404b82e1029e0f0c3c642e183ee162431a82a50f8909fe00486b504fd0a062ce85b9010a303a13fc04304fe1f6c00f803f0086071c1d282f505c2204c30188070842200c047837d16d20a041d087ee874b0bd40428a39101a14ec43a42e18b7216741ac835305f60bd417c8009034e303c2c38803084e023c6288b6901e20a0413a87ee84ff007c17d861d0c0a186c13f8421072e211c2ce85b9010a0ed213fc1c7003e0d641a982f5084e0f2c1d28b6905c20a1c13f8b530fda1f641fcc46119290e961ac82f500120e9462880f104ea0fe40a787d9011e1fca0a7c27f029d0fe63bc808f0efd0f2e1ac8353084e0bec17a82f9001217841be83a50b3a314464081a701e202144f483bd8f0e038c3fc43a5906a))) (q (ReplayFast.packedGroup 6 0x21c0788813100e0fe400f805b0c1e021c078880702820554392414181e204cc07fc0870ef61fbc2da8761082a0652078c01f00b6183c006800b000a0024078811b093209cc09c87b881e3007c30780ff06b200240ab815f02ba03c438c87390e2a050402087228283007c306873303ea16d414282bb04da1a2448185230a4e1cc40c8871e81ff1da40af871680b7021c407805b02ed010e22180890ee101061658678801b021c00f85e70086046c07f829d028217e4407800d0082016e0af87348083007c2fc804105de0a543e04041803e17e43f485b10b2a0d6400487fb057a1dc407a80410f4e130c313404189160a0c2ba81f30482075c3e9818d00b60bc4164878904da038c34480410ce219f409a83c5014a1d3c41883db1079016e0f9822504ba1d3c0448a3b0cda016c0e38c9283af090414181f3058e14940b6885b04ba063c3a78089147619b43428c9304da071e0518789107a10fc098400d8086021c00f81410bf2203c2f3811b04a6075c102801f0bf21fec3b882f109160b2400687890e9e04d40e3420584a60b1414982ec83af007c2fc8359001204cc0ab878901e21dc40e387fb058a0a4c17941c78b620a140cac26d01c60e2a0a0c2910bce007c02180ff053a021404388110282163c079811b04a6065417840f386b60d6411b82c501e506560af87368283010c43380871022007c2f380ff053a046c3f582450ade050412d84c310ba133c42a8dd30dde1bc4369866f1b161f54163841914d209ec3a8820501121dca0a0c7a900861fac0438811003e179c0a087a910aa05c4433856f048a046c6e986f10cde080c39b827b08fd05060a088330086219c3f5856f048a007c2f380ff053a046c25b84cd10ba17b40c783d50b4e20fc377831106f5050602188670fd615bc122801f0bce03fc14e811b007e065442e85a70dde1b4c0e387a9031e075c26685ed0282078e19384aa83af1ea443382450ade169c378866f10aa138c0b883f3112e1d420e3c01f0086179c07f829d007e133c26d885505fe17b20cac043003e179c07f829d007e12dc0ca41af82be0bc20cac85505fe130441141418086219c2b781990de219bc37b865b048a021c408801f0bce03fc14e811b06a614740b787c30a120504102827b03ae11fc0284141811e1dca07fc6010bf6219a021c5e7003e010c07f814107ce065409b81af0fd600fc1ef83f107ea20fc411875105fe090c42a84d309721ea40d6885c826f0f9c0fb8136835f007c2fd80ff02820f9c0ca803f0fce0f7c1f883f51076207c3a6815b0486134c25c87a510b206b60198311017d065641985fb105d05060a085fb0bfa211a0a0c8630c0e212a07fc4d7099603fc42a85e7007e0d6400282f710460bfc4198141097e13641f783d9109621743d4804504fa20fc224843306222b4a07fc4cb010a010c2f3801f0bfa03fc42183e7026e0fd426587e307e2206c1f3882b000a002417b874b0132023425f84d9109e01143d0803306ba29d207fc4d7003e17f42f3859506b2001417b80ff024e050441483ef07b21d2426c8837089212fc3cf804501462114019824d0622063c254898515a61b642f4863e8283021402185e707ce04dc1fa83e70fbe05040b8819482830f9c1ef8827099605040cac4d90f3505063a3800b000a0bdc0d08033030a01145518311097e20b2093c81907ce205207fc01f0bfa0214021825f0bce00fc1d182ff103212fc26c881d0f3204dc3ee80ff07be205a07fc1710482007c2fe803f05fe20642b885b10732049c31480ff04061d1413d88aa826f166c1ad835900120fd42c18c0f0b920a4c04b80b0824f11bc2ca86d90aa6362c0f981f50f921f743f88293188503fe314863b035a150c13d813305dd010e2f38087007e007c40880430bf60f9c40688030127132c1f8880905fe2002043c03f003e0b6404385e70bfe010c07f834707e20f9c265882310660bfc42a4087810e21ac00f809305b2219c125812710aa15ac4b2854f0a4e148c08a8d8b0ba5049e093801f05b2024c043886b0a4e153a093c01f05b2024c043854f096e174c0ca88670496049c09b85d90282170c01f811503c606bc0d5865d0df6195c36984a70a9a169a0d7c2f706560c9c39b838d17fd05062a7818f031a174c2928114826f007c267854e824f024c00f82d9099a153a049c08710d6007c17d82f90126134c2bf84b909961ea4640885d024e218c12381e9031e1ff42cb83df07ea07d4159883f0ea2028c649865703560fc413e4093810e00fc00f8855012604dc0934093810e215401f8093109604de1f8882305fe0f9c4194093810e21ac25f885d10aa00fc17d82f909b2135c3d4882305fe20cc1f785810ea232040a087fd031e165c15981f507de1d44124803307b220fc0518c590181021e00f81af010e0b442938126810f06bc0438093007e0f9c0e3813707e2149c1094137838e007c30a803f02b604da0e3c01f0c2a0b6417d82f909a615fc25c83f509960d1c41787a50e9a21641ef8c81048e165c0c7883b0ff20e6405181f50566088435f83c7062209c20d7c0870126007c30a803f1182083c1f381c7035e0d1c1f884cb042506be00f8615007e0d6c1ef8217020616bc1fa83f1035e12e42658530835f06bc40f8799102a206c40b87f10a4615cc1cc81f5042b0b4c40e41af82b6) (q (ReplayFast.packedGroup 6 0x1361b08690805b077c01640258b960092021c0570259010639b802582ee02fc1f9802500b6003402080430ea61f141778111052a06743ba82970ffd010e02081110086009402d82ef013e013414a819d0e2a1c8c14b8716813f027c3e0802500b6010c2938c9d04a605e411e8569004a016c177827b017e010c26084cd0b4e1eec37786f10da619bc06287a31b161e42062c9070dd2080c3f24041808205a405f8043013e009402d800d10d21e3416482ef05e209ec12d82530f561fb42668ca102e2215a02ec5cf00050106012805b001a01043c682c909160b52020c0250086010402d8c9d05de094c156813905b5010e0708025003e027c05f805b10c203142ef82ef008600c407880a100ba07341c4807881e302fc04f803f003e01741c48002818b027c012801f001a0314165805b05e2094c3f4825d0e9e0bbc13d886101420a543b887fb011216d4221866d0d0a09b43c4805900b902fe04f802500b60034043801f017e031416580f110420bc412d825d0c721d3c019804306aa1f4a021c09f004a007c00680c50596016c17882530fd209743a7808704b618e411e82ef04f621840f2818d03561964337804281e302fc070c01f0c1a0094006809f018a0b2c02d82ef05e209ec12e82530e9a1f9c6c086f10cde15240448442818b21a43068864817f027c012805b001a00fc04280bf04b605e4261816d05e221a442f87d705920b1407985930ad206443c687ff099e084c2c787ed048a250c07840bf813e009402d80bf018a03843d38569193a0bbc11e825d04a609ec39e87930b4e1bc4337844301121d5a070c0e10e4e04e43da40e1851603843a7824d006612dc42d818f193a0bbc129827b0fd215d445187c102de01342848c6703a5038600280450ad2093c64e82ef04a603842d386f10cde03fc09c838d02e503fe13d87210886022438b40e18e7e013438a40c5817e027c012805b001a21a43d58569049e03143f680e10fae05b4177825d04f61d4c2d386f10cde110c044877481c3003405f809f0f5621a42b4802500b600fc0c680e104ba0bc4127859305920b143c687ff07c221040cc80a50bde1bea070c005008a1ce43e2838d00f2142446b40c5810a009402d82530b1a03fa05fc085013e009402d800d007e007c05f88690426215c2f687ab018a05b43eb80e10fda163c07fc0f305e103860b880e101e30fa43a940e1869e00cc52440c590ae21a43d5825d04a61d4c3f6834f006605c437b84e30cb6149452387d6817f0014012805b013e327412e8045007e02fc09c838d00f2146c46b40bf85de09ec64e82530e6a1c6c39788bd0e41027e0bb83f102ee0f9c012800d007e027c09b80c5042620d43f684d309720f7c1fa87ab10be21043a982410359027e02d8cd90049024e397872705fe1ca2041c1d1105100960068087007e007c17d82f91026027c3ed80250106201c309880d099612fc0a0880910161d0c121809305fe200c2c08c8109b21fbc3cb8283031e1112049c087004a020c1ac835310020fac2124083804a021c04f87db0736021c04183df100a0f9c401803f05fe202426982c30f2e0fd41208743006602fa041c3e71006024c01f4025810e027c3ed857503e60034409801f05ee153c407860f048a201c0788c950fde0a0c012880501060f843bd83d50e86200c2918ccb0a4e174c33684830229009600f8087001a204c04f87db0aea153c40782450c1e201c0788c950fde0a0c2da813101fe054429380e1022a0ae40128cd681ff04c4043880f003e0034409809f0fb615d42a782450c1e201c0788c950fde0a0c07f85c3007e1dec1f4880305fe202425b85d306221bac33b85a68263007c043800d1026027c3ed8575101e0914307880701e232543f7828301fe170c01f874318d2200c3ed82f708ce0edc3b082a901122dac192804e81ff0f7440283f307ca1d0c401808d0a42332a078c087003e203c3078807013e1f6c122857503e600344098431087a1104402877b014a03fc3f7828301e21d0c09885c3029e1b1c09a414f810e203c12286b90cde332c09ac3e5100504c6043880f02621afc37c8d808263021c052801f0a9e003440983c90622148c40540ff814a021c4078593003e153c006881305f60be464085270a4604542e982bf032219fc11086d70d7e1b9c36388090b16200a078c087001a204c00f880f0c1e201c21e880508821dec0528431013e1f6c12283e90d6e200a04fc00d010e204c2ce801f05f60be40fb80f1101e183c4038761029e303c64085af0fde10540ab8805013e10c4220877b01fe09b405281350d121d0c35d83e90d8e200a04fc08705f20bec0068813029e32043f781f500b603c44078569003e183c40384150b3a07dc60785af02d2164c2a7803f032a1dec16b81510a4e148c098874305b604542e9809f04a20e3415c81910c7e1c242ea81c789f6000a0cac2f905f600340438813029e3204078880f003e183c403876106b20d4c08880ff026a1d0c1f4842c82af0be417d800d010e204c0a78c8101e2203c00f860f100e1d8417b808307c21dec07f81350e85053e1ac8353042103c6043801f01e2201c309880d09ae2004043803f06b20d4c265880905fe200c1f3842a8283132c404803f07de200c17f83f7100102ee01980ba81e30f9c148405b829e007c02d860f001a) (ReplayFast.packedGroup 6 0x214062810f808204e407bc0250f8502fe0478025008204e405f87c281c701041ac82530682327205fc041011e04e4042808b026e0462047c0850116021c2938635026e03142b380510ac2092c047882b0f96148c41681910739023e04580f70496159c17f808f0b4e1bc433780bf01c503de2c4810f05fe03dc3ef410f811e03de14380e38eca0bfc3b540c58b0a18d2049c085021d022e06280850126022c07180f7021f053c04340f78116024c4008819032e2082071c80110322094305801e818b024c400808b1032066440f409381162064020835300160014004810f018a0b2c240801f024e0e3c40f809303f2088c43a87f105e214fc0a980f713de1df40718a58824f021431a85870afa100a062c10f0116206441280c5003e180c410825f097e0c3c15187b4818b209404588190282207a049c635003e15f430c88208117022c40f80c51042024c41280f38c02007a049c08b103e024c06288210082007c30d880102be05e2062c08b08a603cc412802507ce049c41183f5018903ce04984c7103a165c131808b103e0104012882307ea1d1400f84d307be182440d88171002028c0af806d01e60bc43e487dd056206446c581f3089d024e049810f804a208a049c0931042022c40f845300820d6c1fa801f07ce049c06288250c1220040af825f02da14ca062c01f0e8a15f440f83530c6a07dc116887509da1f746bb853f011a0cb44f040938116168c273808b103e010400f80250c3618044118801104a16140af82cb0c6a088c178408b812603144108041003e0094411808b0f6a138c29188250c0a2004151847e818b1e6422984cb07be049c40d88170aee0e6401288230b36021417d82f90afa15942df87f103ea16bc265881b097e085205ec041071a0d4c0af82ef00f2015615180548127024c26c88208127130c02080251046022c40d80931002057c31340938ad6007c0d080bd049618142d388250dde149c3698d8b0f91022e020838d0a0e000a028c09310610106028815d018a022c3948051010a01042c3863502ee05d400f40c587ce04d2049c82105fe214a045c3a3007e022c0ae80c507ea043c04940c58116057406283df0276043c1d18177007e007c397821305fe1814410413b82ba010417c82f70b7232fa087c177003e052c02880410b0a05c2062c08b074601440ae813507fd022e0bb815d07e20f741f9808b0492092c3a7408b8082022c06285850e5d03160bb8051003e031430284cd10a503160288085008218d42668856811f16142c487e281170314045808f011a1cea045c0c5021e1d3c0458770821f05dc00f86050276014404280410e82043c3a9413b81161c5a062c051010a010406287350276063431a413b803e05dc3028738818b1cd42bb81770b4e1bc433786b31b720a1c062876680a3007c0ae8051008200240e887250e661c840d5861b18a21cd438c83e70afa0fd439486350e2a0264116808d027635dc23289d482f705ec0c041d1808207dc2c48635035506b61888ad08357007c02887250e66182439c41a983ee16242b2419d8b36176a0ccc61f003d065e30e801e832b2024305885682bb057400f417385f60bd428384a282bb01440b9872502ba1cb2055c0ab100e203c30c880c82e701042be81730e59031e0638395100d06362c4872082ef0144392417380a21c94020861f0c161ccc0b8c2810e71057630e87348263000c59940df900a10cc409405782621eaa028c0df0082015c394835300a20d6c17d800b000a0024210827302ba08dc11686db03aa1c720aec0df0082015c3948587003e0bac111825f0c6a1cd4301873881bf037c0204157845608dc174415182a2181c300884882a3087c423414f8afa18d20a0c607003d04de2c38634822f0c9c56c40f3844e32b2037c6010c32213202bc06f00820bec00582f9000a002400f80570b3a16e4165811704e604dc39980f30c3215942be8734826f01042dc859d05f60be404285230aca1cc42c2857d0b121cbc39a87210dd223846c041178082015c62887191b0e1cac05282cb1aee10c42dc859d00de0bec17c80f30aca15f40cb873481e7010411182eb01bf0a8c38e4057807e007c1d1835b0e72037c39680570e66180439a83f10126016e25c852e80af0e8c06f872d007e01bc02082fb05ea04d439a824f00b6161428384a3099a12dc0b787270e62015c0c786ef0dee1b4c32d81e30351016e1d180df0e5a00fc397809301e61c7c02d8d8b09821cc202dc3a3026a1cd402086d30dde016c38e8715054622aa079c3a3026a1cd4037856d034201041638117022a1c840798715112e327c2774135807e132c1f8809281bf00fc00f86030c0e1cd439984cb09ae024a037c71b0082037c04284c309b2189c00f873500de04d431a406f8e72180c037872c81bf1c6c1d1804106b604dc29784c7097a132404980de826f0a6412d8041000a35dc55f82f0826b01042c48585098632c4293827b05461ef43d787ad0eb21eec1228191017e14143734131826210dc3bb4131886210cc057879c825b32ac006411582ba317207fc003163d03ce38d872102e21cba078c2fb05f207dc4ca40af85f20bdc05783d2810f021c0128810801b0094006886a81c310d442040c788a609fa062c56d074d02fe2bd83c4813f163c12c405b84a2031a02bc56d0331)))) (q (q (ReplayFast.packedGroup 6 0x2404a80850eca1d743b7873b07a202344f04051814201dc01c80050132007c02885c107e60f940f884db099a02dc02b80a38a16000a02bc2a70016061402b819316b102860fc805d05f60be413c8277046e069a02ec3590012001402e8cc28133166c2be8c0e80ef000c2f1847f0081018e17d82f508e9015e27287b0807b0214173403980060014020835b06a600e401e84d509b6145c02b859d06c9015e27d8223045e066c4c581bb0396003c4e14039800a015c1a4800507da13ec09b819b0b3a16e408a81e7007221d417d82f90b0e32044c5806307d606943ca87930e7a1e9c1218477070d015e002805707ee0fcc2a08041003e02ac165848080c713ec062850f10ea066c4c581a50f1d015e27d859d0b720454004809900ae0314287819b13c21edc3d7808d0e7d015e2ce84fb06b60d4c17d805703361b6a02bc59d0b72045402b81930a16002404c835b05f630542f18223045a21d44f0801f009e0bac10082df0fb5015e2ce85b9022a079c27d835b06a60bec36d803983362822002c0a1000a11a40314005806e15f42cd80a7181e16fc17b808b000a18940318041007201dc02b80c702a603841ec8a0a80af022c17b80770c4a018c01b804109b2132c25f805702a603841ec8101042610dc041405780ae058c1f180e080af04cc020814d015e015c3a488370fea21143cf884d006609342cc80a3018207d415e818f18b1015e17b845500ae037c30587531082217c01981ac807300dc045804106b2070422683d902a6031c2658038800b00dc00280bd008a13641ad8cbc817b036403140a780c600dc04582f7026a0364042835b000a32f402240a1806e023c2be80630116010417b863500d604d201cc08300721582047c08706b2018c1a0804080ef01dc192832b15a501de08b8c2e80c7018c001406d811615840ad86090425018e031805989f6007c1ac887500b2066c4d28de513de0b8c3b080fd01f6013c4cb89c280c700dc1678037001a336404340398c16084a01bc08f0082001400f80390b8201bc0af803700da096c0d782c900c500de047801f00721704037804102be016401b801f00de01042e0815f001a1944177858505f60bd400582a3054207ac6444059844608b41784039806e023c00685070072000a028c7750ee218143b04039806e023c0068585099e05cc042801f00820e340728059045608dc17582a30542376201bc03906a6023c02880a7071e021402080a100ee007c02c80e5045600da050c03900a2023c1a980a1071e029e210800c814300e40478041001602141c6801f001a039402c859f045608dc11c84e305d606ec15182a1030d0166047801f01ca003402082fb05f2029c0d382ef02b2100201cc08f0072016402a403980720284047804106b603cc0af80bd09ce01b429940f380720104079815901eb010403c89a105dd03ce22384010142023c053c01f014a01be0a8886900de2192052c04106b20bec17c82f7010a069c1778153089a0f4c114823505d500e602880a10072108407980408073023c02c803900ab039400f403980b20284028858705f60be401c85650b7e023c020835906a6002405283db02b2097422480f5014e05b40fe805505dd029602c80a105f60be401c808f06b2001417b80450802069c5d18235059211341e9405980a21084050403980a20284047804106b6021427380390a661084118808f06b20be417b80a500b20102079c59f10fe111a070c0f3109a03843c640f381e61e0c219878081e710dc21c8836814b11344da40a1811e0032028c08b0142023c10980510082007c3018083071a150400140a180a2022c047821301e6056a047c1190142023c0528041010e040c16581ae826b25dc3114119811e029405f4103810e096c27340f1808206bc04340a581e2108400f80a50142023c045815b0c360142078c0a505b2023c055801e814b16742dc81150142023c04580f1014a1f8c17f87df0842040c00f411585f60be40d441038fce18643f040f18142023c020835b06a62184028880f026e0b2c1118875003e14ec0d782eb071e0a8c28b841e814b16e4050808f0116029409b815b0ac20b2c00f8619010617ac08a83fe814b091443a822d04460284047804106b60d4c00f80a505d60a8c0d78517071e107c29d87be8143023c2ce8041014216e406280f1044608b408c81030fce091409a880d05d6120413d874d08e21dba09ac0a1018a023c2dc822d06a604d4231838e826b0b640628875045a16e400f85f701560b8c23289a482070464081861b003d040e081808f02320284062859d0b7203c43ed8245003e029611685b9015617dc628843d08621dec40280a50d6e10844014103814203141168223011e01040d78103003d046605080c510ea08b4111808f0082218400f8119101e06bc08141198b0a0bec17a81e90f4e05ec3e0410390ea14ec1a9838f083e143c19d40a1811e028408c80870082057c012886705de0094020815f059607fc1ad835304f6049c28c813b1686040c09a878a82770bd42af8dd9036a0bc209ac24506b60bec218843d107e029465086b702de20cc2c58188824f0094020815f05960a54240848b0ee605a43fe8751052e272c3c54119811e02fe24c801e814300943f5808704a60b2c0478041003e12640af82ed053e0282047c08f017e) (q (ReplayFast.packedGroup 6 0xb8c0a281ef03b206846978c7f0222052427e80b50912289413380da817f103422e803f1a320dcc0098a61017e2c7c0468d8f0d5e1ac467b865516720b8c0a281d9129e04440958489028d030601b80ef003e2cdc01fc3671a99007e1b684f10a8201dc6c8801e806f01440778021163626bc1b684f10a8200da00fc03f1322007a05fc45b167102be58a83670dbe33b452e801115c902b61008946814b2b2c55d8a83018a0292055c0150132014407780ab017e02b40778051015602fc1b783731aae004c060845701a2031c29e8d8f015e03863548cdd01bf104c1b78d3f0082260c27b84f918ee0ed46e540af88ae355c6c78dc3015d034619b8a72818f355c0528a170185030651a80c3159502b66ab83b7075a0dcc00980ad0182115c20380c718be363a063c1bf0149031622b8d8f1a6219aa060c1bf159502fe22e836f00c613dc2068d1909f202ea05ec05716ed02ae02880ef1aae281405e8be301562d6c0618011154102ae1b983b7037e0eb45508b8d17ae02ac6bc40bd9aae28141b78063000a13dc05dc3b5005502ce46b8c668157101c62f409981de02cc05580b712ea1b7c1a480988157004c05540b781de02c2055c0ef1aae02cc0558a0500b102ce0778379000602c627885411b220162057c36f066e2a0a056c1bf150502ae6ab8be48153115c0754095812a081c1d540a786de018a052cd57155d028e67d8d428143000c5f1409f80062e3204cca3d1abd025e2cb85990629025616e8972811b008c1a4865f19e606c407780b30119024e0ec8144811f1504278836d186a00de01e803f090a007e2f18512802b007c36f801f124600dc00a80191519023668f806e800b00141b1408b800a1042044c005082d021e0028338810b00141194083800a02b203bc00518c501d6002887080e700146f64063800a35ca020c00506bd00de00a806314b61b7c00fc01500c600dc0288a93003e00dc020805100322eba037c0ef06f2344c697406d8cc2337463b8d1716a236240ee810c803f008c2b1801e80a313ec4d8404180c600dc1bc81c7160d00de1bc8041002a00dc028806d0bc6006c00c8017175e2d4c0e4820d01a205f4157406d80362a4a028c03700c62c3c031800509e2269c077854106da178c20e8512806f01440368bc313f600da036c01b00a2018c5878063134e00da032c0230ac500fe002854106da318c137803e80a3018c0e7805100c60de4020806500322c1a032c01b06da03bc4d385410772121401e406380c61b8400a8065152a0dcc031896101de25c40368a9b151e14f41c086a919ba14f44be8c5a80db00141b5807280c7319c00a80ef06f201944b88a9300b2000a02ec005149e0d9c1848307091e0b041d74059800a13c41b88c630a8221c401e826f095a221c05483c080af14e42e88345051d00e61b78c6c802b00e400a800f1609005600a80391362355c5da4039807214f400a81ec8073004c01c800f002a015c02c89231605016e48283bf114a2e0202cc039002a355c02bc373065226c45e189f913ea35e434e86a90d4e3374330869b09d631dc62d8b9500ab321c18b85b30ae211bc0de403f839e190200ac013002a00fc00780111606127c5714051975e006c5814015982200546418bae8083000c5e1403f801e0054583403d800a13c41b6841d182900e601c8013176100e64918bbf136227fc01bc0ef186900966a98c5a803f2c1c00b8b52801b1a346c9400b865231ca004c5a10725001601f8005010e00940058009000a007c433800d07d600141a9838f011d003600280090b02097c2cd8041010a303c006812d0b8a04e407182ac803f168c002800b006e007c087811a806f168c01e800b80120f9c1f280368013001402080090072057c00580f6807b001405f4039807a001401c80be807b0014004825f059603c421440398012010409c8025000a1f0a005c12705dd00260068005800a00241a1803680130144002804106b20bec00582f90b3615f4004825f007a0154042838d09b2132c0d380a505d60bbc02b844908d60b2403a815903aa0614070855100722d7202ac503000900f60cf86348013001400480930a050026002804106b6007c00480c707120f9c02a40098012166c01e400980a2007c0ed800508ce031c1a184cb01160024180819480af00141ac846b01610026002805103b6007c1a1808b018e132c26c879f0106210c1f7809f0e921f843b48009011202ea028c005008201441c480370b360d94002804100a20e2401b83e7003e0e341ad8223045a1a640d78d7700ab016c03640518346001201cc16f00c628dc0c94005800a000a004c7690e9204fc403400580aa001400480510072007c072834901e9015600284d70012015402c82ce80ab014401c806f003d00260288a0b00a200e4002804106b60d641a982fb001600242ac83eb07ae112402a8153195a038400f806f010a136c26681850006142c36d819314190156028803900a90146028800500ae0a941f283f30012017404b821880bb007c028800507e2015c01c82530146170202bc051001200141f983e5012e32b401c800b003e0fc42e08057099a136c0c140578b1207dc17d82f9043a086c11581a680a301442eb800280a30174002804100120284028808510ea0fcc04a83e500ae02dc4f089d301de0f440aa83bc80af) (ReplayFast.packedGroup 6 0xc4dc809f172a102404c831880ef02141bc803100ae03fc29e837307021abc67b8057011a04cc077803700620de400189bd163e2bac016801114c206dc011812f00ed021602b803106f2024203bc94f01262ce202bc4f106da023401b8031092a015c29b8513092a04cc27880a105de02540778075010a028c055845711b9015e01b8031092a023409984f1014202540778379061a01d405180770152115c08980ab028e194c35683850652019402b40ab80ee13c424a80a101fa26dc61a40a9806e13c401884950142023409980ef0146115c03b80a9070a1a841918165137a30d2054c1130d521ac43108655119a2b9c18f8ae880ef0db403b8413134630d2051c9c9186902860e4868e813f351457c408d80d6027c27d830d002a00dc0188379000600b44de89bb011a2bac06781fb076e156410580e300020332046c011013e13ec035830d002a00dc01883790119027e1bc803100d602441b684f1033600dc5bf84950a82144c2eb85dd084502663308cdd09d6316c5ca8c77190e15c4237840b171502460018b36811b000c4dd89bd01ae2982005c379061a002a035c923006d0176279816a80af0c8c61d8c7280a7115c3518407022602bc6f440399852011c6154037807226c401b4039806213ec0cd801e806f00fc01c8036808f14e448e4039807200645eb403980620c34023801500720064077801f06f228145f280530142023447540538a7a0de468a86a90b22188423c8cd1013d011e1bc846900720d2401180d900d6017c023844703b20684029868707a2050a01cc019001e2a82004c33f07661bb4243849708d2002402b4037861a00dc018803f137626f4029803914c1015e295891880a701ac61f81b9069901061da83b0807300c40098b14806300c41928039065221d4063403980620c8c024830d007201c40e18036807300c4192832906de00e41bc830d12c2260c4d48a73008213ec27880750a82320c04c8acb159e3214234853f08aa304c1dc8513039a1774511821d01590106018832900720c944b08a73061a26a4024837306f22b346938015006e3744511810709d6010405a8269051a2b3a020c53d01be2b3c675845b11c500c669f803108260dbc03b805300820de418680db0122017400a80570151017608e8030808334fc018805d06de320c6e8805308260de4001804109d2028c02e8c8306f2000c02980ab00222b32055c03100ba320c1bc800300a613d41b9853d0702004407040a386de00e40688b69017a2dd202ec031061a0474055405380a62ea4078405394a200c601880530146349c077805d09f60de40018b8f13ce0dbc052ca4f16fe126c1e6830a81470174029803109f60de41868003171e0cbc05540579ba2015a029c0a5014604cc02e80310152374413080fd0022374413084fb00720dcc1bc800301da2d842038b6300722764077836f00a502960518133061a02946e880aa814b00c413080a300ba02946e280f9026603bc27d8379016613ac1348c3717ba076408880e6816725e455a825501b502a609980f0814b017427d803100720de453780030dbe2d82051c30d1a4e005204dc0671b0a1b942348166811306cc2ae407f88ae23346ce838480bb022402e8133061a012401b80310072320c5b28993002201fa044c05d02660c34024803700620de4641809080bb0c3400a805d00e2066c01880b100222ada02ec0390062066c0588b648063355c018405389360222018c37300ba14f41c086a90cc203940298031013601740298011007202a2029cd2700ba0dcc29e83810d52198407280a51ba203bc1bc80a300a6288406140a980a22d32051cd2700ba0dcc29e83810d5219843578cf701ca0294186801505ba0d2405140a589f60de420d809b9ba200e431e84fb06f2000c062405d9aae0172044c1b30615017602e808900720de4001801116e9022669380b680bb01740728c830dbe01fe17e897480bb349c1b78379016e000c19b8acc80b714f40b04039861a00e4191805b0156047c01c8323064a0ca4186805b0156017400a837306de34344828b29076e198c05280d3027a0d2a02ecc8316523484566405b86de11a433983b7019e14a201cc3bb00fe026c01c8663172100e604d807f0112349c05980f101de0c3400a836f1a1a09841b9866317f2286c02e805b0072199204dc07f0112349c05980f1061a00541b98c4d0d52188404d8b8f1652016c5ca803987e6101401c409b86de3434135826080af098427580568113349c059819b00fe03a450e8bfb16522e040788a4f00b6123c29583f3007101fe1dd80f300fe14f46bc86a919ba03d203fc0b301d224141b7830d0336349c00a80e51a1a267416e80a916520efc5c08a4f00b6123c0bf809b07e601fc214808918de27cc0ab810a815326745ce80a90cc630a2079c37301e614f41c086a919ba14f407ac37309d62e5420283b7038903ce0748d2706de03c468681bf133a0c3400a8a890152171a078c30d015502ce05980e9990603961868d270155038e1bb8d5881b7000c55740c596d2004455d40c18d6219543578cf706f212cc327814880af015c1d540bf8a7e30b205aca8300222d32057c43b09d203a201bc0ab018200dc0578015007e02fc1b98b3508ae004c5308349163e363c35486af0d62198467b865516722c7c29e802306f2))) (q (ReplayFast.packedGroup 6 0x13ec01040238036003c02a401b9a7e1b7c00f8003002a006c0228023020a03ec03880408047007c00186df1a7e005402b80530036011402586310ca618cc67b8ceb0046011c29d8c77085e00b2038ccd1006901be00f805280030bbc000889080db306400f406b98320152010c53b0041018e1b08062801b006c02a400180020032032c0011315017e000898c809f0004027405d8002270a02dc00114c901660008b0a80af00045fb405580022b22029c001184901460008c1a8093000461140478002309a022c001178101060008b72807b000453b403b80022d5a01ac001173500c60008a44804f000454b402580022f8200cc00115490056599800180760de40018025002a008c01384b1002a019400c8001002e2dc2013c015004612c400c8051004b009c1bc8003002a1bfc012402786de0cdc00a40258082006636f801580a600c40228031002a1bf401a83ce802b000401886fd002a00644a485148033005401880010dfa08ea00ac03100a6012400a80010dfa0ecc1b38989130e015429e80191b1e2a8c354830b149e3374239848f0a56372c28040158dfa00c402a8053009214f40008a63130e26240128453008e005404483cf059a00f4013404780620352012c00100620cbc54a805500a6012401283cf1b1e1aa466e8ad306d626244c3853d1b5e31dc23985cb15fa373c5c08323058229d403f842b08262a12012c031000226244c3805500a6012429e896d03660c8c6e7838508e6009201ac40d08ba2462018c05700b2014c024800100aa14f41bc8d570e0630740238dd11a4e300401884571a2a0b7435886550cd62e6408f803516e1011e6ab805900a601240008703183a0dd4516804700aa14f45ef81a5184211546c786af19ee07bc17182df002a026c60040599166016402bc03f00ad0166029800106de349c053800501de13dc6ab8a2f0175015e02980010e06003c598405580a60004381803b183e355c02a803b00a600043818923183d015601d80010e062cfc00c8bea80a70de401d800280930124000870317e901266ab80490dfa0d9c43a800114320292024c6fd0092000400c8bd880931bf402440458e060004563403b86f2007a014c01f0005006e00f86df00e2000c0148045003500a600d80010006036402980290075014e37f8051800200645ef403b945e00ea022c0010089006e03881310dfe014400d801716e5014662080d900f501260008b208087103c48b40218006008402180010e063082023c321145d011637f8b308087000c0108c26805306dc014404180022cc2010cd57004100f619183050702354c6e789150851008636f8021007a000437e8b40807b008400086fd001e2b5a010cd5712462d1c00c8bee800f001c0104035817237fa00fc54109e21c0c27d801f006a3644058808e807701cc06b4039891a017201bc36d0db500d60cd8a42806300545e34021873e020c1e9401f803e320c010800113862714047401f8042000400f8031141202c2018c0010062008400f8013131a262c02c4031804234fc00fc0011386007a010c03102de0124000803505fa008400f4035806205bc02484fb09261a1c00f40318036000427d84930d0e2f845198c3480430084518402d85c634a2006c04f012a19a45db400b819e0d9c1df86c108d2067404584a0800300dc491800b001e0002005c05300160c341b98037000200d45668aaf001a0c8c01c8abb0a7a00b429e86dd0096005c695803080732dfc29e8039005b1aa41c18acf005a260c4c0804708aa0054565818b024a17d4064803c8073260c4c08d17002e2a0c03e8a72801b014c0058035159a003455740358016014c01b8983130230d2005c03700ca002a006c4eb0a7a0dcc6c9800d00b61aa4353859719ba198434d8c5b18ee373402a400d86e60032018c66119ba31dc6c4828500d9002e36f8001008200d4005803b006d002e01c8041000200dc0188379061a00540778489020a2774011800b064637f2005c02313ba002c29e803706e6364c35486a70cc21a6c18c84a5036e2dec104871301ba010a020c051001500f62348b7f0e0a17c40204039800200f41928035007a0c8c515800b06e6000401e8325006e00c418680150646012c36e86a91b1e008c0db804508ae032c06e8047148200b407784fb1a3e01bc01c403d801600041b985bb00a600d600b8b6080171b7c029803d147a00dc0db819b000200c41b9830d01ae008c00a800b06460114069801716e9002e5fd8035133a02fc0054035833628f406b8b7f17f600d405f862e806b28f401a80fb00fa2e7201ec19b006e06dc24a854116fe300c01e405380360002005c1090c5d00060358057011a04cc077803700620dcc03b8001064a002c0db8b35137a2cdc016802300ca236c57581e109d604a44894001810a015c018837306f203fc29e838101222ce404680310d4e1abc67b808506f2015c07f853d01262bac04b8037006200b403b8b35137a023409980ef06e60de41db806500f2298434e84a500a6017c57c80010896099204bc1d90965024e018808d026600dc0088a610046266c060409180ae26c203bc08d026603bc01b803100ee0c9400589bd005a06dc011894d11b501de03b8373010a0de4018805701fe14f41c086a70d360244354407d8636377403e899881230dcc04b853d06f2) (q (ReplayFast.packedGroup 4 0x26ac0054005804600141868003076e11a4067855b0ab224244f6819d006e001c606803880470c346b0802300060db400283b708d2033c0fd809d0d7a109c0908cf107f9008e6938015802a0edc011402d8006014a013cb2f003b306400e805b0062009c016800300d60d9c032805f006a10a41858d010b7a010a01acc19005a000c1d9806a804f00642348026805b00b40138643003100b66ef801e803b00b40348067003a009a016c6e1005a01ac5f98002805b331400f4005988201d40308d27000625240098004801f003c02e400580aa26044c1806309ee0d8400283b50099009e60c8026803b007402d802d0063005c01e402d803e04cc012c0031ac2000200ec133003e000c00083b30266007c001895500010066099801b004a0074491801880570c84018401d803a04cc00f80031ac200aa00ec025003a00f2012c1330dbe006e01480018002006c0208d3f002e0052000c02b004a01540008dd10027003c00a400180020114027805705ba01bc00f8013008e0bbc2e8836f010e239407e8107006a33f40204001803e01e40ea80008057006c00e804080370edc009c01b00aa004c0088040802701140118015005600b40278dd1003601540098024805b015c024802d006a03ac22c8046805b008c1d680148057008c01580148043) (ReplayFast.packedGroup 3 0xa01b460c8003007e0002002c00507220024003806d0016004a004c007065e003c004400580da0012005c3910005001e006806d000a009c00c8015002e001a002cd4f0006355c00280110015005600c8058801b048c00e400b801a0002002c0050081001e01d8005800a001c0148d6100a1001e005801b0016001c017800500560cc418e833d096a0ccc6b38b81003a01e425e84b7010222344538ce5006621b2005c91b1a4e002c001801480170014015833508d207ec2ad83b7095e27b40fb8036800f001c37e802900ad001e00f86fd004200b2002c005003e0092002c0231a4e001c0028014800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23836 : (runProg 6 (evenMask 217) (s23836,get4 s23836 0) p23836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h38 h46 h52 h71 h78 h85 h88 h108 h110 h116 h119 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u101 (R u71 Z2000 71) 101) 119)
  have u44 := (R u108 Z2223 108)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s23836 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z4516,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1324,Z6318,Z1324,Z1324⟩,⟨(R u108 Z2274 108),Z7688,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3269⟩,⟨⟨(R u65 Z443 65),(R Z4777 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1506,Z6768,Z1506,Z1506⟩,(R Z2565 u52 52),Z3578⟩,⟨⟨Z677,Z5381,Z677,Z677⟩,⟨(R u2 Z1728 2),(R Z6931 u128 128),(R u2 Z1728 2),(R u2 Z1728 2)⟩,(R (R Z2779 u22 22) u38 38),Z3873⟩,⟨⟨(R Z930 u66 66),Z5990,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7269,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2975 121),Z4224⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4580,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u27 Z1377 27),Z6496,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 Z2367 110),(R Z7740 u128 128),(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3286⟩,⟨⟨(R u27 Z518 27),(R Z4855 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1539,Z6796,Z1539,Z1539⟩,Z2587,Z3661⟩,⟨⟨(R u71 Z755 71),(R Z5469 u22 22),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R Z1817 u103 103),(R Z6973 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u119 Z2834 119),(R Z4000 u8 8)⟩,⟨⟨Z989,Z6039,Z989,Z989⟩,⟨Z2112,Z7362,Z2112,Z2112⟩,(R u121 (R u91 Z3041 91) 121),Z4292⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4648,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u27 Z1396 27),(R Z6568 u128 128),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2418,Z3446⟩,⟨⟨(R Z590 u44 44),Z5003,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1571 27),Z6834,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u116 Z2679 116),Z3724⟩,⟨⟨Z796,Z5550,Z796,Z796⟩,⟨(R u116 Z1860 116),(R Z7008 u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u119 (R u116 Z2886 116) 119),Z4072⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),Z6068,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u110 Z2162 110),Z7445,(R u110 Z2162 110),(R u110 Z2162 110)⟩,(R u121 Z3142 121),(R Z4360 u22 22)⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z4712,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R u91 Z1428 91),Z6721,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u110 Z2465 110),Z3519⟩,⟨⟨Z618,(R Z5144 u78 78),Z618,Z618⟩,⟨Z1622,(R Z6882 u128 128),Z1622,Z1622⟩,(R u116 Z2695 116),Z3816⟩,⟨⟨(R Z825 u78 78),Z5874,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u110 (R u101 Z1933 101) 110),(R Z7228 u88 88),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,(R u121 Z2940 121),(R Z4148 u78 78)⟩,⟨⟨(R u119 (R u71 Z1194 71) 119),Z6202,(R u119 (R u71 Z1194 71) 119),(R u119 (R u71 Z1194 71) 119)⟩,⟨(R u108 Z2256 108),Z7523,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u110 Z3203 110),Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4532,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1344,Z6370,Z1344,Z1344⟩,⟨(R u37 Z2294 37),Z7697,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3273⟩,⟨⟨Z471,(R Z4791 u8 8),Z471,Z471⟩,⟨Z1516,Z6776,Z1516,Z1516⟩,(R u116 Z2571 116),Z3593⟩,⟨⟨Z685,(R Z5443 u22 22),Z685,Z685⟩,⟨(R Z1761 u66 66),Z6937,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2792,Z3879⟩,⟨⟨(R Z935 u66 66),Z5996,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z2055,Z7298,Z2055,Z2055⟩,(R u121 Z2979 121),Z4244⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1381 91),(R Z6530 u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 (R Z2378 u78 78) 110),Z7760,(R u110 (R Z2378 u78 78) 110),(R u110 (R Z2378 u78 78) 110)⟩,Z3339⟩,⟨⟨(R u91 Z546 91),(R Z4867 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1549 u78 78),Z6803,(R Z1549 u78 78),(R Z1549 u78 78)⟩,(R Z2618 u52 52),Z3690⟩,⟨⟨(R u71 Z764 71),(R Z5478 u22 22),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1825,Z6983,Z1825,Z1825⟩,(R u119 Z2843 119),(R Z4016 u8 8)⟩,⟨⟨(R Z1013 u52 52),Z6045,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z7372,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R (R Z3077 u44 44) u52 52),Z4308⟩⟩,⟨⟨⟨Z247,Z4664,Z247,Z247⟩,⟨(R u27 Z1400 27),Z6590,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2429 u103 103),Z3460⟩,⟨⟨(R u108 Z598 108),(R (R Z5089 u22 22) u78 78),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1585 91),Z6840,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2683 116),Z3775⟩,⟨⟨(R Z802 u8 8),Z5659,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7028,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z2914 57),Z4096⟩,⟨⟨Z1139,Z6084,Z1139,Z1139⟩,⟨(R Z2195 u44 44),Z7456,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3155,Z4384⟩⟩,⟨⟨⟨(R u71 Z383 71),Z4728,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u21 Z1455 21),Z6728,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u110 (R u108 Z2474 108) 110),Z3550⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z5193 u22 22),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1653 u88 88),Z6906,(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2700,Z3835⟩,⟨⟨(R u65 Z859 65),Z5955,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1937 101),Z7238,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2947 57),(R Z4164 u78 78)⟩,⟨⟨Z1219,Z6254,Z1219,Z1219⟩,⟨(R u108 Z2262 108),Z7531,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3221,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4548,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1352,(R Z6450 u88 88),Z1352,Z1352⟩,⟨(R u110 (R u101 Z2310 101) 110),Z7707,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3277⟩,⟨⟨Z488,(R (R Z4802 u8 8) u22 22),Z488,Z488⟩,⟨(R Z1526 u22 22),Z6782,(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R u116 Z2578 116),Z3602⟩,⟨⟨Z724,(R Z5453 u22 22),Z724,Z724⟩,⟨Z1773,(R Z6945 u128 128),Z1773,Z1773⟩,Z2799,Z3888⟩,⟨⟨(R u27 Z954 27),Z6017,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z2059 u103 103),(R Z7338 u88 88),(R Z2059 u103 103),(R Z2059 u103 103)⟩,Z2999,Z4260⟩⟩,⟨⟨⟨Z141,Z4612,Z141,Z141⟩,⟨(R u91 Z1385 91),Z6538,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2382,Z7773,Z2382,Z2382⟩,Z3376⟩,⟨⟨(R u91 Z558 91),(R Z4882 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1553,(R Z6820 u88 88),Z1553,Z1553⟩,(R u119 (R u116 Z2626 116) 119),Z3696⟩,⟨⟨Z773,(R Z5490 u22 22),Z773,Z773⟩,⟨(R u116 Z1847 116),Z6992,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u119 (R Z2855 u103 103) 119),(R Z4032 u8 8)⟩,⟨⟨(R u116 Z1025 116),(R Z6054 u88 88),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u110 Z2150 110),Z7402,(R u110 Z2150 110),(R u110 Z2150 110)⟩,(R u57 Z3106 57),(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4680,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨(R u27 Z1404 27),Z6612,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2434 u103 103),Z3470⟩,⟨⟨Z605,(R (R Z5100 u22 22) u78 78),Z605,Z605⟩,⟨(R u91 Z1592 91),Z6848,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2687 116),Z3783⟩,⟨⟨Z810,Z5760,Z810,Z810⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z7180,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u57 Z2926 57),Z4116⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R Z6100 u128 128),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u108 Z2205 108),Z7465,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3173,Z4408⟩⟩,⟨⟨⟨Z390,(R (R Z4755 u8 8) u78 78),Z390,Z390⟩,⟨(R Z1494 u85 85),Z6753,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2537,Z3566⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R Z5220 u22 22),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R (R Z1657 u88 88) u128 128),Z6914,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,(R u119 (R u101 Z2729 101) 119),Z3859⟩,⟨⟨Z898,Z5972,Z898,Z898⟩,⟨(R u101 Z1941 101),Z7248,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2951 57),(R Z4180 u78 78)⟩,⟨⟨Z1254,Z6276,Z1254,Z1254⟩,⟨(R u108 Z2266 108),(R Z7633 u88 88),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u119 Z3251 119),Z4476⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4564,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1356,(R Z6460 u88 88),Z1356,Z1356⟩,⟨(R u101 Z2322 101),(R Z7731 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3281⟩,⟨⟨(R Z509 u66 66),(R Z4842 u8 8),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1531,Z6788,Z1531,Z1531⟩,(R u116 Z2582 116),Z3633⟩,⟨⟨(R Z749 u7 7),(R Z5462 u22 22),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R (R Z1788 u3 3) u33 33),Z6951,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,Z2803,(R Z3984 u8 8)⟩,⟨⟨(R u91 Z971 91),Z6033,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u57 Z2067 57),Z7353,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3015 27) 57),Z4276⟩⟩,⟨⟨⟨Z184,Z4628,Z184,Z184⟩,⟨(R u91 Z1391 91),Z6558,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,(R Z7795 u128 128),Z2401,Z2401⟩,Z3437⟩,⟨⟨Z576,(R Z4888 u8 8),Z576,Z576⟩,⟨(R u27 Z1564 27),(R (R Z6828 u88 88) u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u116 Z2675 116),Z3718⟩,⟨⟨Z781,(R Z5505 u22 22),Z781,Z781⟩,⟨(R u116 Z1854 116),(R Z7000 u128 128),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2873,(R Z4048 u8 8)⟩,⟨⟨(R u116 Z1035 116),Z6061,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z2157 108),Z7434,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3132 121),(R Z4344 u22 22)⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4696,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1424 91),Z6715,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2445,Z3509⟩,⟨⟨(R u108 Z609 108),(R Z5138 u78 78),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1606,Z6858,Z1606,Z1606⟩,(R u116 Z2691 116),Z3792⟩,⟨⟨Z820,Z5778,Z820,Z820⟩,⟨(R u101 Z1898 101),Z7204,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2934 121),(R (R Z4132 u22 22) u78 78)⟩,⟨⟨Z1148,(R Z6188 u88 88),Z1148,Z1148⟩,⟨(R u108 Z2252 108),(R Z7503 u88 88),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3193,Z4424⟩⟩,⟨⟨⟨(R Z405 u88 88),(R (R Z4765 u8 8) u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1499 u85 85),Z6761,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2560,Z3572⟩,⟨⟨Z672,(R Z5315 u22 22),Z672,Z672⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6922,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u119 (R u101 Z2740 101) 119),Z3863⟩,⟨⟨Z920,(R Z5984 u88 88),Z920,Z920⟩,⟨Z2011,Z7257,Z2011,Z2011⟩,(R u57 Z2955 57),Z4204⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z6311,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2270 108),(R Z7647 u88 88),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3265,Z4500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4520,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1329,Z6362,Z1329,Z1329⟩,⟨(R u108 Z2275 108),Z7689,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3270⟩,⟨⟨(R u65 Z450 65),(R Z4781 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1507,Z6769,Z1507,Z1507⟩,(R Z2567 u52 52),Z3579⟩,⟨⟨Z679,(R Z5431 u22 22),Z679,Z679⟩,⟨(R (R Z1733 u33 33) u38 38),Z6932,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,Z2781,Z3874⟩,⟨⟨(R Z932 u66 66),Z5992,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7271 u128 128),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2976 121),Z4228⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4584,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z1378 91),Z6498,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 Z2369 110),Z7743,(R u110 Z2369 110),(R u110 Z2369 110)⟩,Z3288⟩,⟨⟨(R u27 Z522 27),(R Z4857 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1541,Z6797,Z1541,Z1541⟩,Z2592,Z3663⟩,⟨⟨(R u71 Z758 71),(R Z5470 u22 22),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1818,(R Z6977 u88 88),Z1818,Z1818⟩,(R u119 Z2837 119),(R Z4004 u8 8)⟩,⟨⟨Z995,Z6040,Z995,Z995⟩,⟨Z2117,Z7365,Z2117,Z2117⟩,Z3052,Z4296⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4652,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u27 Z1397 27),Z6570,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2420,Z3447⟩,⟨⟨Z593,Z5020,Z593,Z593⟩,⟨(R u27 Z1572 27),Z6836,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u116 Z2680 116),Z3750⟩,⟨⟨(R Z798 u8 8),Z5599,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7011,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u119 Z2888 119),Z4080⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z6070,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2170,Z7450,Z2170,Z2170⟩,(R u121 Z3143 121),(R Z4364 u22 22)⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4716,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u91 Z1429 91),Z6722,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u108 Z2466 108),Z3524⟩,⟨⟨Z621,(R Z5145 u78 78),Z621,Z621⟩,⟨Z1626,Z6902,Z1626,Z1626⟩,(R u116 Z2697 116),Z3817⟩,⟨⟨(R Z826 u78 78),Z5879,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u101 Z1934 101),(R Z7233 u88 88),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2943 121),(R Z4152 u78 78)⟩,⟨⟨Z1206,Z6234,Z1206,Z1206⟩,⟨(R u108 Z2259 108),Z7526,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u110 Z3204 110),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4536,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1347,Z6372,Z1347,Z1347⟩,⟨(R u37 Z2296 37),Z7700,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3274⟩,⟨⟨Z472,(R Z4792 u8 8),Z472,Z472⟩,⟨Z1519,(R Z6778 u128 128),Z1519,Z1519⟩,Z2573,Z3595⟩,⟨⟨Z688,(R Z5445 u22 22),Z688,Z688⟩,⟨(R Z1763 u66 66),Z6938,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2794,Z3880⟩,⟨⟨Z936,Z5998,Z936,Z936⟩,⟨Z2056,Z7299,Z2056,Z2056⟩,(R u121 Z2980 121),Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4600,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z1382 91),(R Z6532 u128 128),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 (R Z2379 u78 78) 110),(R Z7762 u128 128),(R u110 (R Z2379 u78 78) 110),(R u110 (R Z2379 u78 78) 110)⟩,Z3341⟩,⟨⟨(R u91 Z550 91),(R Z4876 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1550 u78 78),(R Z6805 u128 128),(R Z1550 u78 78),(R Z1550 u78 78)⟩,(R (R Z2619 u52 52) u55 55),Z3691⟩,⟨⟨(R u71 Z765 71),(R Z5479 u22 22),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1831,Z6984,Z1831,Z1831⟩,(R u119 Z2847 119),(R Z4020 u8 8)⟩,⟨⟨(R Z1014 u52 52),Z6046,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z2145 108),Z7374,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u116 (R u108 Z3092 108) 116),Z4312⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4668,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1401 27),(R Z6598 u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2430 u103 103),Z3462⟩,⟨⟨(R u108 Z600 108),(R (R Z5090 u22 22) u78 78),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1586 91),Z6843,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2684 116),Z3776⟩,⟨⟨(R Z803 u8 8),Z5671,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 Z1879 37),(R Z7030 u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2915 57),Z4100⟩,⟨⟨Z1140,Z6090,Z1140,Z1140⟩,⟨(R u108 Z2197 108),Z7458,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3158,Z4388⟩⟩,⟨⟨⟨(R u71 Z384 71),Z4732,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u21 Z1456 21),(R Z6730 u128 128),(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u110 Z2476 110),Z3551⟩,⟨⟨(R Z642 u5 5),(R Z5212 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6907,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u37 (R u21 Z2710 21) 37),Z3841⟩,⟨⟨(R u65 Z866 65),Z5962,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1938 101),Z7239,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2948 57),(R Z4168 u78 78)⟩,⟨⟨(R (R Z1224 u8 8) u22 22),Z6256,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u108 Z2263 108),Z7536,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3233 u55 55),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4552,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1353,(R Z6452 u88 88),Z1353,Z1353⟩,⟨(R u110 (R u101 Z2311 101) 110),Z7709,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3278⟩,⟨⟨Z501,(R (R Z4809 u8 8) u22 22),Z501,Z501⟩,⟨Z1527,Z6783,Z1527,Z1527⟩,(R u116 Z2579 116),Z3603⟩,⟨⟨Z728,(R Z5457 u22 22),Z728,Z728⟩,⟨Z1782,(R Z6947 u88 88),Z1782,Z1782⟩,Z2800,Z3891⟩,⟨⟨(R u91 Z964 91),Z6018,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z2060 u103 103),Z7343,(R Z2060 u103 103),(R Z2060 u103 103)⟩,(R u57 (R u27 Z3003 27) 57),Z4264⟩⟩,⟨⟨⟨Z161,Z4616,Z161,Z161⟩,⟨(R u91 Z1387 91),Z6540,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,(R Z7775 u128 128),Z2388,Z2388⟩,Z3378⟩,⟨⟨Z560,(R Z4884 u8 8),Z560,Z560⟩,⟨(R u27 Z1554 27),(R Z6821 u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u119 (R u116 Z2627 116) 119),Z3708⟩,⟨⟨Z777,(R Z5491 u22 22),Z777,Z777⟩,⟨Z1848,Z6993,Z1848,Z1848⟩,(R u119 (R Z2856 u103 103) 119),(R Z4036 u8 8)⟩,⟨⟨Z1029,(R Z6056 u88 88),Z1029,Z1029⟩,⟨(R u110 (R u108 Z2154 108) 110),(R Z7410 u128 128),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R u57 Z3111 57),(R Z4328 u22 22)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4684,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u91 Z1421 91),Z6618,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2435,Z3472⟩,⟨⟨(R u108 Z606 108),(R (R Z5101 u22 22) u78 78),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1596 91),Z6851,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2688 116),Z3784⟩,⟨⟨Z811,Z5767,Z811,Z811⟩,⟨(R u101 Z1890 101),Z7192,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2929 57),Z4120⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z6170,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2222,(R Z7467 u128 128),Z2222,Z2222⟩,(R Z3181 u46 46),Z4412⟩⟩,⟨⟨⟨Z392,(R (R Z4756 u8 8) u78 78),Z392,Z392⟩,⟨(R Z1495 u85 85),Z6754,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2541,Z3568⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z5221 u22 22),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z6916 u128 128),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,(R u101 Z2732 101),Z3860⟩,⟨⟨Z910,Z5974,Z910,Z910⟩,⟨(R u37 Z1959 37),Z7249,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2952 57),(R Z4184 u78 78)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z6284,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2267 108),(R (R Z7642 u88 88) u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u119 Z3252 119),Z4480⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4568,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1357,(R Z6476 u88 88),Z1357,Z1357⟩,⟨(R u110 Z2356 110),Z7733,(R u110 Z2356 110),(R u110 Z2356 110)⟩,Z3282⟩,⟨⟨(R (R Z510 u66 66) u78 78),(R Z4846 u8 8),(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨Z1533,Z6790,Z1533,Z1533⟩,(R u116 Z2583 116),Z3642⟩,⟨⟨Z751,(R Z5463 u22 22),Z751,Z751⟩,⟨(R Z1813 u103 103),Z6956,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2804,(R Z3988 u8 8)⟩,⟨⟨(R u91 Z973 91),Z6034,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u57 Z2076 57),Z7354,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 (R u91 Z3029 91) 121),Z4280⟩⟩,⟨⟨⟨Z185,Z4636,Z185,Z185⟩,⟨(R u91 Z1393 91),Z6559,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,Z7809,Z2406,Z2406⟩,Z3439⟩,⟨⟨Z586,(R Z4910 u78 78),Z586,Z586⟩,⟨(R u27 Z1565 27),Z6829,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2676 116),Z3719⟩,⟨⟨Z783,(R Z5506 u22 22),Z783,Z783⟩,⟨(R u116 Z1856 116),Z7001,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2874,(R Z4052 u78 78)⟩,⟨⟨(R Z1036 u88 88),Z6062,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u108 Z2158 108),Z7435,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3136 121),(R Z4348 u22 22)⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z4700,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1425 91),Z6716,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2455,Z3512⟩,⟨⟨(R u108 Z610 108),(R Z5139 u78 78),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1615,Z6860,Z1615,Z1615⟩,(R u116 Z2692 116),Z3810⟩,⟨⟨Z821,Z5782,Z821,Z821⟩,⟨(R u101 Z1899 101),Z7205,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2935 121),(R Z4136 u78 78)⟩,⟨⟨(R u21 Z1149 21),Z6194,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z2253 108),Z7512,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u110 Z3194 110),Z4428⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z4766 u8 8) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z6764,Z1500,Z1500⟩,(R Z2562 u52 52),Z3574⟩,⟨⟨Z673,(R Z5318 u22 22),Z673,Z673⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6923,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2753,Z3864⟩,⟨⟨Z922,Z5986,Z922,Z922⟩,⟨Z2028,Z7260,Z2028,Z2028⟩,(R u57 Z2956 57),Z4212⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z6312,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2271 108),(R Z7649 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3266,Z4504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1330,Z6364,Z1330,Z1330⟩,⟨Z2276,Z7694,Z2276,Z2276⟩,Z3271⟩,⟨⟨Z455,(R Z4782 u8 8),Z455,Z455⟩,⟨Z1510,Z6770,Z1510,Z1510⟩,(R u116 Z2568 116),Z3589⟩,⟨⟨Z682,(R Z5432 u22 22),Z682,Z682⟩,⟨Z1752,(R Z6934 u88 88),Z1752,Z1752⟩,Z2788,Z3875⟩,⟨⟨(R Z933 u66 66),Z5993,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7293,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2977 121),Z4232⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4588,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1379 91),Z6502,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2376 110),Z7745,(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3326⟩,⟨⟨(R u27 Z531 27),(R Z4861 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1544,Z6798,Z1544,Z1544⟩,Z2594,Z3666⟩,⟨⟨(R u71 Z759 71),(R Z5472 u22 22),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1819,(R (R Z6981 u88 88) u128 128),Z1819,Z1819⟩,(R u119 Z2839 119),(R Z4008 u8 8)⟩,⟨⟨Z1001,Z6042,Z1001,Z1001⟩,⟨(R (R Z2138 u44 44) u46 46),Z7367,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R Z3074 u52 52),Z4300⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4656,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u27 Z1398 27),Z6572,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2424,Z3452⟩,⟨⟨(R u108 Z595 108),(R (R Z5073 u22 22) u78 78),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1580 91),(R Z6838 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2681 116),Z3756⟩,⟨⟨(R Z799 u8 8),Z5616,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u108 Z1862 108),Z7013,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u119 (R u116 Z2891 116) 119),Z4084⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z6072,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R Z2193 u44 44),(R Z7452 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3144 121),(R Z4368 u22 22)⟩⟩,⟨⟨⟨(R u71 Z380 71),Z4720,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1446,Z6723,Z1446,Z1446⟩,(R u108 Z2468 108),Z3545⟩,⟨⟨Z628,(R Z5146 u78 78),Z628,Z628⟩,⟨Z1635,Z6903,Z1635,Z1635⟩,(R u116 Z2698 116),Z3823⟩,⟨⟨(R Z827 u78 78),Z5953,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u101 Z1935 101),(R Z7235 u88 88),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2945 121),(R Z4156 u78 78)⟩,⟨⟨Z1208,Z6236,Z1208,Z1208⟩,⟨(R u108 Z2260 108),Z7528,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3206 u128 128),Z4452⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4540,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1350,Z6384,Z1350,Z1350⟩,⟨(R u110 (R u101 Z2304 101) 110),Z7702,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3275⟩,⟨⟨Z475,(R Z4795 u8 8),Z475,Z475⟩,⟨(R Z1522 u22 22),Z6779,(R Z1522 u22 22),(R Z1522 u22 22)⟩,Z2574,Z3598⟩,⟨⟨(R Z694 u46 46),(R Z5451 u22 22),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1765,Z6941,Z1765,Z1765⟩,Z2795,Z3881⟩,⟨⟨(R u27 Z941 27),Z6000,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2057,Z7310,Z2057,Z2057⟩,(R u121 Z2981 121),Z4252⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4604,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z1383 91),Z6534,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 (R Z2380 u78 78) 110),(R Z7767 u128 128),(R u110 (R Z2380 u78 78) 110),(R u110 (R Z2380 u78 78) 110)⟩,Z3372⟩,⟨⟨(R u91 Z554 91),(R Z4880 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1551 u78 78),(R Z6818 u88 88),(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R u119 (R u116 Z2621 116) 119),Z3692⟩,⟨⟨(R u71 Z768 71),(R Z5480 u22 22),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6989,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u119 Z2850 119),(R Z4024 u8 8)⟩,⟨⟨Z1018,Z6047,Z1018,Z1018⟩,⟨(R u108 Z2147 108),(R Z7376 u128 128),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u116 (R u108 Z3098 108) 116),(R Z4316 u22 22)⟩⟩,⟨⟨⟨Z289,Z4672,Z289,Z289⟩,⟨(R u27 Z1402 27),(R Z6600 u128 128),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2432 u103 103),Z3463⟩,⟨⟨Z602,(R (R Z5091 u22 22) u78 78),Z602,Z602⟩,⟨(R u91 Z1590 91),Z6845,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2685 116),Z3780⟩,⟨⟨Z808,Z5734,Z808,Z808⟩,⟨(R u37 Z1880 37),Z7178,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2916 57),Z4108⟩,⟨⟨Z1141,Z6092,Z1141,Z1141⟩,⟨(R u108 Z2201 108),(R Z7460 u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3160,Z4396⟩⟩,⟨⟨⟨(R u71 Z386 71),(R Z4747 u8 8),(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1470,Z6750,Z1470,Z1470⟩,(R u108 Z2479 108),Z3563⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z5213 u22 22),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1655 u128 128),Z6908,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u37 (R u21 Z2719 21) 37),Z3854⟩,⟨⟨(R Z878 u85 85),Z5966,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z7240,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u57 Z2949 57),(R Z4172 u78 78)⟩,⟨⟨(R (R Z1225 u8 8) u22 22),Z6258,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u108 Z2264 108),(R Z7538 u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3234,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4556,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1354,(R Z6454 u88 88),Z1354,Z1354⟩,⟨(R u101 Z2316 101),(R Z7711 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3279⟩,⟨⟨(R (R Z506 u66 66) u78 78),(R Z4827 u8 8),(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,⟨Z1528,Z6784,Z1528,Z1528⟩,(R u116 Z2580 116),Z3613⟩,⟨⟨(R Z745 u7 7),(R Z5460 u22 22),(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R Z1786 u33 33),Z6949,(R Z1786 u33 33),(R Z1786 u33 33)⟩,Z2801,(R Z3976 u8 8)⟩,⟨⟨(R u91 Z967 91),Z6019,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z2061 u103 103),Z7344,(R Z2061 u103 103),(R Z2061 u103 103)⟩,(R u57 (R u27 Z3012 27) 57),Z4268⟩⟩,⟨⟨⟨Z172,Z4620,Z172,Z172⟩,⟨(R u91 Z1388 91),Z6552,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,Z7788,Z2389,Z2389⟩,Z3432⟩,⟨⟨Z565,(R Z4886 u8 8),Z565,Z565⟩,⟨(R u27 Z1558 27),(R Z6824 u88 88),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2630 116),Z3713⟩,⟨⟨Z778,(R Z5493 u22 22),Z778,Z778⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6996,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u119 (R Z2858 u103 103) 119),(R Z4040 u8 8)⟩,⟨⟨(R u116 Z1030 116),Z6058,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u110 (R u108 Z2155 108) 110),(R Z7424 u88 88),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,(R u57 Z3112 57),(R Z4332 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4688,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R u91 Z1422 91),(R Z6688 u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2443,Z3475⟩,⟨⟨(R u108 Z607 108),(R Z5116 u78 78),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1597 91),Z6853,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2689 116),Z3786⟩,⟨⟨Z812,Z5768,Z812,Z812⟩,⟨(R u101 Z1891 101),Z7193,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2931 121),(R Z4124 u78 78)⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z6174,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u108 Z2250 108),(R Z7487 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3183 u46 46),Z4416⟩⟩,⟨⟨⟨Z394,(R (R Z4757 u8 8) u78 78),Z394,Z394⟩,⟨Z1496,Z6755,Z1496,Z1496⟩,Z2547,Z3569⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z5264,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6917,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u101 Z2734 101),Z3861⟩,⟨⟨Z911,Z5976,Z911,Z911⟩,⟨(R u37 Z1960 37),Z7254,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2953 57),(R Z4188 u78 78)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z6309,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2268 108),(R Z7643 u88 88),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u119 Z3257 119),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4572,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1358,(R Z6484 u88 88),Z1358,Z1358⟩,⟨(R u110 Z2358 110),Z7736,(R u110 Z2358 110),(R u110 Z2358 110)⟩,Z3283⟩,⟨⟨(R (R Z511 u66 66) u78 78),(R Z4847 u8 8),(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨Z1535,(R Z6792 u128 128),Z1535,Z1535⟩,Z2584,Z3645⟩,⟨⟨(R u71 Z752 71),(R Z5466 u22 22),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R Z1814 u103 103),(R Z6971 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2805,(R (R Z3992 u8 8) u22 22)⟩,⟨⟨(R u91 Z980 91),Z6035,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2100 121),Z7359,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3038 91) 121),Z4284⟩⟩,⟨⟨⟨Z186,Z4640,Z186,Z186⟩,⟨Z1394,Z6560,Z1394,Z1394⟩,⟨Z2414,(R Z7811 u128 128),Z2414,Z2414⟩,Z3441⟩,⟨⟨(R Z588 u44 44),(R Z4956 u22 22),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1566 27),Z6830,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2677 116),Z3721⟩,⟨⟨Z784,(R Z5507 u22 22),Z784,Z784⟩,⟨Z1857,Z7004,Z1857,Z1857⟩,Z2875,Z4060⟩,⟨⟨(R u21 Z1057 21),Z6064,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u110 Z2160 110),Z7436,(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u121 Z3137 121),(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z4704,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R u91 Z1426 91),Z6717,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u110 (R u108 Z2462 108) 110),Z3515⟩,⟨⟨(R u108 Z611 108),(R Z5141 u78 78),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1620,(R Z6862 u128 128),Z1620,Z1620⟩,(R u116 Z2693 116),Z3811⟩,⟨⟨Z822,Z5788,Z822,Z822⟩,⟨(R u101 Z1901 101),Z7210,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2938 121),(R Z4140 u78 78)⟩,⟨⟨(R u21 Z1150 21),Z6196,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u108 Z2254 108),Z7513,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u110 Z3201 110),Z4432⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z4769 u8 8) u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1501,Z6765,Z1501,Z1501⟩,(R Z2563 u52 52),Z3575⟩,⟨⟨Z674,(R Z5325 u22 22),Z674,Z674⟩,⟨Z1712,Z6924,Z1712,Z1712⟩,(R (R Z2776 u22 22) u38 38),Z3866⟩,⟨⟨Z924,Z5988,Z924,Z924⟩,⟨(R Z2032 u38 38),(R Z7264 u128 128),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2973 121),Z4216⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z6314,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2272 108),(R (R Z7651 u88 88) u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3267,Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1331,Z6366,Z1331,Z1331⟩,⟨(R u37 Z2291 37),(R Z7696 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3272⟩,⟨⟨Z459,(R Z4783 u8 8),Z459,Z459⟩,⟨Z1512,Z6771,Z1512,Z1512⟩,(R u116 Z2570 116),Z3591⟩,⟨⟨Z683,(R Z5433 u22 22),Z683,Z683⟩,⟨(R Z1760 u66 66),Z6936,(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2790,Z3876⟩,⟨⟨(R Z934 u66 66),Z5994,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z2053,Z7297,Z2053,Z2053⟩,(R u121 Z2978 121),Z4240⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4592,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1380 91),Z6504,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 (R Z2377 u78 78) 110),(R Z7747 u128 128),(R u110 (R Z2377 u78 78) 110),(R u110 (R Z2377 u78 78) 110)⟩,Z3337⟩,⟨⟨(R u91 Z544 91),(R Z4864 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1547 u78 78),Z6801,(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R (R Z2616 u52 52) u55 55),Z3689⟩,⟨⟨(R u71 Z761 71),(R Z5473 u22 22),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1822,Z6982,Z1822,Z1822⟩,(R u119 Z2841 119),(R Z4012 u8 8)⟩,⟨⟨Z1006,Z6044,Z1006,Z1006⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z7369 u128 128),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R (R Z3076 u44 44) u52 52),Z4304⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4660,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u27 Z1399 27),Z6582,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2427,Z3456⟩,⟨⟨Z596,(R (R Z5088 u22 22) u78 78),Z596,Z596⟩,⟨(R u91 Z1584 91),Z6839,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2682 116),Z3763⟩,⟨⟨(R Z801 u8 8),Z5634,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u116 Z1863 116),(R Z7015 u128 128),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z2897 116),Z4088⟩,⟨⟨Z1138,Z6082,Z1138,Z1138⟩,⟨(R Z2194 u44 44),Z7453,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3149 121),Z4380⟩⟩,⟨⟨⟨(R u71 Z381 71),Z4724,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1447,Z6726,Z1447,Z1447⟩,(R u110 (R u108 Z2472 108) 110),Z3546⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z5156 u78 78),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1644,(R Z6905 u88 88),Z1644,Z1644⟩,(R u116 Z2699 116),Z3830⟩,⟨⟨(R Z829 u78 78),Z5954,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R (R Z7237 u88 88) u128 128),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,Z2946,(R Z4160 u78 78)⟩,⟨⟨Z1210,(R Z6248 u88 88),Z1210,Z1210⟩,⟨(R u108 Z2261 108),(R Z7530 u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3211,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4544,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1351,Z6390,Z1351,Z1351⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z7704 u128 128),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3276⟩,⟨⟨Z478,(R (R Z4801 u8 8) u22 22),Z478,Z478⟩,⟨(R Z1524 u22 22),(R Z6781 u88 88),(R Z1524 u22 22),(R Z1524 u22 22)⟩,Z2577,Z3599⟩,⟨⟨(R Z695 u46 46),(R Z5452 u22 22),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1771,Z6943,Z1771,Z1771⟩,Z2797,Z3883⟩,⟨⟨(R u27 Z945 27),Z6010,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z2058 u103 103),(R Z7333 u88 88),(R Z2058 u103 103),(R Z2058 u103 103)⟩,(R u121 Z2982 121),(R Z4256 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4608,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z1384 91),Z6536,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 (R Z2381 u78 78) 110),Z7771,(R u110 (R Z2381 u78 78) 110),(R u110 (R Z2381 u78 78) 110)⟩,Z3373⟩,⟨⟨(R u91 Z557 91),(R Z4881 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1552 u78 78),(R Z6819 u88 88),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u116 Z2623 116),Z3694⟩,⟨⟨(R u71 Z770 71),(R Z5485 u22 22),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u108 Z1846 108),(R Z6991 u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u119 (R Z2853 u103 103) 119),(R Z4028 u8 8)⟩,⟨⟨(R u116 Z1019 116),Z6048,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u110 Z2148 110),Z7401,(R u110 Z2148 110),(R u110 Z2148 110)⟩,Z3105,(R Z4320 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z4676,(R (R (R Z294 u66 66) u69 69) u78 78),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨(R u27 Z1403 27),Z6610,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2433 u103 103),Z3469⟩,⟨⟨(R u108 Z604 108),(R (R Z5099 u22 22) u78 78),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1591 91),(R Z6847 u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2686 116),Z3782⟩,⟨⟨Z809,Z5748,Z809,Z809⟩,⟨(R u37 Z1885 37),Z7179,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2924 57),Z4112⟩,⟨⟨(R (R Z1142 u85 85) u88 88),(R Z6098 u128 128),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u108 Z2203 108),Z7463,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3171,Z4400⟩⟩,⟨⟨⟨(R u71 Z388 71),(R (R (R Z4753 u8 8) u22 22) u78 78),(R u71 Z388 71),(R u71 Z388 71)⟩,⟨Z1483,(R Z6752 u88 88),Z1483,Z1483⟩,(R u57 Z2490 57),Z3564⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R Z5219 u22 22),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R (R Z1656 u88 88) u128 128),Z6909,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,(R u37 (R u21 Z2720 21) 37),Z3858⟩,⟨⟨Z883,Z5970,Z883,Z883⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z7247 u128 128),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,(R u57 Z2950 57),(R Z4176 u78 78)⟩,⟨⟨(R (R Z1227 u8 8) u22 22),Z6262,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u108 Z2265 108),(R Z7545 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3236 u55 55),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4560,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1355,(R Z6456 u88 88),Z1355,Z1355⟩,⟨(R u101 Z2317 101),(R Z7726 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3280⟩,⟨⟨(R (R Z507 u66 66) u78 78),(R Z4838 u8 8),(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,⟨Z1530,Z6785,Z1530,Z1530⟩,(R u116 Z2581 116),Z3620⟩,⟨⟨Z747,(R Z5461 u22 22),Z747,Z747⟩,⟨(R (R Z1787 u3 3) u33 33),Z6950,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2802,(R (R Z3980 u8 8) u78 78)⟩,⟨⟨(R u91 Z970 91),Z6020,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z2062 u103 103),Z7345,(R Z2062 u103 103),(R Z2062 u103 103)⟩,(R u57 (R u27 Z3014 27) 57),Z4272⟩⟩,⟨⟨⟨Z175,Z4624,Z175,Z175⟩,⟨(R u91 Z1389 91),Z6557,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2392,(R Z7790 u128 128),Z2392,Z2392⟩,Z3433⟩,⟨⟨Z570,(R Z4887 u8 8),Z570,Z570⟩,⟨(R u27 Z1559 27),(R Z6826 u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2674 116),Z3716⟩,⟨⟨Z780,(R Z5503 u22 22),Z780,Z780⟩,⟨(R u108 Z1853 108),Z6998,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2859,(R Z4044 u8 8)⟩,⟨⟨(R u116 Z1031 116),Z6060,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z7426 u88 88),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,(R u57 Z3118 57),(R Z4336 u22 22)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4692,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1423 91),Z6714,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2444,Z3508⟩,⟨⟨Z608,(R Z5127 u78 78),Z608,Z608⟩,⟨(R u91 Z1598 91),(R Z6855 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2690 116),Z3789⟩,⟨⟨Z813,Z5773,Z813,Z813⟩,⟨(R u101 Z1892 101),Z7194,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2932 121),(R Z4128 u78 78)⟩,⟨⟨(R Z1147 u88 88),(R Z6186 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u108 Z2251 108),(R Z7502 u88 88),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u110 Z3192 110),Z4420⟩⟩,⟨⟨⟨Z397,(R (R Z4761 u8 8) u78 78),Z397,Z397⟩,⟨(R Z1498 u85 85),Z6756,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2558,Z3570⟩,⟨⟨(R Z670 u69 69),Z5276,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6920 u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u119 (R u101 Z2738 101) 119),Z3862⟩,⟨⟨Z918,(R Z5982 u88 88),Z918,Z918⟩,⟨(R u37 Z1969 37),(R Z7256 u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2954 57),Z4192⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z6310,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2269 108),(R Z7644 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3260 u128 128),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4576,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u27 Z1374 27),Z6494,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u110 Z2366 110),Z7738,(R u110 Z2366 110),(R u110 Z2366 110)⟩,Z3284⟩,⟨⟨Z512,(R Z4852 u8 8),Z512,Z512⟩,⟨Z1537,(R Z6794 u88 88),Z1537,Z1537⟩,Z2586,Z3658⟩,⟨⟨Z753,(R Z5467 u22 22),Z753,Z753⟩,⟨Z1815,(R Z6972 u88 88),Z1815,Z1815⟩,(R u119 Z2833 119),(R Z3996 u8 8)⟩,⟨⟨Z985,Z6037,Z985,Z985⟩,⟨(R u121 Z2106 121),(R Z7361 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3040 91) 121),Z4288⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4644,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u27 Z1395 27),(R Z6566 u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,(R Z7816 u128 128),Z2415,Z2415⟩,Z3443⟩,⟨⟨(R Z589 u44 44),Z4980,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1570 27),Z6831,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 Z2678 116),Z3722⟩,⟨⟨Z789,(R Z5508 u22 22),Z789,Z789⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7006,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2879,(R Z4064 u22 22)⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),Z6066,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u110 Z2161 110),Z7444,(R u110 Z2161 110),(R u110 Z2161 110)⟩,(R u121 Z3138 121),(R Z4356 u22 22)⟩⟩,⟨⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z4708,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R u91 Z1427 91),(R Z6719 u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u110 Z2463 110),Z3517⟩,⟨⟨Z612,(R Z5142 u78 78),Z612,Z612⟩,⟨Z1621,Z6875,Z1621,Z1621⟩,(R u116 Z2694 116),Z3814⟩,⟨⟨Z823,Z5829,Z823,Z823⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R Z7227 u88 88),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,(R u121 Z2939 121),(R Z4144 u78 78)⟩,⟨⟨(R u119 (R u71 Z1193 71) 119),Z6200,(R u119 (R u71 Z1193 71) 119),(R u119 (R u71 Z1193 71) 119)⟩,⟨(R u108 Z2255 108),Z7522,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3202,Z4436⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4776 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,(R Z6767 u88 88),Z1503,Z1503⟩,(R Z2564 u52 52),Z3577⟩,⟨⟨Z676,(R Z5326 u22 22),Z676,Z676⟩,⟨Z1726,Z6929,Z1726,Z1726⟩,(R (R Z2777 u22 22) u38 38),Z3868⟩,⟨⟨Z927,Z5989,Z927,Z927⟩,⟨(R (R Z2033 u8 8) u38 38),Z7267,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2974 121),Z4220⟩,⟨⟨Z1307,Z6316,Z1307,Z1307⟩,⟨(R u108 Z2273 108),(R Z7652 u88 88),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3268,Z4512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23836 ok23836)
